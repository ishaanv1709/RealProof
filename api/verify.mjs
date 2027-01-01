import { Sandbox } from '@vercel/sandbox'
import { randomUUID } from 'node:crypto'
import { readFile } from 'node:fs/promises'
import { solve, proof } from '../engine.mjs'

const project = 'RealProof'
const real = project === 'RealProof'
const setup = `set -euo pipefail
exec 9>env.lock
flock -w 180 9
if test -e ready; then exit 0; fi
if ! command -v zstd >/dev/null || ! command -v git >/dev/null; then
  if command -v apt-get; then sudo apt-get update -qq && sudo apt-get install -y -qq git curl zstd
  else sudo dnf install -y git zstd; fi
fi
if ! test -f compiler.ok; then
  curl -fsSL --retry 2 https://github.com/leanprover/lean4/releases/download/v4.24.0/lean-4.24.0-linux.tar.zst | tar --zstd -xf -
  touch compiler.ok
fi
export PATH="$PWD/lean-4.24.0-linux/bin:$PATH"
if ! test -d math/.git; then git clone --quiet --branch v4.24.0 --depth 1 https://github.com/leanprover-community/mathlib4 math; fi
cd math
test "$(git rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
lake exe cache get ${real ? 'Mathlib/Data/Real/Basic.lean Mathlib/Tactic/Positivity.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/NormNum.lean':'Mathlib/Combinatorics/Hall/Finite.lean'}
lake env printenv LEAN_PATH > ../leanpath
cd ..
lean --version
touch ready`

let busy=0
export default async function handler(req,res){
 res.setHeader('Cache-Control','no-store')
 const fail=(status,message)=>res.status(status).json({verified:false,message})
 if(req.method!=='POST')return fail(405,'Use POST.')
 if(!req.headers['content-type']?.startsWith('application/json')||req.headers['sec-fetch-site']==='cross-site')return fail(400,'Expected a same-site JSON request.')
 const input=req.body?.input
 if(real?typeof input!=='string'||input.length>100:
    !Array.isArray(input)||input.length>25||!input.every(e=>Array.isArray(e)&&e.length===2&&e.every(v=>Number.isInteger(v)&&v>=0&&v<5))||new Set(input.map(String)).size!==input.length)
   return fail(400,'Invalid input.')
 let source
 try{source=proof(solve(input))}catch{return fail(400,'Invalid input or proof too large.')}
 if(source.length>90000)return fail(413,'This proof exceeds the online limit.')
 if(busy>=2)return fail(429,'Both verification slots are busy. Retry shortly.')
 busy++
 let stage='start'
 try{
  const start=Date.now()
  const box=await Sandbox.getOrCreate({name:'kernel-v424',persistent:true,timeout:90000,keepLastSnapshots:{count:1}})
  stage='prepare'
  if((await box.runCommand('test',['-f','ready'])).exitCode!==0){
   await box.extendTimeout(210000)
   const init=await box.runCommand('bash',['-c',setup])
   if(init.exitCode!==0){console.error((await init.stderr()).slice(-1400),(await init.stdout()).slice(-300));return fail(503,'Lean setup is incomplete. Retry shortly.')}
  }
  stage='check'
  if(box.expiresAt && box.expiresAt.getTime()-Date.now()<69000)await box.extendTimeout(69000)
  const base=await readFile(process.cwd()+'/CoreProof.lean','utf8')
  const path='Check'+randomUUID().replaceAll('-','')+'.lean'
  const file=base+'\nopen '+project+'\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8000\n'+source+'\n#print axioms caseDemo\n'
  await box.writeFiles([{path,content:Buffer.from(file)}])
  const run=await box.runCommand('bash',['-c',`set -eu
  trap 'rm -f -- "$1"' EXIT
  compiler="$PWD/lean-4.24.0-linux/bin/lean"
  export LEAN_PATH="$(cat leanpath)"
  (cd math && flock -w 20 ../check.lock timeout 45 "$compiler" -j2 "../$1")`,'verify',path])
  const log=await run.stdout()
  const audit=log.split('\n').find(l=>l.includes("'caseDemo'"))
  if(run.exitCode!==0||!audit||/sorryAx|declaration uses 'sorry'/.test(log)){
   console.error('Lean exit',run.exitCode,log.slice(-900),(await run.stderr()).slice(-300))
   return fail(422,'Lean did not confirm this proof. Try a smaller input or retry.')
  }
  return res.json({verified:true,version:'4.24.0',source,audit,ms:Date.now()-start})
 }catch(e){
  console.error(stage,e.message?.slice(0,350))
  return fail(503,'Could not '+stage+' the Lean session. Please retry shortly.')
 }finally{busy--}
}


