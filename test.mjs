import {cases,solve,proof,evalAt} from './engine.mjs'
import assert from 'node:assert/strict'
import fs from 'node:fs'
let out='import CoreProof\nopen RealProof\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8000\n\n'
for(let [i,c] of cases.entries())out+=proof(solve(c),i+1)+'\n'
fs.writeFileSync('Solutions.lean',out+'#print axioms case1\n')
let start=performance.now()
for(let input of ['x^9','x;','x^^2','3.5x'])assert.throws(()=>solve(input))
for(let a=-5;a<=5;a++)for(let b=-5;b<=5;b++)for(let c=-5;c<=5;c++){
 let {roots,witness,p}=solve((a+'x^2+'+b+'x+'+c).replaceAll('+-','-')).valueOf()
 let D=b*b-4*a*c
 assert.equal(roots.length,a?1+Math.sign(D):Number(!!b))
 assert.equal(!witness,a>0?D<=0:a===0&&b===0&&c>=0)
 if(witness)assert(evalAt(p,witness)<0n)
}
console.log('1331 quadratics and degeneracies',performance.now()-start)

assert.deepEqual(solve('x^4-4x+3').info,[{multiplicity:2,exact:[1n,1n]}])
assert.deepEqual(solve('x^4-4x^2+4').info.map(r=>r.multiplicity),[2,2])
assert.deepEqual(solve('9x^2+6x+1').info[0].exact,[-1n,3n])
assert.equal(solve('x^2+1').roots.length,0)
assert.equal(solve('x^8').info[0].multiplicity,8)
assert.equal(solve('x^2-2').info[0].exact,null)
