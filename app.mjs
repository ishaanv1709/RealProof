import * as E from './engine.mjs'

const $=id=>document.getElementById(id),r=!!$('form'),name=r?'RealProof':'GraphCert'

let data,index=0,selected=null,timer,code
const core=fetch('CoreProof.lean').then(res=>res.text()).then(s=>$('core').textContent=s)
const labels=['Reassign a pair','Crowded left shore','One shared resource','Perfect diagonal','Long detour','Complete 3 × 3','Nested choices','Two components','Flexible first job','Isolated vertices','Empty graph','Single job','Five-cycle of choices','Tight groups','Three resources','Shared destinations','Last-minute swap','Shrinking options','Two bottlenecks','Staircase','Triangular choices','Sparse overlap','Separated groups','Reverse staircase','Forced first choice']
const pair=([i,j])=>'ABCDE'[i]+(j+1),vertex=v=>v%2?(v+1)/2:'ABCDE'[v/2]
function graph(m=data.m){
 const {edges,c}=data
 let y=i=>40+i*74
 let s=edges.slice().sort((a,b)=>+m.includes(a)-+m.includes(b)).map(([i,j])=>{
 let hit=m.some(([u,v])=>u===i&&v===j)
 return '<path d="M70 '+y(i)+' C235 '+y(i)+' 245 '+y(j)+' 410 '+y(j)+'" stroke="'+(hit?'var(--mark)':'#c2cada')+'" stroke-width="'+(hit?5:2)+'"/>'}).join('')
 for(let k=0;k<10;k++){
 let x=k%2?410:70,b=y(k>>1)
 s+='<g role="button" tabindex="0" aria-label="Vertex '+vertex(k)+'" data-k="'+k+'" transform="translate('+x+' '+b+')">'+(c.includes(k)?'<circle r="28" fill="none" stroke="var(--accent)" stroke-width="2.5"/>':'')+'<circle r="21" fill="'+(selected===k?'#03735f':'var(--ink)')+'"/><text text-anchor="middle" y="7" fill="white" font-size="18">'+vertex(k)+'</text></g>'
 }
 $('plot').innerHTML='<svg viewBox="0 0 480 376">'+s+'</svg>'
 $('caption').textContent='Blue lines show pairs. Teal rings mark the minimum cover. '+(selected!==null?'Selected '+vertex(selected)+'. Choose the opposite side.':'')
}
function edit(e){
 let el=e.target.closest('[data-k]');if(!el)return
 clearInterval(timer)
 let k=Number(el.dataset.k)
 if(selected===null||selected%2===k%2){selected=k===selected?null:k;graph();return}
 let i=(k%2?selected:k)>>1,j=(k%2?k:selected)>>1,edges=data.edges.filter(([u,v])=>u!==i||v!==j)
 if(edges.length===data.edges.length)edges.push([i,j])
 update(edges)
}
function matching(){
 let {m,c,history,edges}=data
 graph()
 $('result').innerHTML='<strong>Optimality certificate</strong><div class="result">'+m.length+(m.length===1?' pair':' pairs')+' · '+c.length+(c.length===1?' vertex':' vertices')+'</div><p>The cover touches every edge. Each new pair would need its own covered endpoint.</p><h3>Maximum matching</h3>'+ (m.map(pair).join(' · ')||'∅')+'<h3>Minimum cover</h3>'+(c.map(vertex).join(' · ')||'∅')+'<div class="row"><button id="tamper">Test a broken certificate</button></div><p id="test"></p>'
 $('tamper').onclick=()=>$('test').textContent=E.check(edges,m,c.concat([99]))?'Unexpected acceptance':'Rejected. Adding a spare vertex makes the cover larger than the matching.'
 $('trace').innerHTML=history.map((h,i)=>'<p>Step '+(i+1)+' → '+h.map(pair).join(', ')+'</p>').join('')+'<p>All '+edges.length+' edges covered. No shared endpoints. Equal sizes.</p>'
}
function polynomial(){
 const {p,roots,signs,witness,seq}=data
 let num=([a,b])=>Number(a)/Number(b),xs=roots.map(([a,b])=>(num(a)+num(b))/2)
 const rootList=!p.length?'Every real number':!xs.length?'No real roots':data.info.map(({exact,multiplicity},i)=>'<div class="root">x '+(exact?'= '+E.frac(exact):'≈ '+Number(xs[i].toPrecision(8)))+(multiplicity>1?' <small>Multiplicity '+multiplicity+'</small>':'')+'</div>').join('')
 let R=Math.max(2,...xs.map(Math.abs))*1.35
 let f=x=>p.reduceRight((a,v)=>a*x+Number(v),0)
 let values=Array.from({length:501},(_,i)=>f((i/250-1)*R)),scale=Math.max(1,...values.map(Math.abs))*.25
 let y=v=>177-146*Math.asinh(v/scale)/Math.asinh(4),X=x=>260+x/R*230
 let s=''
 for(let i=0;i<signs.length;i++){
 let l=X(xs[i-1]??-R),h=X(xs[i]??R)
 s+='<rect x="'+l+'" y="15" width="'+(h-l)+'" height="312" fill="'+(signs[i]<0?'#ffdbd4':'#fff5e8')+'"/>'
 }
 for(let i=0;i<9;i++)s+='<path stroke="#28244219" d="M'+(30+i*57.5)+' 15v312"/>'
 s+='<path stroke="#625976" d="M30 177H490M260 15V327"/><polyline stroke="var(--mark)" stroke-width="4" fill="none" points="'+values.map((v,i)=>(30+i*.92)+','+y(v)).join(' ')+'"/>'
 for(let x of xs)s+='<circle cx="'+X(x)+'" cy="177" r="6" fill="var(--accent)"/>'
 for(let i of [-1,0,1])s+='<text x="'+X(i*R)+'" y="350" text-anchor="middle" font-size="15">'+Number((i*R).toFixed(2))+'</text>'
 $('plot').innerHTML='<svg viewBox="0 0 520 365" role="img" aria-label="Plot of '+E.poly(p)+'">'+s+'</svg>'
 $('caption').textContent='Coral shading marks negative intervals. The vertical axis uses asinh scaling. Root markers are approximate.'
 $('result').innerHTML='<strong>'+(witness?'False for some x':'True for every real x')+'</strong><div class="result">'+E.poly(p).replaceAll(' * ','').replace(/\^([2-8])/g,(_,k)=>'⁰¹²³⁴⁵⁶⁷⁸'[k])+' ≥ 0</div><p>'+(witness?'At x = '+E.frac(witness)+', the polynomial is strictly negative.':!p.length?'The polynomial is identically zero.':!roots.length?'The polynomial stays strictly positive.':signs.every(v=>v>0)?'The curve touches zero at each root and stays positive everywhere else.':'Check the signs between roots.')+'</p><h3>Distinct real roots · '+(p.length?xs.length:'∞')+'</h3>'+rootList+'<h3>Signs from left to right</h3>'+signs.map(x=>x<0?'Negative':x?'Positive':'Zero').join(' → ')
 $('trace').innerHTML=seq.map((f,i)=>'<p>S'+i+' = '+E.poly(f)+'</p>').join('')+roots.map(([a,b],i)=>'<p>Root '+(i+1)+' ∈ ('+E.frac(a)+', '+E.frac(b)+')</p>').join('')
}
function update(input){
 invalidate();currentInput=input
 clearInterval(timer);selected=null;$('msg').textContent=''
 try{
 data=E.solve(input)
 if(r)polynomial();else matching()
 code=E.proof(data);$('verify').disabled=false;$('status').textContent='Run the proof online. No installation needed.';$('source').textContent=code;$('download').disabled=false
 }catch(e){$('status').textContent='No valid proof to check.';$('msg').textContent=e.message;$('download').disabled=true;$('source').textContent='No proof generated.';code='';for(let id of ['result','plot','trace','caption'])$(id).textContent='';data=null}
 $('json').disabled=!data
}
function load(i){
 index=i;$('select').value=i
 if(r)$('formula').value=E.cases[i]
 update(E.cases[i])
}
E.cases.forEach((c,i)=>{
 let title=r?c:labels[i],n=String(i+1).padStart(2,'0')
 if(r){const d=E.solve(c);title+=' · '+(!d.p.length?'All real x':d.roots.length+(d.roots.length===1?' root':' roots'))}
 $('select').add(new Option(n+' · '+title,i))
 let b=document.createElement('button');b.innerHTML='<span>'+n+'</span>'+title+'<b>↗</b>';b.onclick=()=>{load(i);location.hash='lab';$('lab').scrollIntoView()};$('library').append(b)
})
$('select').onchange=e=>load(+e.target.value)
$('reset').onclick=()=>load(index)
if(r)$('form').onsubmit=e=>{e.preventDefault();update($('formula').value)}
else{
 $('plot').onclick=edit;$('plot').onkeydown=e=>{if(['Enter',' '].includes(e.key)){e.preventDefault();let k=e.target.dataset.k;edit(e);$('plot').querySelector('[data-k="'+k+'"]')?.focus()}}
 $('empty').onclick=()=>update([])
 $('play').onclick=()=>{
 clearInterval(timer);let i=0;graph([])
 if(!data.history.length){$('msg').textContent='Add an edge to start.';return}
 timer=setInterval(()=>{graph(data.history[i++]);$('caption').textContent='Step '+i+' of '+data.history.length+' · '+data.history[i-1].map(pair).join(', ');if(i===data.history.length)clearInterval(timer)},650)}
}
function save(file,text){let a=document.createElement('a');a.download=file;a.href=URL.createObjectURL(new Blob([text],{type:'text/plain'}));a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000)}
$('download').onclick=async()=>save('Demo.lean',(await core)+'\nopen '+name+'\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8000\n'+code)
$('json').onclick=()=>save(name+'.json',JSON.stringify(data,(_,v)=>typeof v==='bigint'?String(v):v,2))
let revision=0,currentInput,pending
function invalidate(){
 revision++
 pending?.abort()
 $('verify').disabled=true
 $('verify').textContent='Verify with Lean 4'
 $('status').textContent='Solve the new input before verifying.'
 $('audit').textContent=''
 $('status').className=''
}
$('verify').onclick=async()=>{
 const turn=revision,controller=new AbortController()
 pending=controller
 $('verify').disabled=true
 $('verify').textContent='Checking…'
 $('status').className=''
 $('status').textContent='Starting Lean 4 and checking the proof…'
 $('audit').textContent=''
 const notice=setTimeout(()=>{if(turn===revision)$('status').textContent='Preparing Lean and Mathlib. A cold start can take several minutes.'},12000)
 try{
  const res=await fetch('/api/verify',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({input:currentInput}),signal:controller.signal})
  const out=await res.json()
  if(turn!==revision)return
  if(!res.ok||out.verified!==true)throw Error(out.message||'No proof confirmation. Please retry.')
  if(out.source!==code)throw Error('The proof changed. Reload before verifying.')
  $('status').className='checked'
  $('status').textContent='✓ Lean '+out.version+' verified '+(r?(data.witness?'the counterexample':'nonnegativity for every real x'):'matching and cover optimality')+' · '+(out.ms/1000).toFixed(1)+' s'
  $('audit').textContent=out.audit
  $('verify').textContent='Verify again'
 }catch(e){
  if(turn!==revision)return
  $('status').textContent=e instanceof SyntaxError||e instanceof TypeError?'Verification service unavailable. Please retry.':e.message
  $('verify').textContent='Retry verification'
 }finally{
  clearTimeout(notice)
  if(turn===revision)$('verify').disabled=false
 }
}
if(r)$('formula').addEventListener('input',()=>{
 invalidate()
 $('download').disabled=$('json').disabled=true
 $('source').textContent='Press Solve to update the proof.'
 $('result').textContent='Press Solve to update the graph and roots.'
 for(const id of ['trace','caption','plot','msg'])$(id).textContent=''
})


load(0)
