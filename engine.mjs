export const cases=['x^4-4x+3','x^2-2','x^4-5x^2+4','x^4-4x^2+4','x^3-x','x^2+1','x^2-6x+9','x^4+x+1','x^6-3x^2+2','x^2-2x-1','x^3-3x+2','-x^2+4','x^4-1','x^4-2x^2+1','x^6+1','x^2+4x+5','x^4-2x+2','x^2-7x+12','x^5-4x+2','-1','0','x^6-1','x^4+2x^2+1','x^3-2','4x^2-4x+1']
const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a)
function trim(p){while(p.length&&!p.at(-1))p.pop();return p}
function prim(p){let d=p.reduce(gcd,0n);return p.map(x=>x/d)}
export function parse(input){
 let s=input.replace(/\s/g,'').replaceAll('−','-')
 if(!s||s.length>100||!/^([+-]?)(\d{1,4}\*?x(\^[0-8])?|x(\^[0-8])?|\d{1,4})([+-](\d{1,4}\*?x(\^[0-8])?|x(\^[0-8])?|\d{1,4}))*$/.test(s))throw Error('Use integer terms like x^4 - 4x + 3. Degree ≤ 8, up to four digits per coefficient.')
 let p=Array(9).fill(0n)
 for(let t of s.match(/[+-]?[^+-]+/g)){
 let [a,n]=t.replace('*','').split('x')
 p[n===undefined?0:n.slice(1)||1]+=BigInt(/[0-9]/.test(a)?a:a+'1')
 }return trim(p)
}
const derivative=p=>p.slice(1).map((x,i)=>x*BigInt(i+1))
function rem(a,b){
 while(a.length>=b.length){
 let shift=a.length-b.length,k=a.at(-1)*(b.at(-1)>0n?1n:-1n)
 a=prim(trim(a.map((x,i)=>x*abs(b.at(-1))-k*(b[i-shift]||0n))))
 }return a
}
function chain(p){
 let a=[p],b=derivative(p)
 while(b.length){let r=rem(a.at(-1),b);a.push(b);b=r.map(x=>-x)}
 return a
}
function div(a,b){
 let q=Array(a.length-b.length+1).fill(0n)
 while(a.length>=b.length){
 let j=a.length-b.length,k=a.at(-1)/b.at(-1)
 if(k*b.at(-1)!==a.at(-1))throw Error('Non-exact division')
 q[j]=k;a=trim(a.map((x,i)=>x-k*(b[i-j]||0n)))
 }if(a.length)throw Error('Residual')
 return q
}
function common(a,b){while(b.length)[a,b]=[b,rem(a,b)];return prim(a)}
function square(p){
 let g=common(p,derivative(p)),w=div(p,g),s=[1n]
 for(let i=1;g.length>1;i++){
 let y=common(w,g)
 if(i%2===1){let v=prim(y),t=Array(s.length+v.length-1).fill(0n)
 s.forEach((x,j)=>v.forEach((z,k)=>t[j+k]+=x*z));s=t}
 w=y;g=div(g,y)
 }return [s,div(div(p,s),s)]
}
export function evalAt(p,[n,d]){
 let r=0n,k=1n
 for(let i=p.length-1;i>=0;i--){r=r*n+k*p[i];k*=d}
 return r
}
export const frac=([n,d])=>d===1n?String(n):n+'/'+d
function mid([a,b],[c,d]){let n=a*d+b*c,m=2n*b*d,g=gcd(n,m);return [n/g,m/g]}
export function solve(input){
 let p=parse(input),st=chain(p),B=2n+p.slice(0,-1).reduce((m,x)=>abs(x)>m?abs(x):m,0n)/(abs(p.at(-1)||1n))
 let [s,q]=p.length?square(p):[[1n],[]]
 let sf=p.length?div(p,prim(st.at(-1))):[],seq=chain(sf)
 function variations(x){let t=0,last=0;for(let f of seq){let y=evalAt(f,x);if(y){let sign=y>0n?1:-1;if(last&&sign!==last)t++;last=sign}}return t}
 let roots=[],lo=[-B,1n],hi=[B,1n]
 function isolate(l,r,a,b,depth=0){
 if(a===b)return
 if(depth>240)throw Error('Precision limit reached')
 if(a-b===1&&depth>=44+B.toString(2).length&&evalAt(p,l)&&evalAt(p,r)){roots.push([l,r]);return}
 let m=mid(l,r)
 while(!evalAt(sf,m))m=mid(l,m)
 let v=variations(m);isolate(l,m,a,v,depth+1);isolate(m,r,v,b,depth+1)
 }
 if(p.length)isolate(lo,hi,variations(lo),variations(hi))
 let samples=[lo,...roots.map(r=>r[1])],signs=samples.map(x=>Number(BigInt(evalAt(p,x)>0n)-BigInt(evalAt(p,x)<0n)))
 let witness=[[0n,1n],[1n,1n],[-1n,1n],...samples].find(x=>evalAt(p,x)<0n)
 return {p,s,q,roots,signs,witness,seq,B,info:p.length?rootInfo(p,roots):[]}
}
export function poly(p,x='x'){
 return p.map((v,i)=>v?(v<0n?' - ':' + ')+(abs(v)===1n&&i?'':abs(v)+(i?' * ':''))+(i?x+(i===1?'':'^'+i):''):'').reverse().join('').replace(/^ \+ /,'').trim()||'0'
}

// Homogenize q with x=(b*u+a*v)/(u+v). On either ray use x=a±u.
function expand(q,a,b,d){
 const n=q.length-1,out=Array(n+1).fill(0n)
 for(let i=0;i<=n;i++){
 let t=[q[i]*d**BigInt(n-i)]
 for(let j=0;j<n;j++){
 const A=j<i?a:1n,C=j<i?(b??d):(b==null?0n:1n)
 t=Array.from({length:t.length+1},(_,k)=>A*(t[k]||0n)+C*(t[k-1]||0n))
 }
 t.forEach((x,k)=>out[k]+=x)
 }return out
}
function inequality({p,s,q,witness,B},id='Demo'){
 let title='theorem case'+id+' : ',goal='∀ x : ℝ, 0 ≤ '+poly(p)
 if(witness)return title+'¬ ('+goal+') := by\n  intro h\n  have bad := h ('+frac(witness)+')\n  norm_num at bad\n'
 let lines=[title+goal+' := by','  intro x']
 if(!p.length)return lines.join('\n')+'\n  exact le_rfl\n'
 lines.push('  refine restore (s := '+poly(s)+') (q := '+poly(q)+') (by ring) ?_')
 if(q.every((v,i)=>!v||(!(i%2)&&v>0n)))return lines.join('\n')+'\n  positivity\n'
 const n=q.length-1
 function certify(t,U,V,D,pad){
 let terms=t.map((v,i)=>v?[v.toString(),i?U+'^'+i:'',V&&i<n?V+'^'+(n-i):''].filter(Boolean).join(' * '):'').filter(Boolean)
 lines.push(pad+'apply cell (d := '+D+') (r := '+terms.join(' + ')+')',pad+'· norm_num',pad+'· ring',pad+'· positivity')
 }
 function interval(a,b,d,pad,depth){
 if(depth>160||lines.length>3000)throw Error('Certificate exceeds export budget')
 let t=expand(q,a,b,d)
 if(t.some(v=>v<0n)){
 let m=frac(mid([a,d],[b,d]))
 lines.push(pad+'rcases le_total x ('+m+') with hi'+depth+' | lo'+depth)
 interval(2n*a,a+b,2n*d,pad,depth+1);interval(a+b,2n*b,2n*d,pad,depth+1);return
 }
 let l=frac(mid([a,d],[a,d])),h=frac(mid([b,d],[b,d]))
 lines.push(pad+'have hu : 0 ≤ x - ('+l+') := sub_nonneg.mpr (by assumption)',pad+'have hv : 0 ≤ ('+h+') - x := sub_nonneg.mpr (by assumption)')
 certify(t,'(x - ('+l+'))','(('+h+') - x)','(('+String(b-a)+' : ℝ))^'+n,pad)
 }
 let R=1n
 while(expand(q,R,null,1n).some(v=>v<0n)||expand(q.map((v,i)=>i%2?-v:v),R,null,1n).some(v=>v<0n))R*=2n
 lines.push('  rcases le_total x (-'+R+') with hl | hl','  have hu : 0 ≤ -'+R+' - x := sub_nonneg.mpr hl')
 certify(expand(q.map((v,i)=>i%2?-v:v),R,null,1n),'(-'+R+' - x)',null,1,'  ')
 lines.push('  rcases le_total ('+R+' : ℝ) x with hr | hr','  have hu : 0 ≤ x - '+R+' := sub_nonneg.mpr hr')
 certify(expand(q,R,null,1n),'(x - '+R+')',null,1,'  ')
 interval(-R,R,1n,'  ',0)
 return lines.join('\n')+'\n'
}


// Isolate repeated factors once per multiplicity level. A square-free
// factor has a simple sign change in a bracket precisely when it owns the root.
function rootInfo(p,roots){
 let factors=[],g=common(p,derivative(p))
 while(g.length>1){
  let next=common(g,derivative(g))
  factors.push(div(g,next))
  g=next
 }
 return roots.map(([l,r])=>{
  let multiplicity=1+factors.filter(f=>(evalAt(f,l)<0n)!==(evalAt(f,r)<0n)).length
  // Continued-fraction convergents of a sufficiently narrow midpoint.
  let [a,b]=mid(l,r),sgn=a<0n?-1n:1n
  a=abs(a)
  let h=1n,k=0n,u=0n,v=1n,exact=null
  while(b){
   const t=a/b
   ;[h,u,k,v]=[t*h+u,h,t*k+v,k]
   if(k>abs(p.at(-1)))break
   const n=sgn*h
   if(l[0]*k<n*l[1]&&n*r[1]<r[0]*k&&!evalAt(p,[n,k])){exact=[n,k];break}
   ;[a,b]=[b,a%b]
  }
  return {multiplicity,exact}
 })
}
export function proof(result,id='Demo'){
 let code=inequality(result,id)
 for(const {exact} of result.info){
  if(exact)code+='example : (fun x : ℝ => '+poly(result.p)+') ('+frac(exact)+') = 0 := by norm_num\n'
 }
 return code
}
