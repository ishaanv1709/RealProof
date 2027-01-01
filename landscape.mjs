export function paint(real){
const canvas=document.querySelector('canvas'),c=canvas.getContext('2d')
function draw(){
let seed=711,rand=()=>((seed=seed*16807%2147483647)/2147483647)
let w=canvas.clientWidth,h=canvas.clientHeight,d=Math.min(devicePixelRatio,2)
canvas.width=w*d;canvas.height=h*d;c.scale(d,d)
let H=Math.min(h*.5,Math.max(208,w*.23)),W=w/H
c.translate(0,h);c.scale(H,H)
function path(points,color,stroke=0){
 c.beginPath();points.forEach(([x,y])=>c.lineTo(x,y))
 if(stroke){c.strokeStyle=color;c.lineWidth=stroke;c.stroke()}else{c.fillStyle=color;c.fill()}
}
function dot(x,y,r,color){c.fillStyle=color;c.beginPath();c.arc(x,y,r,0,7);c.fill()}
let sun=W*(real?.8:.19)
dot(sun,-.69,.165,'#fffbe7')
for(let i=0;i<27;i++){
 let x=rand()*W,y=-.5-rand()*.66
 for(let j=0;j<7;j++){let a=rand()*.28;path([[x-a,y],[x+a,y],[x+.04,y-.024*rand()]],'#fffefa59')}
}
let colors=real?['#e8b8a8','#cc94a2','#a37e9c','#776587','#493f68','#27233e']:['#e2c699','#abbbb0','#7da4a4','#507f82','#2d5c5a','#132e2b']
for(let k=0;k<6;k++){
 let y=x=>-.54+.097*k-.38*Math.pow(Math.abs(x/W*2-1),2)+.105*Math.sin(6*x+k*1.1)+.036*Math.sin(14*x+k)+.012*Math.sin(41*x+k)
 let line=[]
 for(let x=0;x<W+.01;x+=.005)line.push([x,y(x)-rand()*.014])
 path([...line,[W,.1],[0,.1]],colors[k])
 for(let [x,b] of line){
 if(k<3){path([[x,b],[x+.04,b+.054],[x+.095,b+.09]],'#fff9da35',.002);continue}
 let t=(.03+rand()**3*.12)*(k-2)*.53
 if(k===5&&Math.abs(x/W-.5)<.24)t*=.46
 let top=b-t
 for(let j=0;j<7;j++){
 let a=t*(.06+j*.019),l=top+j*t*.115
 path([[x,l],[x-a,l+t*.34],[x,l+t*.28],[x+a,l+t*.33]],colors[k])
 }
 }
 if(k===4){
 let x=W*(real?.2:.82),b=y(x)+.02
 c.save();c.translate(x,b)
 path([[-.09,0],[-.075,-.17],[.075,-.17],[.09,.04]],colors[5])
 if(real){dot(0,-.17,.076,colors[5]);path([[0,-.19],[.095,-.278]],colors[5],.026)}
 else{path([[-.12,-.15],[0,-.25],[.12,-.15]],colors[5]);path([[-.065,-.19],[-.065,-.25]],colors[5],.02)}
 for(let a of [-.045,.015]){c.fillStyle='#ffd480';c.fillRect(a,-.123,.027,.042)}
 c.restore()
 }
}
for(let j=0;j<6;j++){let x=(real?.12:.81)*W+rand()*.32,y=-1-rand()*.18,t=.015+rand()*.014
 path([[x-t,y],[x,y+t*.43],[x+t,y-.004]],colors[5],.004)}
let data=c.getImageData(0,0,canvas.width,canvas.height),a=data.data
for(let i=0;i<a.length;i+=4)if(a[i+3]){let v=16*(rand()-.5);a[i]+=v;a[i+1]+=v;a[i+2]+=v}
c.putImageData(data,0,0)
}
draw();let timer;addEventListener('resize',()=>{clearTimeout(timer);timer=setTimeout(draw,150)})
}
