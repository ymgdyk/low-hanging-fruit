
{
const D=[0,1,65,64,-1,-65,-64],E=[...new Set(D.flatMap(i=>D.map(j=>i+j)))];
let F=new Map([['0',[0]]]);
for(let k=1;k<=5;k++){
 let mn=Infinity;const G=new Map();
 for(const p of F.values()){
  mn=Math.min(mn,new Set(p.flatMap(x=>D.map(d=>x+d))).size);
  if(k===5)continue;
  for(const x of p)for(const d of E){const y=x+d;if(p.includes(y))continue;
   const q=p.concat(y).sort((a,b)=>a-b);
   const w=q.map(z=>z-q[0]);G.set(w.join(','),w)
  }
 }
 console.log(k,F.size,mn);F=G
}
}
{
const rows=[[6],[5,7],[4,6],[4,5],[2,3,4,5,6],[2,3,4,5],[0,1,2,3,4,5,6],[1,2,3,4],[0,2,4]];
const xy=rows.flatMap((r,y)=>r.map(x=>[x,y])),D=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
const S=new Set(xy.map(String)),H=Array(7).fill(0);
for(const [x,y] of xy)H[D.filter(([i,j])=>S.has([x+i,y+j].toString())).length]++;
function flood(x,y,f){
 const q=[[x,y]],seen=new Set([String(q[0])]);
 for(let t=0;t<q.length;t++)for(const [i,j]of D){let a=q[t][0]+i,b=q[t][1]+j,s=String([a,b]);
 if(!seen.has(s)&&f(a,b,s)){seen.add(s);q.push([a,b])}}
 return seen.size}
const c=flood(...xy[0],(a,b,s)=>S.has(s));
const b=flood(-1,-1,(a,b,s)=>a>=-1&&a<=8&&b>=-1&&b<=9&&!S.has(s));
console.log('witness',S.size,c,H.join(','),'enclosed empty cells',110-b-S.size);
if(c!==30||S.size!==30||H.join(',')!=='0,6,6,0,6,6,6')throw Error('witness');
}

