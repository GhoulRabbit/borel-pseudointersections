/* Run with node check.mjs. All comparisons use integers. */
const vertices = [0,1,2,3];
const pairs = vertices.flatMap(x=>vertices.filter(y=>x<y).map(y=>[x,y]));
const subsets=Array.from({length:16},(_,m)=>vertices.filter(x=>m>>x&1));
function check(b){if(!b)throw new Error('failed')}
function build(a){
 if(a.length===4)return [a];
 return Array.from({length:Math.max(-1,...a)+2},(_,i)=>[...a,i]).flatMap(build)
}
const parts=build([]),diag=vertices;
function refines(p,q){return vertices.every(x=>vertices.every(y=>p[x]!==p[y] || q[x]===q[y]))}
const chains = parts.flatMap(q=>parts.filter(p=>refines(p,q)).map(p=>[diag,p,q]));
const cls=(p,x)=>vertices.filter(y=>p[y]===p[x]);
function distances(edge){
 const d=vertices.map(x=>vertices.map(y=>x===y?0:edge(x,y)));
 for (const k of vertices)for (const i of vertices)for (const j of vertices)
   d[i][j]=Math.min(d[i][j],d[i][k]+d[k][j]);
 return d;
}
const out={graphs:0, chains:chains.length, colorTests:0, recoveryTests:0, ballTests:0, blockTests:0};
for(let mask=0;mask<64;mask++){
 const initial=vertices.map(x=>vertices.map(y=>0));
 pairs.forEach(([x,y],i)=>initial[x][y]=initial[y][x]=(mask>>i&1)?1:3);
 if(initial.some(row=>row.filter(w=>w===1).length>2)) continue;
 out.graphs++;
 const adj=(x,y,m)=>initial[x][y]<=m;
 const colors=[vertices.map(()=>0)];
 for(let m=1;m<=4;m++){
  const d=distances((x,y)=>adj(x,y,m)?1:Infinity);
  const b=[];
  for(const x of vertices){
    let a=0;
    while(b.some((c,y)=>c===a && d[x][y]<=m))a++;
    b.push(a)
  }
  const c=vertices.map(x=>colors[m-1][x]*4+b[x]);
  colors.push(c);
  for(const palette of subsets.filter(t=>t.length<=m)){
    const allowed=x=>palette.some(y=>c[y]===c[x]);
    const D=distances((x,y)=>adj(x,y,m)&&allowed(x)&&allowed(y)?1:Infinity);
    for(const x of vertices)if(allowed(x)){
      check(vertices.filter(y=>D[x][y]<Infinity).length<=new Set(palette.map(y=>c[y])).size);
      out.colorTests++;
    }
  }
 }
 for(const chain of chains){
   const F=chain[2];let previous=diag;
   for(let n=1;n<=4;n++){
    const B=vertices.map(x=>chain.slice(0,n+1).map(p=>cls(p,x)).filter(t=>t.length<=n).at(-1));
    const d=distances((x,y)=>adj(x,y,n)&&B[x].includes(y)?1:Infinity);
    const L=vertices.map(x=>vertices.find(y=>d[x][y]<Infinity));
    check(refines(previous,L)&&refines(L,F)); previous=L;
    for(const x of vertices){
     const S=new Set(cls(L,x).map(y=>colors[n][y]));
     check(S.size<=n);
     for(const y of vertices)if(F[x]!==F[y]&&adj(x,y,n))check(!S.has(colors[n][y]));
     out.recoveryTests++;
    }
   }
   check(refines(F,previous));
 }
 for(const F of parts){
   const d=distances((x,y)=>F[x]===F[y]?initial[x][y]:Infinity);
   for(let n=1;n<=4;n++)for(const x of vertices)for(const w of cls(F,x)){
    for(let k=d[w][x];k<d[w][x]+n;k++){
      const ball=vertices.filter(z=>d[w][z]<=k);
      const m=Math.max(2,n,ball.length,...ball.flatMap(u=>ball.map(v=>initial[u][v])));
      const S=new Set(ball.map(y=>colors[m][y]));
      check(S.size<=m && S.has(colors[m][x]));
      for(const y of vertices)if(F[x]!==F[y]&&adj(x,y,n))check(!S.has(colors[m][y]));
      out.ballTests++;
    }
   }
 }
}
// Check the block summation inequality label by label, including nonconsecutive appearances.
for(let mask=1;mask<256;mask++){
 const T=Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1);
 for(let k=0;k<256;k++){
  const v=vertices.map(i=>T.includes(2*i)?k>>(2*i)&3:0);
  const lhs=vertices.reduce((s,i)=>s+(T.includes(2*i+1)?v[i]:0),0);
  const rhs=T.length*v.reduce((s,z,i)=>s+Math.max(0,z-(v[i-1]||0)),0);
  check(2*lhs<=rhs);out.blockTests++;
 }
}
console.log(JSON.stringify(out))
