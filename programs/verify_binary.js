// BBP: exact upper bound for the space of dyadic multipliers.
// Run with node verify_binary.js. No imports.
// Unbounded integers use BigInt. Other integer products stay below 2^53.
// Section 12 gives the reductions and the independent lower bound.
'use strict';
function requireOK(b){if(!b)throw Error('verification failed')}
function say(...v){console.log(...v)}
function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
function lcm(a,b){return a/gcd(a,b)*b}
function factor(n){
  let a=[];
  for(let p=2;p*p<=n;p++){
    if(n%p==0){a.push(p);while(n%p==0)n/=p}
  }
  if(n>1)a.push(n);
  return a
}
function div(n){
  let a=[];
  for(let k=1;k*k<=n;k++)if(n%k==0){
    a.push(k);if(k*k<n)a.push(n/k)
  }
  return a.sort((a,b)=>a-b)
}
function phi(n){return factor(n).reduce((x,p)=>x/p*(p-1),n)}
function mu(n){
  let a=factor(n);
  return a.reduce((x,y)=>x*y,1)==n?(-1)**a.length:0
}
const chi=n=>[1,7].includes(n%8)?1:-1;
const signs=n=>n%8==4?[-1,1]:[0];

// An orbit is labelled by the order n of the squared phase.
// Its sign e is 0 if unsplit, and -1 or +1 if n = 4m with m odd.
function norm(n,e){
  let m=e?n/4:n,a=1n,b=1n;
  for(const d of div(m)){
    const u=mu(m/d);
    if(!u)continue;
    const v=e?2n**BigInt(d)+1n+BigInt(e*chi(m/d))*2n**BigInt((d+1)/2)
             :2n**BigInt(d)-1n;
    if(u>0)a*=v;else b*=v
  }
  requireOK(a%b==0n);
  return a/b
}
function getLabels(){
  let R=[];
  for(let n=1;n<=6400;n++){
    const f=phi(n%8==4?n/4:n);
    if(f>=40)continue;
    for(let e of signs(n)){
      let T=norm(n,e);
      if(T>=480n*BigInt(n*n))continue;
      let t=Number(T),P=t/gcd(n,t);
      if(P*gcd(60,n)<480*n){
        requireOK(P==1?60%n==0:P>n);
        R.push([n,e,P])
      }
    }
  }
  return R
}
const norms=getLabels();
function cases(){
  // Superset search. Extra labels and repeated orders do no harm.
  let hh=new Set();
  function walk(i,E,k){
    for(let h=k;h<8*E;h+=k){
      let g=2*E;
      while(gcd(h,g)>1)g/=gcd(h,g);
      if(h<4*g)hh.add(h)
    }
    for(;i<norms.length;i++){
      let [n,e,P]=norms[i];
      if(P==1)continue;
      let a=lcm(E,n),b=k*P;
      requireOK(Number.isSafeInteger(b));
      if(b<8*a)walk(i+1,a,b)
    }
  }
  walk(0,60,1);
  return [...hh].sort((x,y)=>x-y).map(h=>[
    h,norms.reduce((a,[n,e,P])=>h%P?a:lcm(a,n),60)
  ])
}
// Keep all proper divisors of potential maximal orders. Apply the
// primitive-prime test whenever a higher order cannot interfere.
function allowed(h,E){
  let live=new Set();
  for(let [n,e,P] of norms){
    if(E%n||h%P)continue;
    live.add(n+' '+e);
    for(let d of div(n))if(d!=n)for(let s of signs(d))live.add(d+' '+s)
  }
  let labels=[...live].map(s=>s.split(' ').map(Number));
  let got=[];
  for(const [n,e] of labels.sort((a,b)=>b[0]-a[0])){
    let T=Number(norm(n,e)),P=T/gcd(n,T);
    requireOK(Number.isSafeInteger(T));
    let ok=true;
    for(let p of factor(P)){
      if(got.some(([m])=>m>n&&m%n==0&&factor(m/n).length==1&&(m/n)%p==0))continue;
      let a=P;while(a%p==0)a/=p;
      if(h%(P/a)!=0)ok=false
    }
    if(ok)got.push([n,e])
  }
  return got
}
function sieve(h,E){
  const d=allowed(h,E).reduce((t,[n,s])=>t+(s?1:2)*phi(n),0)
  let K=2*E;
  while(gcd(K,h)>1)K/=gcd(K,h);
  const sum=div(K).reduce((a,g)=>a+phi(K/g)*Math.min(h*h,16*g*g),0);
  requireOK(Number.isSafeInteger(d*sum));
  return d*sum>=K*h*h;
}


// All polynomial vectors are in increasing order of degree.
function pow(x,k,p){
  x=(x%p+p)%p;let t=1;
  while(k){if(k%2)t=t*x%p;x=x*x%p;k=Math.floor(k/2)}
  return t
}
function inv(x,p){requireOK(x%p!=0);return pow(x,p-2,p)}
function mul(a,b,p){
  let c=Array(a.length+b.length-1).fill(0);
  for(let i=0;i<a.length;i++)if(a[i])
    for(let j=0;j<b.length;j++)if(b[j])c[i+j]=(c[i+j]+a[i]*b[j])%p;
  return c
}
function quotient(a,b,p){
  let v=a.slice(),m=a.length-b.length+1,x=Array(m),iv=inv(b[0],p);
  for(let i=0;i<m;i++){
    x[i]=v[i]*iv%p;
    for(let j=0;j<b.length;j++)v[i+j]=(v[i+j]-b[j]*x[i])%p
  }
  requireOK(v.every(t=>t==0));
  return x
}
function orbit(n,e,p){
  let d=e?n/4:n,v=Array(2*d+1).fill(0);
  v[0]=(e?1:-1)*pow(2,d,p);v[2*d]=1;
  if(e)v[d]=e*pow(2,(d+1)/2,p);
  for(let k of div(d))if(k<d){
    let F=e?orbit(4*k,e*chi(d/k),p):orbit(k,0,p);
    v=quotient(v,F,p)
  }
  return v
}
function columns(h,E,p){
  let Y=Array(2*E+1).fill(0);
  Y[0]=-pow(2,E,p);Y[2*E]=1;
  let U=[1];
  for(let [n,e] of allowed(h,E))U=mul(U,orbit(n,e,p),p);
  return [quotient(Y,U,p),U.length-1]
}

// D is the Frobenius quotient at p, modulo X^N-z.
// Solve (1-X^p)D=V along the single cycle with step p.
function logVector(h,E,p){
  const N=2*h*E,z=inv(pow(2,E,p),p);
  requireOK(z!=1&&N%p!=0);
  const V=new Int32Array(N);
  const C=((pow(2,p-1,p*p)-1)/p)*inv(2*h,p)%p;
  for(let i=1;i<=p;i++){
    const v=i==p?C:-inv(i,p);
    V[i%N]=(V[i%N]+v*pow(z,Math.floor(i/N),p))%p
  }
  let y=0,j=0;
  for(let k=0;k<N;k++){
    j+=p;y=(y*pow(z,Math.floor(j/N),p)+V[j%N])%p;j%=N
  }
  const D=new Int32Array(N);
  D[0]=y*inv(1-pow(z,p,p),p)%p;
  for(let k=1;k<=N;k++){
    let t=j+p;
    let x=(D[j]*pow(z,Math.floor(t/N),p)+V[t%N])%p;
    j=t%N;
    if(k<N)D[j]=x;
    else requireOK(j==0&&(x-D[0])%p==0)
  }
  return D
}
function nullity(h,E,p){
  const N=2*h*E,[Q,d]=columns(h,E,p),D=logVector(h,E,p);
  const nz=[],M=[];let rank=0;
  for(let i=0;i<Q.length;i++)if(Q[i])nz.push([i,Q[i]]);
  function add(v){
    let row=new Int32Array(d);
    for(let [s,w] of nz)for(let i=0;i<d;i++)row[i]=(row[i]+v[s+i]*w)%p;
    for(let i=0;i<d;i++){
      if(!row[i])continue;
      if(M[i]){
        let a=row[i],T=M[i];
        for(let j=i;j<d;j++)row[j]=(row[j]-a*T[j])%p
      }else{
        let a=inv(row[i],p);
        for(let j=i;j<d;j++)row[j]=row[j]*a%p;
        M[i]=row;rank++;break
      }
    }
  }
  if(h==1){
    const v=Array(2*E).fill(0);
    v[v.length-1]=1;add(v);
    v.fill(0);
    for(let k=1;k<2*E;k+=2)
      v[k]=(1+3*Number((k+1)%3==0))*pow(-2,(k-1)/2,p)%p;
    add(v)
  }
  const Z=pow(2,E,p);
  for(let u=1;u<N&&rank<d;u+=2){
    if(gcd(u,N)!=1)continue;
    const v=new Int32Array(2*E);
    const a=chi(u)*pow(inv(2,p),(u-1)/2,p);
    for(let k=0,w=1;k<2*E;k++,w=w*a%p){
      const t=u*(1+h*k);
      v[k]=D[t%N]*w%p*pow(Z,Math.floor(t/N),p)%p
    }
    add(v)
  }
  return [d,d-rank]
}


// Exact zero relations. Polynomial coefficients in the local block bases.
const zeros={
  1:[{0:-1,4:1},{0:-1,2:-1,8:1},{0:-2,12:1},
     {2:-2,10:2,13:-2,14:1},{0:-4,15:1},{0:-3,6:-1,16:1},
     {0:-8,5:-4,7:4,21:1}],
  2:[{4:-2,6:2,7:2,12:2,14:1,15:-1,18:1},
     {5:-8,6:16,7:8,12:16,13:-8,14:8,15:-8,23:1}],
  3:[{1:-2,3:-3,5:1},{1:12,3:12,7:4,16:-8,17:8,18:-4,19:-2,20:2,22:-1,23:1}],
  5:[{1:-3,3:1,4:8,5:-4,6:-10,7:-5,9:-1,12:-4,13:2,14:-2,15:2}]
};
function block(j){
  let n=60/gcd(60,j);
  if(n==1)return [0,2]
  if(n==2)return [2,2]
  if(n==4)return [chi(j)==1?4:6,2]
  if(n==6)return [8,4]
  if(n==12&&chi(j)==-1)return [12,4]
  if(n==20&&chi(j)==-1)return [16,8]
  return [0,0]
}
// Phi_(120h)(Z) = Phi_30(Z^(4h)).
function reduceZ(f,h){
  let T=4*h,d=8*T;
  for(let k=f.length-1;k>=d;k--){
    const x=f[k];
    if(!x)continue;
    f[k-T]-=x; f[k-3*T]+=x; f[k-4*T]+=x;
    f[k-5*T]+=x; f[k-7*T]-=x; f[k-8*T]-=x
  }
  return f.slice(0,d)
}
function coordinates(h,v){
  const N=120*h,r=h==1?0:1, rows=Array.from({length:32*h},()=>Array(N).fill(0));
  for(let j=0;j<N;j++){
    let [b,m]=block(j);if(!m)continue
    let a=Array(N).fill(0n);
    for(let i=0;i<m;i++)if(v[b+i]){
      const t=BigInt(v[b+i]*2**Math.floor(i/2)),s=j*(r+h*i);
      if(i%2){a[(s+N/8)%N]+=t;a[(s+7*N/8)%N]+=t}
      else a[s%N]+=t
    }
    reduceZ(a,h).forEach((x,k)=>rows[k][j]=Number(x))
  }
  return rows.filter(c=>c.some(x=>x))
}
// Multiply by Y-Z^(-j), using Y^h = Z^(N/8)+Z^(-N/8).
function product(c,h,sign){
  const N=120*h, fresh=()=>Array.from({length:h},()=>Array(N).fill(0n));
  let A=fresh();A[0][0]=1n;
  for(let j=0;j<N;j++)for(let rep=0;rep<sign*c[j];rep++){
    let B=fresh()
    for(let i=0;i<h;i++)for(let k=0;k<N;k++){
      let x=A[i][k];if(!x)continue;
      B[i][(k+N-j)%N]-=x;
      if(i<h-1)B[i+1][k]+=x;
      else{B[0][(k+N/8)%N]+=x;B[0][(k+7*N/8)%N]+=x}
    }
    A=B
  }
  return A.flatMap(f=>reduceZ(f,h))
}
function angles(h){
  const N=120*h,S=10n**12n,R=BigInt(2*h)
  let x=0n,b=S;while(b-x>1n){let c=(b+x)/2n;if(2n*c**R<=S**R)x=c;else b=c}
  let sn=Array.from({length:N},(_,j)=>{
    let u=2n*BigInt(j>N/2?j-N:j)*3141590000000n/BigInt(N);
    let term=u,s=u;
    for(let i=3;i<=31;i+=2){term=-term*u*u/(S*S*BigInt(i*(i-1)));s+=term}
    return s
  });
  let a=Array(N).fill(0n),y=S;
  for(let i=1;i<=80*h;i++){
    y=y*x/S
    for(let j=0;j<N;j++)a[j]+=sn[(i*j)%N]*y/(S*BigInt(i))
  }
  return a
}
function checkZeros(){
  let cnt=0,maxNorm=0;
  for(let h of [1,2,3,5]){
    const A=angles(h),piv=new Set();
    for(const v of zeros[h]){
      const k=Math.max(...Object.keys(v).map(Number));
      requireOK(!piv.has(k));piv.add(k)
      const columns=coordinates(h,v);requireOK(columns.length>0);
      for(const c of columns){
        let size=c.reduce((t,v)=>t+Math.abs(v),0);
        maxNorm=Math.max(size,maxNorm);requireOK(size<=176);
        requireOK(c.reduce((a,b)=>a+b,0)==0);
        const P=product(c,h,1),Q=product(c,h,-1);
        requireOK(P.every((x,i)=>x===Q[i]));
        const t=c.reduce((s,x,j)=>s+BigInt(x)*A[j],0n);
        requireOK(-100000000n<t && t<100000000n);cnt++
      }
    }
  }
  requireOK(cnt==58);say('Zero tests passed',cnt,maxNorm)
}

function main(){
  let pool=cases(),list=pool.filter(([h,E])=>sieve(h,E));
  say('Orbit labels, first sieve, second sieve',norms.length,pool.length,list.length);
  requireOK(norms.length==34&&pool.length==322&&list.length==159);
  checkZeros();
  const wanted={1:6,2:4,3:4,4:2,5:3,7:3,9:1,11:1,13:1};
  const p=1009;
  requireOK(factor(p).length==1&&factor(p)[0]==p);
  let total=0,full=0;
  say('h E D nullity zeros valueBound phi contribution');
  for(const [h,E] of list){
    const [d,u]=nullity(h,E,p),k=(zeros[h]||[]).length;
    requireOK(u-k==(wanted[h]||0));
    if(!u)full++;
    else say(h,E,d,u,k,u-k,phi(h),phi(h)*(u-k));
    total+=phi(h)*(u-k)
  }
  say('Full rank',full,'Upper bound',total);
  requireOK(full==150&&total==80)
}
main();