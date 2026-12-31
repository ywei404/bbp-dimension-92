// BBP: exact upper bound for the space of ternary multipliers.
// Run with node tern_all.js. No imports.
// Unbounded integers use BigInt. Other integer products stay below 2^53.
// Section 12 provides the order bounds, two zeros and lower bound.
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
const chi=n=>[1,11].includes(n%12)?1:-1;
const signs=n=>n%12==6?[-1,1]:[0];
// The two signs at n=6m with m odd label the split orbits.
// In a split product only quotients coprime to 6 enter.
function norm(n,e){
  let m=e?n/6:n,a=1n,b=1n;
  for(const d of div(m)){
    if(e&&(m/d)%3==0)continue;
    const u=mu(m/d);
    if(!u)continue;
    const v=e?3n**BigInt(d)+1n+BigInt(e*chi(m/d))*3n**BigInt((d+1)/2)
             :3n**BigInt(d)-1n;
    if(u>0)a*=v;else b*=v
  }
  requireOK(a%b==0n);
  return a/b
}
function getLabels(){
  let R=[];
  for(let n=1;n<=2400;n++){
    const f=phi(n)/(n%12==6?2:1);
    if(f>=20)continue;
    for(let e of signs(n)){
      let T=norm(n,e);
      if(T>=96n*BigInt(n*n))continue;
      let t=Number(T),P=n<=2?1:t/gcd(n,t);
      if(P*gcd(12,n)<96*n){
        requireOK(P==1?12%n==0:P>n);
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
  walk(0,12,1);
  return [...hh].sort((x,y)=>x-y).map(h=>[
    h,norms.reduce((a,[n,e,P])=>h%P?a:lcm(a,n),12)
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
    let T=Number(norm(n,e)),P=n<=2?1:T/gcd(n,T);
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
  let d=e?n/6:n,v=Array(2*d+1).fill(0);
  v[0]=(e?1:-1)*pow(3,d,p);v[2*d]=1;
  if(e)v[d]=e*pow(3,(d+1)/2,p);
  for(let k of div(d))if(k<d&&(!e||(d/k)%3)){
    let F=e?orbit(6*k,e*chi(d/k),p):orbit(k,0,p);
    v=quotient(v,F,p)
  }
  return v
}
function columns(h,E,p){
  let Y=Array(2*E+1).fill(0);
  Y[0]=-pow(3,E,p);Y[2*E]=1;
  let U=[1];
  for(let [n,e] of allowed(h,E))U=mul(U,orbit(n,e,p),p);
  return [quotient(Y,U,p),U.length-1]
}

// D is the Frobenius quotient at p, modulo X^N-z.
// Solve (1-X^p)D=V along the single cycle with step p.
function logVector(h,E,p){
  const N=2*h*E,z=inv(pow(3,E,p),p);
  requireOK(z!=1&&N%p!=0);
  const V=new Int32Array(N);
  const C=((pow(3,p-1,p*p)-1)/p)*inv(2*h,p)%p;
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
  // The valuation at 3 kills the last coefficient when r=1 and h=1.
  if(h==1){
    let v=Array(2*E).fill(0);
    v[v.length-1]=1;
    add(v)
  }
  const Z=pow(3,E,p);
  for(let u=1;u<N&&rank<d;u+=2){
    if(gcd(u,N)!=1)continue;
    const v=new Int32Array(2*E);
    const a=chi(u)*pow(inv(3,p),(u-1)/2,p);
    for(let k=0,w=1;k<2*E;k++,w=w*a%p){
      const t=u*(1+h*k);
      v[k]=D[t%N]*w%p*pow(Z,Math.floor(t/N),p)%p
    }
    add(v)
  }
  return [d,d-rank]
}



// Two linearly independent kernel vectors for h=1 can be seen by hand.
// Write beta_j=sqrt(3)*zeta_24^j and delta_j=1-1/beta_j.
// Use weights beta*H(beta) on the three blocks {0,12},{6,18},{2,22}.
// The first zero has constant weights (2,-1,-1), since the three products
// of paired delta values are 2/3, 4/3, 1/3, all with cancelling arguments.
// The second uses (0,beta,3-2*beta). Indeed delta_6=2*delta_2 and
// delta_18=2*delta_22, with beta_6=2*beta_2-3 and beta_18=-beta_6.
// All weights at remaining indices are zero. The polynomials H exist
// over Q by the Chinese remainder theorem, since beta never vanishes.
function main(){
  const pool=cases(),list=pool.filter(([h,E])=>sieve(h,E));
  say('Orbit labels, first sieve, second sieve',norms.length,pool.length,list.length);
  requireOK(norms.length==16&&pool.length==65&&list.length==35);
  const wanted={1:1,2:2,3:1,5:1};
  const p=1009;
  requireOK(factor(p).length==1&&factor(p)[0]==p);
  let total=0,full=0;
  say('h E D nullity zeros valueBound phi contribution');
  for(const [h,E] of list){
    const [d,u]=nullity(h,E,p),k=h==1?2:0;
    requireOK(u-k==(wanted[h]||0));
    if(!u)full++;
    else say(h,E,d,u,k,u-k,phi(h),phi(h)*(u-k));
    total+=phi(h)*(u-k)
  }
  say('Full rank',full,'Upper bound',total);
  requireOK(full==31&&total==9)
}
main();
