// Exact rank calculation for c=3/2 and 4/3. Run with node frac_verify.js.
// The accompanying text gives the inequalities, the Frobenius quotient
// argument and the explicit real-logarithm identities at h=1.
// Integer powers in the norm calculation are evaluated with BigInt.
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
// The conductor of sqrt(c) is 2d. Labels n = d (mod 2d) split in two.
// For such n the sign e = -1 labels phases with positive character.
function verify(a){
const b=a-1,d=a==3?12:6,B=2*a;
const chi=n=>a==3?([1,5,19,23].includes(n%24)?1:-1):([1,11].includes(n%12)?1:-1);
const signs=n=>n%(2*d)==d?[-1,1]:[0];
function norm(n,e){
  const m=e?n/d:n;
  let U=1n,V=1n;
  for(const k of div(m)){
    const f=mu(k);
    if(!f||e&&gcd(k,d)!=1)continue;
    const j=BigInt(m/k),x=BigInt(a)**j,y=BigInt(b)**j,t=BigInt(e*chi(k));
    const D=!e?x-y:
      a==3?x*x+y*y+3n*x*y+t*(x+y)*6n**((j+1n)/2n):
           x+y+t*2n**j*3n**((j+1n)/2n);
    if(f>0)U*=D;else V*=D
  }
  requireOK(U%V==0n&&U>0n);
  return U/V
}
function getLabels(){
  let R=[];
  for(let n=1;n<=32768;n++){
    const f=phi(n);
    if(f>=128)continue;
    for(let e of signs(n)){
      let T=norm(n,e);
      if(T>=BigInt(2*B*d)*BigInt(n*n))continue;
      let t=Number(T),P=t/gcd(n,t);
      requireOK(Number.isSafeInteger(t));
      if(P*gcd(d,n)<2*B*d*n){
        requireOK(P==1?d%n==0:P>n);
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
    for(let h=k;h<2*B*E;h+=k){
      let g=2*E;
      while(gcd(h,g)>1)g/=gcd(h,g);
      if(h<B*g)hh.add(h)
    }
    for(;i<norms.length;i++){
      let [n,e,P]=norms[i];
      if(P==1)continue;
      let a=lcm(E,n),b=k*P;
      requireOK(Number.isSafeInteger(b));
      if(b<2*B*a)walk(i+1,a,b)
    }
  }
  walk(0,d,1);
  return [...hh].sort((x,y)=>x-y).map(h=>[
    h,norms.reduce((a,[n,e,P])=>h%P?a:lcm(a,n),d)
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
  const sum=div(K).reduce((a,g)=>a+phi(K/g)*Math.min(h*h,B*B*g*g),0);
  requireOK(Number.isSafeInteger(d*sum));
  return d*sum>=K*h*h;
}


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
// Root polynomial of a single irreducible orbit over the rationals.
function orbit(n,e,p){
  const c=a*inv(b,p)%p,m=e?n/d:n,C=pow(c,m,p);
  const K=!e?0:e*(a==3?3:2)*pow(c,(m-1)/2,p)%p;
  let v=!e?[-C,0,1] : a==3?[C*C%p,K*C%p,3*C%p,K,1]:[C,K,1];
  let w=Array(m*(v.length-1)+1).fill(0);
  for(let i=0;i<v.length;i++)w[m*i]=v[i];
  for(const k of div(m))if(k<m&&(!e||gcd(m/k,d)==1))
    w=quotient(w,e?orbit(d*k,e*chi(m/k),p):orbit(k,0,p),p);
  return w;
}
function columns(h,E,p){
  let Y=Array(2*E+1).fill(0);
  Y[0]=-pow(a*inv(b,p),E,p);Y[2*E]=1;
  let U=[1];
  for(let [n,e] of allowed(h,E))U=mul(U,orbit(n,e,p),p);
  return [quotient(Y,U,p),U.length-1]
}

// D is the Frobenius quotient at p, modulo X^N-z.
// Solve (1-X^p)D=V along the single cycle with step p.
function logVector(h,E,p){
  const N=2*h*E,z=inv(pow(a*inv(b,p),E,p),p);
  requireOK(z!=1&&N%p!=0);
  const V=new Int32Array(N);
  const C=((pow(a,p-1,p*p)-pow(b,p-1,p*p))/p)*inv(2*h,p)%p;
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
  // At h=1 the numerator-prime valuation forces the constant Fourier term to vanish.
  if(h==1){
    const v=Array(2*E).fill(0);
    v[v.length-1]=1;add(v);
  }
  const Z=pow(a*inv(b,p),E,p);
  for(let u=1;u<N&&rank<d;u+=2){
    if(gcd(u,N)!=1)continue;
    const v=new Int32Array(2*E);
    const scalar=chi(u)*pow(b*inv(a,p),(u-1)/2,p);
    for(let k=0,w=1;k<2*E;k++,w=w*scalar%p){
      const t=u*(1+h*k);
      v[k]=D[t%N]*w%p*pow(Z,Math.floor(t/N),p)%p
    }
    add(v)
  }
  return [d,d-rank]
}


const pool=cases(),list=pool.filter(([h,E])=>sieve(h,E));
const [labels,count,kept,expected]=a==3?[12,85,55,5]:[13,64,43,1];
requireOK(norms.length==labels&&pool.length==count&&list.length==kept);
for(const p of [1009,1013])requireOK(factor(p).length==1&&factor(p)[0]==p);
requireOK(norm(1,0)==1n&&norm(d,-1)==1n);
let total=0,full=0;
say('c, orbit labels, first sieve, second sieve',a+'/'+b,norms.length,pool.length,list.length);
say('h E D nullity zeros valueBound phi contribution');
for(const [h,E] of list){
  // The exceptional case has (3/2)^9 = 1 modulo 1009.
  const p=(a==3&&h==181)?1013:1009;
  requireOK((p==1013)==(pow(a*inv(b,1009),E,1009)==1));
  const [degree,u]=nullity(h,E,p);
  // The direct logarithmic identities in the text give k independent zeros.
  const k=h==1?(a==3?2:1):0;
  requireOK(u-k==((h==1||a==3&&h==5)?1:0));
  if(!u)full++;
  else say(h,E,degree,u,k,u-k,phi(h),phi(h)*(u-k));
  total+=phi(h)*(u-k)
}
requireOK(full==(a==3?53:42)&&total==expected);
say('Full rank',full,'Upper bound',total);
return total;
}
const sum=verify(3)+verify(4);
requireOK(sum==6);
say('Total upper bound for the two fractional slopes',sum);
