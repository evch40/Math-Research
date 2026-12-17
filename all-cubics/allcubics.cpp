#include <algorithm>
#include <immintrin.h>
#include <cstdlib>
#include <cstdio>
#include <cassert>
#ifdef NDEBUG
#error assertions_must_be_enabled
#endif
#include <vector>
using namespace std;
using L=__int128_t;
struct C{
 L a=0,b=0;
 C()=default;
 C(L x,L y=0):a(x),b(y){}
 L real()const{return a;}
 L imag()const{return b;}
 C operator-()const{return {-a,-b};}
 C& operator+=(C x){a+=x.a;b+=x.b;return *this;}
 C& operator*=(L x){a*=x;b*=x;return *this;}
 friend C operator+(C x,C y){return {x.a+y.a,x.b+y.b};}
 friend C operator-(C x,C y){return {x.a-y.a,x.b-y.b};}
 friend C operator*(C x,C y){return {x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a};}
 friend C operator*(C x,L y){return {x.a*y,x.b*y};}
 friend C operator*(L x,C y){return {x*y.a,x*y.b};}
 friend bool operator==(C x,C y)=default;
};
L norm(C x){return x.a*x.a+x.b*x.b;}
C conj(C x){return {x.a,-x.b};}
using V=int __attribute__((vector_size(32)));
constexpr int U=4096,R=4096;
const int choose[7][7]={{1},{1,1},{1,2,1},{1,3,3,1},{1,4,6,4,1},
                        {1,5,10,10,5,1},{1,6,15,20,15,6,1}};
const int mul[4]={1,-1,2,-6};
L mag(L x){return x<0?-x:x;}
struct Box{
 int m[6]={},d[6]={};
 void split(Box& r){
  int k=max_element(d,d+6)-d;
  assert(d[k]>=2); d[k]/=2; r=*this;
  r.m[k]+=d[k];m[k]-=d[k];
 }
};

// At t Bernstein degree 4, spatial degree 6, nine columns:
// W_P, C(D,P), W_D, C(P,R_j), C(D,R_j), with actual P_gamma=P-gamma*D.
struct Patch{
 L b[5][3][4]={};
 L poly[5][9][4][4]={};
 Patch(int chart,int n,int d){
   L D[2]={d,d},T[2]={n,n+1};
   for(int i=0;i<2;i++)for(int j=0;j<2;j++){
     int k=i+j;
     L z=D[i]*D[j],s=T[i]*D[j],r=T[i]*T[j];
     if(chart==0){
       b[0][k][3]+=z;b[0][k][2]+=s;
       b[1][k][0]+=4*z;b[2][k][1]+=2*z;b[3][k][2]+=z;
       b[4][k][1]+=z;b[4][k][0]+=s;
     }else if(chart==1){
       b[0][k][2]+=z;b[0][k][3]+=s;
       b[1][k][0]+=2*z;b[1][k][1]+=2*s;
       b[2][k][1]+=z;b[2][k][2]+=s;
       b[3][k][2]+=s;
       b[4][k][0]+=z;b[4][k][1]+=s;
     }else{
       b[0][k][1]+=z;b[0][k][2]-=2*s;b[0][k][3]+=r;
       b[1][k][1]+=2*r;
       b[2][k][1]-=s;b[2][k][2]+=r;
       b[3][k][0]+=z;b[3][k][1]-=2*s;b[3][k][2]+=r;
       b[4][k][1]+=r;
     }
   }
   int f[9]={0,4,4,0,0,0,4,4,4},g[9]={0,0,4,1,2,3,1,2,3};
   for(int c=0;c<9;c++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)
   for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int r=0;r<=min(x,y);r++)
    poly[i+j][c][x-r][y-r]+=mul[r]*choose[x][r]*choose[y][r]*b[f[c]][i][x]*b[g[c]][j][y];
 }
 struct Raw {C v[5][9]={};};
 void edge(C a,C b,int D,Raw out[7])const{
   for(int i=0;i<4;i++)for(int j=0;j<4;j++){
    C p[7]={C(1,0)};
    for(int k=0;k<6;k++){
     C c=k<i?a:k<i+j?conj(a):C(D,0),d=k<i?b:k<i+j?conj(b):C(D,0);
     for(int r=k+1;r>=0;r--)p[r]=c*p[r]+(r?d*p[r-1]:C());
    }
    for(int k=0;k<5;k++)for(int h=0;h<9;h++)if(poly[k][h][i][j])
    for(int r=0;r<=6;r++)out[r].v[k][h]+=p[r]*poly[k][h][i][j];
   }
 }
};
struct Param{
 int ch,n,d,x,y,q;
 C r[3][3]; int scalar=32;
 // A fixed integer change of basis per coarse tile. The determinant,
 // not closeness to any proposed basis, is the only requirement.
 void make(){
  int a=4*n+2;    // 16 times the midpoint parameter for ch=0
  int u=2*x+1,v=2*y+1;
  auto rn=[](int r,int d){return (r+d/2)/d;};
  auto signed_rn=[&](int r,int d){return r<0?-rn(-r,d):rn(r,d);};
  if(ch){
    for(int j=0;j<3;j++)for(int i=0;i<3;i++)r[j][i]=i==j?32:0;
  }else if(n<7 || (x*x+x+y*y+y==0)){
    scalar=26;
    r[0][0]=18; r[0][1]=r[0][2]=0;
    r[1][0]=rn(a,4); r[1][1]=22; r[1][2]=0;
    r[2][0]=C(signed_rn(-4*u,9),signed_rn(-4*v,9));
    r[2][1]=rn(2*a,3); r[2][2]=32;
  }else{
    L best=L(1)<<48;
    int m=0,j=0;
    for(int e=0;e<=24;e++)for(int f=0;f<=24;f++){
      C z(e,f);L t=norm(L(6)*z*z-L(256)*C(u,v));
      if(t<best){m=e;j=f;best=t;}
    }
    r[0][0]=C(rn(a*m,32),rn(a*j,32));
    r[0][1]=C(a+m,j);r[0][2]=32;
    r[1][0]=-r[0][0];r[1][1]=C(a-m,-j);r[1][2]=32;
    r[2][0]=C(signed_rn(-4*u,3),signed_rn(-4*v,3));r[2][1]=0;r[2][2]=32;
  }
  C det=0;
  for(int i=0;i<3;i++){
    int j=(i+1)%3,k=(j+1)%3;
    det+=r[0][i]*(r[1][j]*r[2][k]-r[1][k]*r[2][j]);
    for(int h=0;h<3;h++)assert(mag(r[i][h].real())+mag(r[i][h].imag())<128);
  }
  assert(det!=C(0));
 }
 C gamma(int h)const{return C(x+(h&1),y+((h>>1)&1));}
 void normalize(const C* a,int h,C* p)const{
  C g=gamma(h);
  p[0]=L(q)*q*a[0]-L(2*q)*(a[1]*g).real()+a[2]*norm(g);
  for(int j=0;j<3;j++){
   p[j+1]=0;
   for(int s=0;s<3;s++)p[j+1]+=conj(r[j][s])*L(q)*(L(q)*a[s+3]-g*a[s+6]);
  }
  p[0]*=scalar;
 }
};
struct Res{L w[4]={},h[4]={};};
using B=short __attribute__((vector_size(32)));
using H=short __attribute__((vector_size(16)));
inline B pad(int x,int y){
 int w=(unsigned(short(x))&65535)|((unsigned(short(y))&65535)<<16);
 return (B)_mm256_set1_epi32(w);
}
struct Prep{
 B x[3],y[3],d[3],e[3];
 Prep(const Box& b){
  for(int i=0;i<3;i++){
   x[i]=pad(b.m[i],-b.m[i+3]);y[i]=pad(b.m[i+3],b.m[i]);
   d[i]=pad(b.d[i],b.d[i+3]);e[i]=pad(b.d[i+3],b.d[i]);
  }
 }
};
inline V dot(B a,B b){return (V)_mm256_madd_epi16((__m256i)a,(__m256i)b);}
inline bool all(V x){return _mm256_movemask_ps((__m256)x)==255;}
struct Site{
 B c[3]={};
 H wt,ew,eh;
 void init(const Patch::Raw& r,Res er,const Param& p) {
  for(int h=0;h<8;h++){
   C t[4];p.normalize(r.v[h>=4?4:0],h,t);
   L m=1;for(int j=0;j<4;j++)m=max(m,mag(t[j].real())+mag(t[j].imag()));
   L f=(m+R-1)/R;
   wt[h]=t[0].real()/f;
   L w=er.w[h%4],e=er.h[h%4];
   L E=(w+f-1)/f+1,F=(e+f-1)/f+12;
   if(E>7*R||F>7*R){wt[h]=ew[h]=eh[h]=0;continue;}
   ew[h]=E;eh[h]=F;
   for(int i=0;i<3;i++)c[i][2*h]=t[i+1].real()/f,c[i][2*h+1]=t[i+1].imag()/f;
  }
 }
 unsigned long mask(const Prep& p)const{
  V x={},y={},r={},s={},h={},k={};
  const B pos=pad(1,-1);
  for(int i=0;i<3;i++){
   B v=c[i],a=(B)_mm256_abs_epi16((__m256i)v);
   x+=dot(v,p.x[i]); y+=dot(v,p.y[i]);r+=dot(a,p.d[i]);s+=dot(a,p.e[i]);
   B b=(B)_mm256_shufflehi_epi16(_mm256_shufflelo_epi16((__m256i)v,177),177);
   B g=(B)_mm256_abs_epi16((__m256i)(v+(B)_mm256_sign_epi16((__m256i)b,(__m256i)pos)));
   h+=dot(g,p.d[i]);k+=dot(g,p.e[i]);
  }
  V w=__builtin_convertvector(wt,V)*U,e=__builtin_convertvector(ew,V)*U,f=__builtin_convertvector(eh,V)*U;
  V u=x+w, v=e+f;
  // geometry fixed masks: y-only unchanged. 
  auto M8=[&](V X,V r,V H,V K,V E){
    int a=0;
    if(all(X>r+E))a|=1;
    if(all(-X>r+E))a|=16;
    if(all(X+y>H+E))a|=2;
    if(all(-X-y>H+E))a|=32;
    if(all(y-X>K+E))a|=8;
    if(all(X-y>K+E))a|=128;
    return a;
  };
  int Y=(all(y>s+f)?4:0)+(all(-y>s+f)?64:0);
  int W=M8(w,V{},s,s,e+f), WH=M8(u,r,h,k,e+f), X=M8(x,r,h,k,f);
  int A=M8(w+w+x,r,h,k,e+e+f);
  y+=y;
  int B=M8(w+x+x,r+r,h+h,k+k,e+f+f); // y must also be doubled for this endpoint
  y+=y;
  int D=M8(w+4*x,4*r,4*h,4*k,e+4*f);
  return (Y|(W&A)) | ((Y|(A&WH))<<8) | ((Y|(WH&B))<<16) | (unsigned(Y|(B&D))<<24) | (static_cast<unsigned long>(Y|(D&X))<<32);

 }
};
struct Grid{
 int N=0; vector<Site> sites;
 mutable vector<unsigned long> tag; mutable vector<int> mark,q;
 void init(const Param& p,int chart,int D,int dx){
   Patch z0(chart,p.n,p.d);
   N=(p.ch?6:p.n*4>9*p.d?8:7)*D+1;int n=N*N;
   sites.resize(n);tag.resize(n);mark.resize(n);q.resize(n);
   vector<Res> err(n);vector<Patch::Raw> z(n);
   for(int y=0;y<N;y++)for(int x=0;x<N;x++){
    int j=y*N+x;
    C a(x-N/2+dx,y-N/2);
    for(int dir=0;dir<2;dir++){
     if((dir?y:x)==N-1)continue;
     int l=j+(dir?N:1);
     Patch::Raw g[7];
     z0.edge(a,a+C(1-dir,dir),D,g);
     z[j]=g[0];z[l]=g[6];
     for(int r=0;r<=6;r++)for(int k=0;k<5;k++){
      C base[9];L w=choose[6][r]*choose[4][k],den=24*w;
      for(int i=0;i<9;i++){
       C e=g[0].v[0][i]*L((6-r)*(4-k))+g[0].v[4][i]*L((6-r)*k)+g[6].v[0][i]*L(r*(4-k))+g[6].v[4][i]*L(r*k);
       base[i]=g[r].v[k][i]*L(24)-e*w;
      }
      for(int h=0;h<4;h++){
        C t[4];p.normalize(base,h,t);
        L W=mag(t[0].real())+12*p.scalar*mag(g[r].v[k][2].real()),H=0;
        for(int i=1;i<4;i++)H+=2*max(mag(t[i].real()),mag(t[i].imag()));
        W=(W+den-1)/den;H=(H+den-1)/den;
        for(int u:{j,l}){err[u].h[h]=max(err[u].h[h],H);err[u].w[h]=max(err[u].w[h],W);}
      }
     }
    }
   }
   for(int j=0;j<n;j++)sites[j].init(z[j],err[j],p);
 }

 // Winding is detected by inconsistency of lifted vertex charts.
 static int arc(int a,int b){return (b-a+12)%8-4;}
 bool loop(int s)const{
  int n=N*N;
  fill(mark.begin(),mark.end(),0);
  for(int i=0;i<n;i++)if((tag[i]&(255UL<<s))&&!mark[i]){
   int a=0,z=0;q[z++]=i;mark[i]=1000000;
   while(a<z){
    int v=q[a++],t=tag[v]>>s&255,tv=__builtin_ctz(t);
    for(int u:{v-N,v+N,v-1,v+1}){
     if(u<0||u>=n||((u==v-1||u==v+1)&&u/N!=v/N))continue;
     int w=t&(tag[u]>>s);
     if(!w)continue;
     int j=__builtin_ctz(w),t1=__builtin_ctzl(tag[u]>>s);
     int d=mark[v]+arc(tv,j)+arc(j,t1);
     if(mark[u]){if(mark[u]!=d)return true;}else{mark[u]=d;q[z++]=u;}
    }
   }
  }
  return false;
 }
 int test(const Prep& b,int mask)const{
  for(int i=0;i<N*N;i++)tag[i]=sites[i].mask(b);
  for(int i=0;i<5;i++) if((mask&(1<<i))&&loop(8*i))mask-=1<<i;
  return mask;
 }
};

struct Item{Box b;int mm;};
struct Job{
 Param p;
 int start,lim;
 Grid grids[4][2];
 unsigned long nodes=0;
 vector<Item> leaves;
 void run(Box b,int lev,int mm) {
   nodes++;
   if(lev>=6 && (lev%2==0||lev==lim||lev==start)){
     int l=lev<11?0:lev<15?1:lev<21?2:3;
     int D[]={4,5,7,9};
     Prep test(b);
     for(int j=0;j<=p.ch;j++){
       Grid& G=grids[l][j];
       if(!G.N){
         G.init(p,p.ch+j,D[l],p.ch?0:-(2*p.n+1)*D[l]/(6*p.d));
       }
       mm=G.test(test,mm);
       if(!mm)return;
     }
   }
   if(lev>=lim){leaves.push_back({b,mm});return;}
   Box z;b.split(z);run(b,lev+1,mm);run(z,lev+1,mm);
 }
};
L floor1024(int g){
 L s=0;
 for(int i=24;i>=0;i--){
   L h=s+(1<<i);if(h*h<=L(g)*1024*1024)s=h;
 }
 return s;
}
bool keep(const Param& p) {
 int x=p.x+(p.x<0),g=x*x+p.y*p.y;
 if(9*g>16*p.q*p.q)return false;
 if(p.ch&&p.n==0)return true;
 L d=p.ch?p.n:p.d,v=p.ch?p.d:p.n+1,q=p.q;
 L small=floor1024(g);
 L tilt=floor1024(p.x*p.x+p.y*p.y)+p.x*1024;
 L b=v*v*q*1024-3*d*d*small;
 return b>=0 && b*b>=2*v*v*d*d*tilt*q*1024;
}
struct Work {
 unsigned long nodes[3]={},left[3]={},patch[3]={};
 void sub(Param p,const vector<Item>& items,int level,int start) {
   if(!keep(p)||items.empty())return;
   Job j;j.p=p;j.start=start;j.lim=level==0?14:level==1?19:23;
   for(const Item& u:items)j.run(u.b,start,u.mm);
   nodes[level]+=j.nodes;left[level]+=j.leaves.size();patch[level]++;
   if(j.leaves.empty())return;
   if(level==2){
     printf("pending %d %d/%d %d %d/%d size %zu\n",p.ch,p.n,p.d,p.x,p.y,p.q,j.leaves.size());
     fflush(stdout);return;
   }
   for(int n=0;n<8;n++) {
     Param r=p;r.n=r.n*2+(n>>2);r.d*=2;r.q*=2;
     r.x=r.x*2+((n>>1)&1);r.y=r.y*2+(n&1);
     sub(r,j.leaves,level+1,j.lim);
   }
 }
};
int main(int argc,char**argv) {
 static_assert(sizeof(unsigned long)>=8 && sizeof(short)==2 && sizeof(int)==4);
 int lo=argc>1?atoi(argv[1]):0,hi=argc>2?atoi(argv[2]):512;
 if(lo<0||lo>=hi||hi>512)return 2;
 unsigned long pending=0;
 for(int id=lo;id<hi;id++){
   int k=id/32,ch=(k>=12),n=k-12*ch,x=(id/4)%8-4,y=id%4;
   Param p={ch,n,ch?12:4,x,y,3};
   if(!keep(p))continue;
   p.make();
   vector<Item> items;
   for(int i=0;i<12;i++){
     Box b;fill(b.d,b.d+6,U);b.d[i%6]=0;b.m[i%6]=i<6?U:-U;
     items.push_back({b,31});
   }
   Work w;w.sub(p,items,0,0);
   printf("%3d",id);
   for(int i=0;i<3;i++)printf(" %lu/%lu/%lu",w.patch[i],w.nodes[i],w.left[i]);
   printf("\n");fflush(stdout);
   pending+=w.left[2];
 }
 printf("range %d %d pending %lu\n",lo,hi,pending);
 return pending!=0;
}
