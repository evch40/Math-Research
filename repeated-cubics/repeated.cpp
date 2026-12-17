// Bernstein/grid certificate for all cubic pairs with a repeated root.
// No arguments: verify the whole domain. Exit zero means no remaining box.
// g++ -std=c++20 -O3 -march=native repeated.cpp -o repeated
#include <algorithm>
#include <cassert>
#include <complex>
#include <iostream>
#include <vector>
using namespace std;
using L=__int128_t;
using C=complex<L>;
using V=int __attribute__((vector_size(32)));
constexpr int U=16384,R=8192;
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
// First polynomial, then the three basis polynomials of the difference.
// Coefficients in the order [polynomial][u-degree][z-degree].
struct Patch{
 L b[4][3][4]={};
 L poly[5][4][4][4]={};
 Patch(int chart,int n,int d){
   L D[2]={d,d},T[2]={n,n+1};
   for(int i=0;i<2;i++)for(int j=0;j<2;j++){
     int k=i+j;
     L z=D[i]*D[j],s=T[i]*D[j],r=T[i]*T[j];
     if(chart==0){
       b[0][k][3]+=z;b[0][k][2]+=s;
       b[1][k][0]+=4*z;b[2][k][1]+=2*z;b[3][k][2]+=z;
     }else if(chart==1){
       b[0][k][2]+=z;b[0][k][3]+=s;
       b[1][k][0]+=2*z;b[1][k][1]+=2*s;
       b[2][k][1]+=z;b[2][k][2]+=s;
       b[3][k][2]+=s;
     }else{
       b[0][k][1]+=z;b[0][k][2]-=2*s;b[0][k][3]+=r;
       b[1][k][1]+=2*r;
       b[2][k][1]-=s;b[2][k][2]+=r;
       b[3][k][0]+=z;b[3][k][1]-=2*s;b[3][k][2]+=r;
     }
   }
   for(int c=0;c<4;c++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)
   for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int r=0;r<=min(x,y);r++)
    poly[i+j][c][x-r][y-r]+=mul[r]*choose[x][r]*choose[y][r]*b[0][i][x]*b[c][j][y];
 }
 // Spatial edge controls: z=(Z0+s Z1)/(D(1+s)).
 struct Raw {C v[5][4]={};};
 void edge(C a,C b,int D,Raw out[7])const{
   for(int i=0;i<4;i++)for(int j=0;j<4;j++){
    C p[7]={C(1,0)};
    for(int k=0;k<6;k++){
     C c=k<i?a:k<i+j?conj(a):C(D,0),d=k<i?b:k<i+j?conj(b):C(D,0);
     for(int r=k+1;r>=0;r--)p[r]=c*p[r]+(r?d*p[r-1]:C());
    }
    for(int k=0;k<5;k++)for(int h=0;h<4;h++)if(poly[k][h][i][j])
    for(int r=0;r<=6;r++)out[r].v[k][h]+=p[r]*poly[k][h][i][j];
   }
 }
};
// Restrict the arguments to 8 open half-planes, equally spaced.
// The low and high bytes refer to the two size intervals.
struct Test{
 V v[6],a[6];
 int w,err,errh;
 void init(C p[4],L eW,L eH){
   assert(!p[0].imag());
   L m=1;
   for(int j=0;j<4;j++)m=max(m,mag(p[j].real())+mag(p[j].imag()));
   L h=(m+R-1)/R;
   w=(int)(p[0].real()/h);
   err=(int)min(L(8*R),(eW+eH+h-1)/h+7);
   errh=(int)min(L(8*R),(eH+h-1)/h+7);
   for(int j=0;j<6;j++){
     C f=p[1+j%3];if(j>=3) f*=C(0,1);
     L x=f.real(),y=f.imag();
     L t[8]={x,x+y,y,y-x,0,y,y,y};
     for(int i=0;i<8;i++){
       v[j][i]=(int)(t[i]/h);a[j][i]=abs(v[j][i]);
     }
   }
 }
 int mask(const Box& b)const{
   // First four projections of H, then of i Im H; opposite normals by negation.
   V m={},d={};
   for(int j=0;j<6;j++){m+=v[j]*b.m[j];d+=a[j]*b.d[j];}
   int out=0;
   for(int i=0;i<4;i++){
    int k=1<<i,c=i<2?w*U:i==2?0:-w*U;
    int r=(i==2?errh:err)*U;
    int pos=m[i]-d[i],neg=-m[i]-d[i];
    if(pos+c>r){
     if(m[i+4]-d[i+4]+c>r)out|=k;
     if(pos>errh*U)out|=k<<8;
    }
    if(neg-c>r){
     if(-m[i+4]-d[i+4]-c>r)out|=k<<4;
     if(neg>errh*U)out|=k<<12;
    }
   }
   return out;
 }
};
struct Site{
 Test v[5];
 int mask(const Box& b)const{
  int r=v[0].mask(b)&v[4].mask(b);
  if(r) r&=v[2].mask(b);
  if(r) r&=v[1].mask(b)&v[3].mask(b);
  return r;
 }
};
struct Grid{
 int N=0; vector<Site> sites;
 mutable vector<int> tag,mark,q;
 void init(const Patch& p,int D,int dx){
   N=7*D+1;int n=N*N;
   sites.resize(n);tag.resize(n);mark.resize(n);q.resize(n);
   // Bound deviation from affine interpolation, independently of the box.
  struct E{L w[5]={},h[5]={};};
   vector<E> err(n);vector<Patch::Raw> z(n);
   for(int y=0;y<N;y++)for(int x=0;x<N;x++){
    int j=y*N+x;
    C a(x-N/2+dx,y-N/2);
    for(int dir=0;dir<2;dir++){
     if((dir?y:x)==N-1)continue;
     int l=j+(dir?N:1);
     Patch::Raw g[7];
     p.edge(a,a+C(1-dir,dir),D,g);
     z[j]=g[0];z[l]=g[6];
     for(int r=1;r<6;r++)for(int k=0;k<5;k++){
      L H=0,W=0;int den=6*choose[6][r];
      for(int i=0;i<4;i++){
        C e=g[r].v[k][i]*L(6)-(g[0].v[k][i]*L(6-r)+g[6].v[k][i]*L(r))*L(choose[6][r]);
        if(i)H+=2*max(mag(e.real()),mag(e.imag()));else W=mag(e.real());
      }
      H=(H+den-1)/den;W=(W+den-1)/den;
      for(int u:{j,l}){err[u].h[k]=max(err[u].h[k],H);err[u].w[k]=max(err[u].w[k],W);}
     }
    }
   }
   for(int j=0;j<n;j++)for(int k=0;k<5;k++)sites[j].v[k].init(z[j].v[k],err[j].w[k],err[j].h[k]);
 }
 // Winding is detected by inconsistency of lifted vertex charts.
 static int arc(int a,int b){return (b-a+12)%8-4;}
 bool loop(int s)const{
  int n=N*N;
  fill(mark.begin(),mark.end(),0);
  for(int i=0;i<n;i++)if((tag[i]&(255<<s))&&!mark[i]){
   int a=0,z=0;q[z++]=i;mark[i]=1000000;
   while(a<z){
    int v=q[a++],t=tag[v]>>s&255,tv=__builtin_ctz(t);
    for(int u:{v-N,v+N,v-1,v+1}){
     if(u<0||u>=n||((u==v-1||u==v+1)&&u/N!=v/N))continue;
     int w=t&(tag[u]>>s);
     if(!w)continue;
     int j=__builtin_ctz(w),t1=__builtin_ctz(tag[u]>>s);
     int d=mark[v]+arc(tv,j)+arc(j,t1);
     if(mark[u]){if(mark[u]!=d)return true;}else{mark[u]=d;q[z++]=u;}
    }
   }
  }
  return false;
 }
 int test(const Box& b,int mask)const{
  for(int i=0;i<N*N;i++)tag[i]=sites[i].mask(b);
  if((mask&1)&&loop(0))mask-=1;
  if((mask&2)&&loop(8))mask-=2;
  return mask;
 }
};
struct Job{
 // mm carries unresolved size intervals; first refinement keeps only these.
 int ch,u,d,depth;
 Grid grids[4][2]; long n=0,cert[4]={};
 vector<pair<Box,int>> open;
 void run(Box B,int lev,int mm){
  ++n;
  if(lev>=6){
    int l=lev<11?0:lev<16?1:lev<21?2:3;
    int N[]={3,5,7,10};
    if(d==32) N[3]=13;
    for(int j=0;j<=ch;j++){
     Grid& G=grids[l][j];
     if(!G.N) G.init(Patch(ch+j,u,d),N[l],ch?0:-(2*u+1)*N[l]/(4*d));
     mm=G.test(B,mm);
     if(!mm){cert[l]++;return;}
    }
  }
  if(lev>=depth){
    open.emplace_back(B,mm);
    return;
  }
  Box right;B.split(right);run(B,lev+1,mm);run(right,lev+1,mm);
 }
 void status()const{
  cout<<ch<<" "<<u<<"/"<<d<<" "<<n<<" "<<open.size();
  for(long a:cert)cout<<" "<<a;
  cout<<"\n"<<flush;
 }
};
int main(){
 long missed=0,sub=0,T=0,F=0;
 for(int ch=0;ch<=1;ch++)for(int u=0;u<(ch?8:24);u++){
  Job a{ch,u,ch?24:8,27};
  for(int i=0;i<9;i++){
   Box b;fill(b.d,b.d+6,U);b.d[i%6]=0;b.m[i%6]=i<6?U:-U;
   a.run(b,0,3);
  }
  a.status();T+=a.n;F+=a.open.size();
  if(ch||a.open.empty()){missed+=a.open.size();continue;}
  for(int e=0;e<4;e++){
   Job b{ch,4*u+e,32,34};
   for(auto [box,m]:a.open)b.run(box,27,m);
   b.status();
   if(!b.open.empty()){for(int v:b.open.front().first.m)cerr<<v<<" ";cerr<<endl;}
   missed+=b.open.size();sub+=b.n;
  }
 }
 cout<<"initial nodes "<<T<<", pending "<<F<<", remaining "<<missed<<", refinement "<<sub<<endl;
 return missed!=0;
}

