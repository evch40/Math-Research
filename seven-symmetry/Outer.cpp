// No-free-axis involutions with one or two swaps, 39 words,
// assuming every reflected-axis origin window has size 15.
// Standalone. GNU g++ -std=c++20 -O3 -march=native.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=2401,P=800;
using Row=array<int,4>; using Hist=array<int,7>;
using Words=bitset<N>; using Pairs=bitset<P>;
using Mask=uint32_t; using Count=uint64_t;
constexpr Mask FULL=(1u<<28)-1;
[[noreturn]] void fail(const char *s){cerr<<"FAIL: "<<s<<endl;exit(1);}
int pack(Row x){int v=0;for(int a:x)v=7*v+a;return v;}
int neg(int i){return (7-i)%7;}
int ab(int i){return min(i,neg(i));}
Mask letter(int i,int t){return 1u<<(7*i+t);}
int swaps;
Row row[N]; int inv[N], ix[N],rep[P],np;
Words nbr[N],paired[N],columns[4][128],adjacent[28];
Mask labels[N],privateEdge[N][N];
Pairs reach[N],compatible[P],universe;
uint64_t fixedCompatible[N]; int single[49],nf;
void init(){
  Mask neighbor[N]{};
  for(int x=0;x<N;x++){
    int q=x;
    for(int i=3;i>=0;i--){
      int t=q%7;q/=7;row[x][i]=t;
      labels[x]|=letter(i,t);neighbor[x]|=letter(i,(t+1)%7)|letter(i,(t+6)%7);
      columns[i][1<<t].set(x);
      adjacent[7*i+t].set(x);adjacent[7*i+(t+6)%7].set(x);
    }
    auto y=row[x];swap(y[0],y[1]);
    if(swaps==2)swap(y[2],y[3]);else y[2]=neg(y[2]),y[3]=neg(y[3]);
    inv[x]=pack(y);
    if(inv[x]==x)single[nf++]=x;
  }
  for(int i=0;i<4;i++)for(int b=1;b<128;b++)
    columns[i][b]=columns[i][b&(b-1)]|columns[i][b&-b];
  for(int x=0;x<N;x++)for(int y=0;y<N;y++){
    Mask t=neighbor[x]&labels[y];
    if(t)nbr[x].set(y);
    if(popcount(t)==1){
      int i=countr_zero(t)/7,a=row[x][i],b=row[y][i];
      privateEdge[x][y]=letter(i,(a+1)%7==b?a:b);
    }
  }
  for(int x=0;x<N;x++){
    paired[x]=nbr[x]&nbr[inv[x]];
    if(x<inv[x]&&nbr[x][inv[x]]){
      if(np>=P)fail("orbit capacity");
      ix[x]=ix[inv[x]]=np;rep[np]=x;universe.set(np++);
    }
  }
  for(int x=0;x<N;x++){
    for(int j=0;j<nf;j++)if(nbr[x][single[j]])fixedCompatible[x]|=1ull<<j;
    for(int j=0;j<np;j++)if(nbr[x][rep[j]])reach[x].set(j);
  }
  for(int i=0;i<np;i++)compatible[i]=reach[rep[i]]&reach[inv[rep[i]]];
}
// On each of the two other reflected coordinates, enumerate projected
// 7-by-7 matrices with both marginals 5557755 and the 3-by-3 window cap 8.
bool fits(const Hist& r){
  for(int t=0;t<7;t++)if(r[t]+r[(t+2)%7]+r[(t+4)%7]>8)return false;
  return true;
}
vector<Hist> histograms(int n){
  vector<Hist> h;Hist x;
  auto dfs=[&](auto&& f,int i,int k)->void{
    if(i==6){x[6]=k;h.push_back(x);return;}
    for(x[i]=0;x[i]<=k;x[i]++)f(f,i+1,k-x[i]);
  };
  dfs(dfs,0,n);return h;
}
int histogramIndex(Hist v){
  int b=0;
  for(int t=0;t<7;t++)b+=v[t]<<(3*t);
  return b;
}
int radiusIndex(Hist v){
  int b=0;
  for(int t=0;t<7;t++)b+=v[t]<<(3*ab(t));
  return b;
}
constexpr int H=3432; // binomial(14,7)
struct Profile { int may=0, must=0; };
Profile prof[56][H];int rad[4096],hid[1<<21],nxt[H][7];
void matrices(){
  auto small=histograms(5),large=histograms(7);
  int h=0;for(int k=0;k<=7;k++)for(Hist z:histograms(k))hid[histogramIndex(z)]=h++;
  if(h!=H)fail("partial histograms");
  for(int k=0;k<7;k++)for(auto z:histograms(k)){
    int r=histogramIndex(z);
    for(int i=0;i<7;i++)nxt[hid[r]][i]=hid[r+(1<<(3*i))];
  }
  int q=0;for(auto z:small)if(!(z[4]+z[5]+z[6]))rad[radiusIndex(z)]=q++;
  if(q!=56)fail("radius histograms");
  vector<Hist> group[4096];
  for(auto z:large)group[radiusIndex(z)].push_back(z);
  int count=0;
  for(auto A:small){
    if(A[1]!=A[6]||A[2]!=A[5]||A[3]!=A[4])continue;
    for(auto B:small){
      Hist W;
      for(int i=0;i<7;i++)W[i]=A[i]+B[i]+B[neg(i)];
      if(!fits(W))continue;
      for(auto Y:small){
        int r=0;bool ok=true;
        for(int i=0;i<=3;i++){
          int x=(i==3?7:5)-W[i]-Y[i]-Y[neg(i)];
          if(x<0||(!i&&x%2))ok=false;
          else r+=(i?x:x/2)<<(3*i);
        }
        if(!ok)continue;
        for(auto V:group[r]){
          Hist u,t,g;
          for(int i=0;i<7;i++){
            u[i]=Y[i]+Y[neg(i)]+V[i];t[i]=A[i]+B[i]+V[i];g[i]=Y[i]+B[i]+V[i];
          }
          if(!fits(u)||!fits(t)||!fits(g))continue;
          count++;
          int k=rad[radiusIndex(Y)],a[7],j=0;
          for(int i=0;i<7;i++)for(int l=0;l<V[i];l++)a[j++]=i;
          for(int mask=0;mask<127;mask++){
            int hist=0,left=0;
            for(int i=0;i<7;i++)if(mask>>i&1)hist+=1<<(3*a[i]);else left|=1<<a[i];
            auto &p=prof[k][hid[hist]];
            p.must=p.may?(p.must&left):left;p.may|=left;
          }
        }
      }
    }
  }
  if(count!=45298)fail("matrix count");
  cout<<"matrix count "<<count<<endl;
}
// The independent-coordinate window of 17 must include each label on every
// axis, and a pair separated only by that axis above each edge (i,i+1).
// tab[k][l][e] is the union of the supports of at most k letters covering
// all required labels l and meeting every still-uncovered edge e.
int tab[5][128][128];
void prepare(){
  for(int k=1;k<=4;k++)for(int l=0;l<128;l++)for(int e=0;e<128;e++)
    for(int s=0;s<128;s++)if(popcount(unsigned(s))<=k&&!(l&~s)&&!(e&~(s|(s>>1)|(s<<6))))tab[k][l][e]|=s;
}
int U[5],V[7],full[17],radius[2];
Count starts,completed,attempts;
Mask extendEdges(int v,int len,Mask m){
  for(int j=0;j<len;j++)m&=~privateEdge[v][full[j]];
  full[len]=v;return m;
}

// Necessary lift test. The pairs at the origin of the primary reflected
// coordinate must separate V in both orientations. Those at -2 have just
// one possible orientation, since A+B+V is a full 17-window.
bool chooseB(Pairs P,int k,const Pairs& forward,int must=0,int ban=0){
  int n=P.count();
  for(size_t i=P._Find_first();i<size_t(np)&&n>=k;i=P._Find_next(i)){
    int v=forward[i]?rep[i]:inv[rep[i]],h=must,l=ban;
    for(int j=0;j<5;j++){
      if(!nbr[v][rep[U[j]]])h|=1<<j;
      if(!nbr[v][inv[rep[U[j]]]])l|=1<<j;
    }
    P.reset(i);n--;
    if(!(h&l)&&(k==1||chooseB(P&compatible[i],k-1,forward,h,l)))return true;
  }
  return false;
}
bool chooseA(Pairs A,Pairs B,int k,const Pairs& forward){
  if(B.count()<5||int(A.count())<k)return false;
  for(size_t i=A._Find_first();i<size_t(np);i=A._Find_next(i)){
    A.reset(i);Pairs C=B&compatible[i];
    if(k==1?chooseB(C,5,forward):chooseA(A&compatible[i],C,k-1,forward))return true;
  }
  return false;
}
void lift(uint64_t F){
  completed++;
  Pairs P=universe,Q=universe;
  for(int v:V){P&=reach[v];Q&=reach[inv[v]];}
  Pairs A=P&Q,B=P^Q;
  for(int f:{1,3})if(popcount(F)>=f){
    // If there are three fixed suffixes, retaining just one for this test
    // is a relaxation; the two-swap case is the only possible such case.
    for(auto t=F;t;t&=t-1){
      auto D=reach[single[countr_zero(t)]];
      attempts++;
      if(chooseA(A&D,B&D,(5-f)/2,P))fail("compatible extension");
    }
  }
}
void completeV(Words p,int k,Mask labelsLeft,Mask edgesLeft,uint64_t F,int q=0,int r=0){
  if(!F)return;
  if(swaps==1){
    Profile a=prof[radius[0]][q],b=prof[radius[1]][r];
    if(!a.may||!b.may)return;
    p&=columns[2][a.may];p&=columns[3][b.may];
    labelsLeft|=(Mask(a.must)<<14)|(Mask(b.must)<<21);
  }
  if(k<=4)for(int i=0;i<4;i++){
    int s=tab[k][labelsLeft>>(7*i)&127][edgesLeft>>(7*i)&127];
    if(!s)return;
    if(s!=127)p&=columns[i][s];
  }
  Words domain=p;
  if(k>1&&(labelsLeft||edgesLeft)){
    int few=N+1;
    for(Mask t=labelsLeft?labelsLeft:edgesLeft;t;t&=t-1){
      int h=countr_zero(t);
      Words z=p&(labelsLeft?columns[h/7][1<<(h%7)]:adjacent[h]);
      int m=z.count();
      if(!m)return;
      if(m<few){few=m;domain=z;}
    }
  }
  for(size_t v=domain._Find_first();v<N;v=domain._Find_next(v)){
    p.reset(v);V[7-k]=v;
    Mask m=extendEdges(v,17-k,edgesLeft);
    uint64_t f=F&fixedCompatible[v];
    if(k==1){
      if(f&&!m&&!(labelsLeft&~labels[v]))lift(f);
    }else completeV(p&nbr[v],k-1,labelsLeft&~labels[v],m,f,
                        nxt[q][row[v][2]],nxt[r][row[v][3]]);
  }
}
void start(){
  starts++;if(starts%500000==0)cerr<<"U="<<starts<<" V="<<completed<<" attempts="<<attempts<<endl;
  if(swaps==1)for(int j=0;j<2;j++){
    int c=0;for(int i:U)c+=1<<(3*ab(row[rep[i]][2+j]));
    radius[j]=rad[c];if(!prof[radius[j]][0].may)return;
  }
  Words p;p.set();
  Mask l=FULL,m=FULL;
  uint64_t F=(1ull<<nf)-1;
  int len=0;
  for(int i:U){
    int v=rep[i];p&=paired[v];l&=~(labels[v]|labels[inv[v]]);
    m=extendEdges(v,len++,m);m=extendEdges(inv[v],len++,m);
  }
  completeV(p,7,l,m,F);
}

// Enumerate five pair-orbits up to isometries commuting with the involution.
// A nonminimal prefix cannot extend to a lexicographically minimal full set:
// a permutation that improves the prefix also improves every extension.
using Perm=array<int,P>;
vector<Perm> group;
vector<int> attaining[P];int least[P];
void symmetries(){
  for(int flips=0;flips<8;flips++)for(int signs=0;signs<(swaps==1?8:4);signs++)
  for(int a=0;a<7;a++)for(int b=0;b<(swaps==1?1:7);b++){
    if(swaps==1&&(flips&4))continue;
    Perm p{};
    for(int i=0;i<np;i++){
      Row y;
      for(int j=0;j<4;j++){
        int k=j^((flips>>(j/2))&1)^((flips>>2)*2);
        int e=swaps==1?max(0,j-1):j/2;
        int x=row[rep[i]][k];if(signs>>e&1)x=neg(x);
        y[j]=(x+(j<2?a:b))%7;
      }
      int v=pack(y);p[i]=ix[v];
      if(rep[p[i]]!=min(v,inv[v]))fail("orbit action");
    }
    group.push_back(p);
  }
  for(int i=0;i<np;i++){
    least[i]=i;
    for(auto&g:group)least[i]=min(least[i],g[i]);
    for(size_t j=0;j<group.size();j++)if(group[j][i]==least[i])attaining[i].push_back(int(j));
  }
}
bool canonical(int k){
  for(int j=0;j<k;j++){
    if(least[U[j]]<U[0])return false;
    if(least[U[j]]>U[0])continue;
    for(int h:attaining[U[j]]){
      int x[16];for(int i=0;i<k;i++)x[i]=group[h][U[i]];
      sort(x,x+k);
      if(lexicographical_compare(x,x+k,U,U+k))return false;
    }
  }
  return true;
}
void enumerate(Pairs p,int k){
  for(size_t i=p._Find_first();i<size_t(np);i=p._Find_next(i)){
    p.reset(i);U[k]=i;
    if(!k?least[i]!=int(i):!canonical(k+1))continue;
    if(k==4)start();else enumerate(p&compatible[i],k+1);
  }
}
int main(int argc,char**argv){
  if(argc!=2||((swaps=atoi(argv[1]))!=1&&swaps!=2))fail("supply number of swaps, 1 or 2");
  init();prepare();symmetries();if(swaps==1)matrices();
  cout<<"swaps="<<swaps<<" pairs="<<np<<" fixed="<<nf<<endl;
  enumerate(universe,0);
  cout<<"U starts "<<starts<<" completed V "<<completed<<" lift attempts "<<attempts<<endl;
  if(starts!=(swaps==1?35295159:527065))fail("anchor count mismatch");
  cout<<"No lifts."<<endl;
}
