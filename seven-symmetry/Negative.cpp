// A zero-error word pair is admissible if its entries differ by +1 or -1
// mod 7 somewhere. Exclude 39 words of length five invariant under negation.
// W15: the central independent-triple projection W has size 15.
// W17: it has size 17. Both cases require a pivot score of at least 8.
// Uses the GNU libstdc++ bitset scans.  No external data required.
// Compile: g++ -O3 -std=c++20 -march=native Negative.cpp -o Negative
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <bit>
#include <set>
#include <numeric>
#include <vector>
using namespace std;
using Row=array<int,4>;
using Hist=array<int,7>;
using Count=uint64_t;
constexpr int N=2401, P=888;
using Words=bitset<N>;
using Pairs=bitset<P>;
Row letters[N]; int neg[N], absDigit[7]={0,1,2,3,3,2,1};
Words sep[N], both[N], plusRoot;
int id[N], rep[P], nPairs=0, ones[P];
Pairs links[P], low, high;
int rank2[P][P];
int pack(const Row &x){
 int w=0;for(int v:x)w=7*w+v;return w;
}
int mate(int t){return (7-t)%7;}
void init(){
 for(int w=0;w<N;++w){
  int z=w;Row b;
  for(int i=3;i>=0;--i){letters[w][i]=z%7;b[i]=mate(z%7);z/=7;}
  neg[w]=pack(b);
 }
 for(int v=0;v<N;++v)for(int w=0;w<N;++w){
  for(int i=0;i<4;++i)if(absDigit[(7+letters[v][i]-letters[w][i])%7]==1){
   sep[v].set(w);break;
  }
 }
 plusRoot=sep[0];
 for(int w=0;w<N;++w){
  both[w]=sep[w]&sep[neg[w]];
  if(w<neg[w]&&sep[w][neg[w]]){
   assert(nPairs<P);rep[nPairs]=w;id[w]=id[neg[w]]=nPairs;
   for(int v:letters[w])ones[nPairs]+=(absDigit[v]==1);
   (ones[nPairs]?high:low).set(nPairs);++nPairs;
  }
 }
 assert(nPairs==P);
 for(int i=0;i<P;++i)for(int j=0;j<P;++j)
  links[i][j]=both[rep[i]][rep[j]];
 // rank2(i,j): least ordered index pair in its signed-permutation orbit,
 // considering both orders. Only no-ones ("low") pairs are needed.
 for(auto &r:rank2)fill_n(r,P,P*P);
 Row perm={0,1,2,3};
 do{
  for(int s=0;s<16;++s){
   int t[P];
   for(int i=0;i<P;++i){
    Row a;for(int d=0;d<4;++d){
     int v=letters[rep[i]][perm[d]];
     a[d]=(s>>d&1)?mate(v):v;
    }
    t[i]=id[pack(a)];
   }
   for(int i=0;i<P;++i)if(low[i])for(int j=i+1;j<P;++j)if(low[j]){
    int k=min(t[i],t[j])*P+max(t[i],t[j]);
    rank2[j][i]=rank2[i][j]=min(k,rank2[i][j]);
   }
  }
 }while(next_permutation(perm.begin(),perm.end()));
}

namespace W15 {
bool allowed(const Hist &h,int bound){
 for(int i=0;i<7;++i)if(h[i]+h[(i+2)%7]+h[(i+4)%7]>bound)return false;
 return true;
}
Hist reflect(const Row &x){
 Hist h{};for(int i=0;i<7;++i)h[i]=x[absDigit[i]];
 h[0]++;h[0]+=x[0];return h;
}
int index4(const Row &x){return x[0]+8*x[1]+64*x[2]+512*x[3];}
constexpr int ySize=5,zSize=7;
int excessLimit;
int Y[6],Z[7],W[8],weight[P][4],extraY[P],extraZ[N];
Count yanchors,yvalid,zsearch[9],zcomplete,extensions;
auto t0=chrono::steady_clock::now();
double now(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
struct State{int go[7]{};};
using Four=array<int,4>;
int initial[4096];
vector<State> nexts;
const Row full[]={{2,5,5,7},{2,5,6,6},{2,6,6,5},{3,6,5,5}};
bool valid(const Row &y,const Hist &z){
 // +/-Y together with Z gives a four-letter code.
 Hist g=reflect(y);--g[0];
 for(int j=0;j<7;++j)g[j]+=z[j];
 if(!allowed(g,8))return false;
 // On this axis the unused pairs, plus the origin, form W.
 for(auto p:full){
  for(int j=0;j<4;++j)p[j]-=y[j];
  for(int j=0;j<7;++j)p[absDigit[j]]-=z[j];
  if(*min_element(p.begin(),p.end())>=0&&allowed(reflect(p),8))return true;
 }
 return false;
}
// Build a directed acyclic graph of extendible histograms of Z for
// each given absolute-value histogram of Y pairs on a suffix coordinate.
void tabulate(){
 fill_n(initial,4096,0);
 nexts.clear();nexts.push_back({});
 for(int a=0;a<=ySize;++a)for(int b=0;a+b<=ySize;++b)
  for(int c=0;a+b+c<=ySize;++c){
   Row y{a,b,c,ySize-a-b-c};
   map<Hist,int> seen;
   auto extend=[&](auto&& self,Hist z,int k)->int{
    if(auto it=seen.find(z);it!=seen.end())return it->second;
    State s;bool ok=(k==zSize&&valid(y,z));
    if(k<zSize)for(int j=0;j<7;++j){
      ++z[j]; s.go[j]=self(self,z,k+1); --z[j];
      if(s.go[j])ok=true;
    }
    int t=ok?int(nexts.size()):0;
    if(ok)nexts.push_back(s);
    return seen[z]=t;
   };
   initial[index4(y)]=extend(extend,Hist{},0);
  }
 for(int i=0;i<P;++i){
  for(int d=0;d<4;++d)weight[i][d]=1<<(3*absDigit[letters[rep[i]][d]]);
  extraY[i]=max(0,ones[i]-1);
 }
 for(int v=0;v<N;++v){
  int n=0;for(int x:letters[v])n+=absDigit[x]==1;
  extraZ[v]=max(0,n-2);
 }
}
// At a W clique, choose one orientation of each Y pair. Each W pair
// may be of type A (both signs meet Z), B (a sign meets Z and Y), or
// both. The two cardinality lower bounds then suffice.
bool exactOrientation(int n){
 for(int mask=0;mask<(1<<ySize);++mask){
  int ableA=0,ableB=0;bool bad=false;
  for(int i=0;i<n;++i){
   int w=rep[W[i]],v=neg[w];
   bool plus=true,minus=true;
   for(int j=0;j<zSize;++j){plus&=sep[Z[j]][w];minus&=sep[Z[j]][v];}
   bool a=plus&&minus;
   for(int j=0;j<ySize;++j){
    int y=rep[Y[j]];if(mask>>j&1)y=neg[y];
    plus&=sep[y][w];minus&=sep[y][v];
   }
   if(!a&&!plus&&!minus){bad=true;break;}
   ableA+=a;ableB+=plus||minus;
  }
  if(bad)continue;
  for(auto p:full)if(p[1]==ySize&&p[3]==zSize&&ableA>=p[0]&&ableB>=p[2])return true;
 }
 return false;
}
bool clique(Pairs candidates,const Pairs &canA,int depth,int need,int a){
 if(!need)return exactOrientation(depth);
 if(int(candidates.count())<need||int((candidates&canA).count())<a)return false;
 Pairs left=candidates;
 // Delete need-1 independent sets of vertices. Every desired clique
 // meets the vertices left over, so only branch on those.
 for(int color=1;color<need;++color){
  if(left.none())return false;
  Pairs layer=left;
  for(size_t i=layer._Find_first();i<P;i=layer._Find_next(i)){
    left.reset(i);layer&=~links[i];
  }
 }
 for(size_t i=left._Find_first();i<P;i=left._Find_next(i)){
  candidates.reset(i);W[depth]=int(i);
  if(clique(candidates&links[i],canA,depth+1,need-1,a-int(canA[i])))return true;
 }
 return false;
}
bool finish(){
 ++zcomplete;
 Words C=plusRoot;
 for(int i=0;i<zSize;++i) C&=sep[Z[i]];
 int need=19-ySize-zSize;
 int a=2;
 if(int(C.count())<need+a)return false;
 Pairs canA,cand;
 for(size_t v=C._Find_first();v<N;v=C._Find_next(v))if(sep[v][neg[v]]){
  int i=id[v];
  if(C[neg[v]]){canA.set(i);cand.set(i);continue;}
  bool ok=true;
  for(int j=0;j<ySize;++j){
   int r=rep[Y[j]];
   if(!sep[v][r]&&!sep[v][neg[r]]){ok=false;break;}
  }
  if(ok)cand.set(i);
 }
 if(int(canA.count())<a||int(cand.count())<need)return false;
 ++extensions;
 return clique(cand,canA,0,need,a);
}

struct Info { short must,can,maxOne; };
vector<array<Info,128>> feasible;
Words cut[4][128];
// In a coordinate, among histogram completions with remaining support
// contained in mask m, compute necessary and possible digits, and
// the maximum remaining count of digits +1 and -1 combined.
void setupMasks(){
 feasible.clear();feasible.resize(nexts.size());
 for(int s=1;s<(int)nexts.size();++s){
  bool done=true;
  for(int x:nexts[s].go)if(x)done=false;
  for(int m=0;m<128;++m){
   Info z{127,0,-1};
   if(done)z={0,0,0};
   for(int j=0;j<7;++j)if((m>>j&1)&&nexts[s].go[j]){
    int t=nexts[s].go[j];assert(t<s);
    auto a=feasible[t][m];
    if(a.maxOne<0)continue;
    z.must&=a.must|(1<<j);z.can|=a.can|(1<<j);
    z.maxOne=max<int>(z.maxOne,a.maxOne+(j==1||j==6));
   }
   feasible[s][m]=z;
  }
 }
 for(int d=0;d<4;++d){
   for(int i=0;i<N;++i)cut[d][1<<letters[i][d]].set(i);
   for(int mask=1;mask<128;++mask)
    cut[d][mask]=cut[d][mask&(mask-1)]|cut[d][mask&-mask];
 }
}
bool extendZ(Words pool,Four states,int k,int excess){
 zsearch[k]++;
 if(k==zSize)return finish();
 int n=pool.count();
 int needed=zSize-k;
 if(n<needed)return false;
 int len[4][7]={},present[4]={};
 if(n<45){
  for(size_t x=pool._Find_first();x<N;x=pool._Find_next(x))
   for(int d=0;d<4;++d){int c=letters[x][d];++len[d][c];present[d]|=1<<c;}
 }else{
  for(int d=0;d<4;++d)for(int c=0;c<7;++c){
   len[d][c]=(pool&cut[d][1<<c]).count();if(len[d][c])present[d]|=1<<c;
  }
 }
 int dBest=-1,cBest=0,best=n,cap=0;
 for(int d=0;d<4;++d){
  auto r=feasible[states[d]][present[d]];
  if(r.maxOne<0)return false;
  cap+=r.maxOne;
  if(r.can!=present[d])pool&=cut[d][r.can];
  for(int j=0;j<7;++j)if((r.must>>j&1)&&len[d][j]<best){
   best=len[d][j];dBest=d;cBest=j;
  }
 }
 if(cap<needed||int(pool.count())<needed)return false;
 Words branch=dBest==-1?pool:pool&cut[dBest][1<<cBest];
 for(size_t x=branch._Find_first();x<N;x=branch._Find_next(x)){
  pool.reset(x);
  if(excess+extraZ[x]>excessLimit)continue;
  Four s;
  int j=0;
  while(j<4){
   s[j]=nexts[states[j]].go[letters[x][j]];
   if(!s[j])break;
   ++j;
  }
  if(j<4)continue;
  assert(k>=0&&k<7);Z[k]=int(x);
  if(extendZ(pool&sep[x],s,k+1,excess+extraZ[x]))return true;
 }
 return false;
}
int weak;
bool extendY(Pairs lo,Pairs hi,Words pool,int k,int excess){
 if(k==ySize){
  ++yanchors;
  Four states;
  for(int j=0;j<4;++j){
    int h=0;for(int i=0;i<k;++i)h+=weight[Y[i]][j];
    states[j]=initial[h];
    if(!states[j])return false;
  }
  ++yvalid;
  return extendZ(pool,states,0,excess);
 }
 bool moreLow=k<weak;
 Pairs &avail=moreLow?lo:hi;
 int n=avail.count();
 for(size_t i=avail._Find_first();i<P;i=avail._Find_next(i)){
  if(n--<(moreLow?weak:ySize)-k)break;
  avail.reset(i);
  if(excess+extraY[i]>excessLimit)continue;
  assert(k>=0&&k<6);Y[k]=i;
  if(extendY(lo&links[i],hi&links[i],pool&both[rep[i]],k+1,excess+extraY[i]))return true;
 }
 return false;
}
bool run(){
 yvalid=yanchors=zcomplete=extensions=0;
 fill_n(zsearch,9,0);
 int h=ySize+weak;
 excessLimit=5*h-38;
 for(int i=0;i<P;++i)if(low[i])for(int j=i+1;j<P;++j){
  if(!low[j]||!links[i][j]||rank2[i][j]!=i*P+j)continue;
  Y[0]=i;Y[1]=j;
  Pairs lo=low&links[i]&links[j];
  for(int t=0;t<P;++t)if(t<=j||rank2[i][t]<i*P+j||rank2[j][t]<i*P+j)lo.reset(t);
  Words z=plusRoot&both[rep[i]]&both[rep[j]];
  if(extendY(lo,high&links[i]&links[j],z,2,0))return true;
 }
 cout<<"y="<<ySize<<" z="<<zSize<<" single="<<weak
     <<" anchors="<<yanchors<<" eligible="<<yvalid
     <<" Z prefixes=";
 for(int i=0;i<zSize;++i)cout<<zsearch[i]<<",";
 cout<<" Z leaves="<<zcomplete<<" W tests="<<extensions<<" time="<<now()<<endl;
 return false;
}
bool check(){
 tabulate();setupMasks();
 for(weak=5;weak>=3;--weak)if(run())return true;
 return false;
}
} // namespace W15

namespace W17 {
using Anchor=array<int,8>;
vector<array<int,P>> sym;
set<Anchor> atlas;
Anchor active;
int minType[P];
uint64_t raw=0;
void emit(){
 ++raw;
 Anchor least;least.fill(P);
 for(auto &s:sym){
  Anchor a;
  for(int k=0;k<8;k++)a[k]=s[active[k]];
  sort(a.begin(),a.end());least=min(least,a);
 }
 atlas.insert(least);
}
void generate(Pairs remain,int d){
 if(d==8){emit();return;}
 int n=remain.count();
 for(size_t v=remain._Find_first();v<P;v=remain._Find_next(v)){
  if(n--<8-d)break;
  active[d]=v;remain.reset(v);
  generate(remain&links[v],d+1);
 }
}
// Pairs in W must separate the origin, each other and their own negatives.
// Take one pair of least signed-permutation type in canonical orientation,
// extend by a clique of seven other pairs, canonicalize and deduplicate.
void makeAtlas(){
 Row p={0,1,2,3};
 fill_n(minType,P,P);
 do{
  // Simultaneously changing all signs does not change the pairs.
  for(int mask=0;mask<8;mask++){
   array<int,P> s;
   for(int i=0;i<P;i++){
    Row r{};
    for(int k=0;k<4;k++){
     int v=letters[rep[i]][p[k]];
     r[k]=(mask>>k&1)?mate(v):v;
    }
    s[i]=id[pack(r)];minType[i]=min(minType[i],s[i]);
   }
   sym.push_back(s);
  }
 }while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<P;i++)if(high[i]&&minType[i]==i){
  active[0]=i;
  Pairs pool=high&links[i];
  for(int j=0;j<P;j++)if(minType[j]<i)pool.reset(j);
  generate(pool,1);
 }
}
auto t0=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
Pairs linkY[N];
int X[6];
Count roots=0,orbit=0,zcount[8],ycalls[8];
// Each pool pair admits an orientation meeting all X. Both signs
// meet all Z. Choose at least weak low pairs, then finish the clique.
bool possibleY(Pairs pool,int k,int weak){
 if(!k)return weak<=0;
 if(int(pool.count())<k)return false;
 if(weak>0){
  Pairs lowOnly=pool&low;
  int left=lowOnly.count();
  for(size_t i=lowOnly._Find_first();i<P;i=lowOnly._Find_next(i)){
   if(left--<weak)break;
   pool.reset(i);
   if(possibleY(pool&links[i],k-1,weak-1))return true;
  }
  return false;
 }
 if(k==1)return true;
 Pairs left=pool;
 for(int color=1;color<k;color++){
  if(left.none())return false;
  Pairs layer=left;
  for(size_t i=layer._Find_first();i<P;i=layer._Find_next(i)){
   left.reset(i);layer&=~links[i];
  }
 }
 for(size_t i=left._Find_first();i<P;i=left._Find_next(i)){
  pool.reset(i);
  if(possibleY(pool&links[i],k-1,0))return true;
 }
 return false;
}
template<size_t L> struct Search{
 using S=bitset<L>;
 int b,n,z[L],sel[6],hits[L];
 S adj[L],oppo[L],cover[6];
 // owed: rows in -X with no conflict in Z yet.
 // absent: selected Z rows with no conflict with the negatives of Z yet.
 // Branch on a smallest nonempty set which has to be hit.
 bool go(S pool,Pairs ys,int k,unsigned owed,unsigned absent){
  zcount[k]++;
  if(k>=5&&!owed&&!absent){
    ycalls[k]++;
    if(possibleY(ys,11-k,k-3))return true;
  }
  if(k==b)return false;
  int left=pool.count();
  if(left<max(1,5-k))return false;
  S branch=pool;
  for(unsigned u=owed;u;u&=u-1){
    S tmp=pool&cover[countr_zero(u)];
    int l=tmp.count();if(!l)return false;
    if(l<left){left=l;branch=tmp;}
  }
  for(unsigned u=absent;u;u&=u-1){
    S tmp=pool&oppo[sel[countr_zero(u)]];
    int l=tmp.count();if(!l)return false;
    if(l<left){left=l;branch=tmp;}
  }
  for(size_t i=branch._Find_first();i<L;i=branch._Find_next(i)){
   pool.reset(i);
   auto next=pool&adj[i];
   if(k<4&&int(next.count())<4-k)continue;
   auto y=ys&linkY[z[i]];
   if(int(y.count())<11-b||int((y&low).count())<(k<5?2:3))continue;
   sel[k]=i;
   unsigned hitsOld=0;
   for(int t=0;t<=k;t++)if(oppo[i][sel[t]])hitsOld|=1u<<t;
   if(go(next,y,k+1,owed&~hits[i],hitsOld?absent&~hitsOld:absent|(1u<<k)))return true;
  }
  return false;
 }
 bool solve(int size,Words pool,Pairs ys){
  b=size;n=0;
  assert(pool.count()<=L);
  for(int i=0;i<b;i++)cover[i].reset();
  S start;
  for(size_t v=pool._Find_first();v<N;v=pool._Find_next(v)){
   z[n]=v;hits[n]=0;
   for(int i=0;i<b;i++)if(!sep[v][neg[X[i]]]){
    cover[i].set(n);hits[n]|=1u<<i;
   }
   assert(hits[n]);
   start.set(n++);
  }
  for(int i=0;i<b;i++)if(cover[i].none())return false;
  for(int i=0;i<n;i++){
   adj[i].reset();oppo[i].reset();
   for(int j=0;j<n;j++){
    if(sep[z[i]][z[j]])adj[i].set(j);
    if(!sep[z[i]][neg[z[j]]])oppo[i].set(j);
   }
  }
  return go(start,ys,0,(1u<<b)-1,0);
 }
};
bool solve(int b,Words pool,Words signedY){
 int n=pool.count();if(n<5)return false;
 Pairs ys;
 for(size_t y=signedY._Find_first();y<N;y=signedY._Find_next(y))
  if(sep[y][neg[y]])ys.set(id[y]);
 if((ys&low).count()<2)return false;
 if(n<=64){static Search<64> s;return s.solve(b,pool,ys);}
 if(n<=128){static Search<128> s;return s.solve(b,pool,ys);}
 static Search<N> s;return s.solve(b,pool,ys);
}
bool inspect(Anchor a){
 for(int mask=0;mask<256;mask++){
  int b=8-popcount(unsigned(mask));
  if(b<5||b>6)continue;
  Words common=plusRoot;
  for(int j=0;j<8;j++)if(mask>>j&1)common&=both[rep[a[j]]];
  for(int orientation=0;orientation<(1<<(b-1));orientation++){
   roots++;
   int n=0;
   Words ys;ys.set();
   for(int j=0;j<8;j++)if(!(mask>>j&1)){
    int x=rep[a[j]];if(orientation>>n&1)x=neg[x];
    X[n++]=x;ys&=sep[x];
   }
   if(solve(b,common&ys,ys))return true;
  }
 }
 return false;
}
bool check(){
 t0=chrono::steady_clock::now();
 makeAtlas();
 cout<<"raw "<<raw<<" orbits "<<atlas.size()<<" seconds "<<elapsed()<<endl;
 for(int v=0;v<N;v++)for(int i=0;i<P;i++)if(both[v][rep[i]])linkY[v].set(i);
 for(auto a:atlas){
  if(inspect(a))return true;
  ++orbit;
  if(orbit%100==0)cerr<<orbit<<" at "<<elapsed()<<endl;
 }
 cout<<"processed "<<orbit<<" roots "<<roots<<" seconds "<<elapsed()<<endl;
 for(int i=0;i<=6;i++)cout<<i<<" searches "<<zcount[i]<<" ycalls "<<ycalls[i]<<endl;
 return false;
}
} // namespace W17

int main(){
 init();
 if(W15::check()||W17::check()){
  cerr<<"An admissible branch survived.\n";return 1;
 }
 cout<<"No all-negation invariant 39-word code.\n";
}

