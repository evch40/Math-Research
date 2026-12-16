// Primary origin-window size 17 for one swap and three negations.
// Standalone. GNU g++ -std=c++20 -O3 -march=native.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <ctime>
using namespace std;
constexpr int N=2401,P=763;
using Row=array<int,4>;using Root=array<int,8>;
using Words=bitset<N>;using Pairs=bitset<P>;
int pack(Row x){int z=0;for(int a:x)z=7*z+a;return z;}
int neg(int t){return (7-t)%7;}
[[noreturn]] void fail(const char *s){cerr<<"FAIL: "<<s<<endl;exit(1);}
Row row[N];int inv[N],rep[P],ix[N],np;
Words nbr[N],paired[N];
Pairs meet[N],both[N],compatible[P];
void init(){
  for(int x=0;x<N;x++){
    int q=x;
    for(int i=3;i>=0;i--){row[x][i]=q%7;q/=7;}
    inv[x]=pack({row[x][1],row[x][0],neg(row[x][2]),neg(row[x][3])});
  }
  for(int x=0;x<N;x++){
    for(int y=0;y<N;y++)for(int j=0;j<4;j++){
      int d=abs(row[x][j]-row[y][j]);
      if(d==1||d==6){nbr[x].set(y);break;}
    }
    if(x<inv[x]&&nbr[x][inv[x]]){
      if(np==P)fail("pair capacity");
      ix[x]=ix[inv[x]]=np;rep[np++]=x;
    }
  }
  if(np!=P)fail("pair count");
  for(int x=0;x<N;x++)for(int i=0;i<P;i++)if(nbr[x][rep[i]])meet[x].set(i);
  for(int x=0;x<N;x++){paired[x]=nbr[x]&nbr[inv[x]];both[x]=meet[x]&meet[inv[x]];}
  for(int i=0;i<P;i++)compatible[i]=both[rep[i]];
}

// Normalize by the fixed suffix 0000, then commute with the involution.
set<Root> roots;
Root chosen;
void findRoots(Pairs p,int h){
  if(h==8){
    Root best=chosen;
    for(int flip=0;flip<4;flip++)for(int s=0;s<8;s++){
      Root x;
      for(int i=0;i<8;i++){
        Row a=row[rep[chosen[i]]];
        if(flip&1)swap(a[0],a[1]);
        if(flip&2)swap(a[2],a[3]);
        for(int j=0;j<4;j++)if(s>>max(0,j-1)&1)a[j]=neg(a[j]);
        x[i]=ix[pack(a)];
      }
      sort(x.begin(),x.end());best=min(best,x);
    }
    roots.insert(best);return;
  }
  if(int(p.count())<8-h)return;
  for(size_t i=p._Find_first();i<P;i=p._Find_next(i)){
    p.reset(i);chosen[h]=i;findRoots(p&compatible[i],h+1);
  }
}

// A greedily colored part in at most k-1 colors cannot contain a k-clique.
// Every k-clique therefore needs one of the remaining vertices.
bool clique(Pairs p,int k){
  if(k==1)return p.any();
  if(int(p.count())<k)return false;
  Pairs tail=p;
  if(k>=3)for(int c=1;c<k;c++){
    Pairs block=tail;
    for(size_t i=block._Find_first();i<P;i=block._Find_next(i)){
      block.reset(i);tail.reset(i);block&=~compatible[i];
    }
    if(tail.none())return false;
  }
  for(size_t i=tail._Find_first();i<P;i=tail._Find_next(i)){
    p.reset(i);
    if(clique(p&compatible[i],k-1))return true;
  }
  return false;
}
uint64_t nodes[7],checks[7],arms;
int b,B[6];
Pairs weak;
bool enough(Pairs y,int k){
  Pairs z=y&weak;
  for(size_t i=z._Find_first();i<P;i=z._Find_next(i)){
    y.reset(i);if(clique(y&compatible[i],k-1))return true;
  }
  return false;
}
template<int M> struct Engine{
  using Cand=bitset<M>;
  int val[M],sel[6];unsigned hits[M];
  Cand edge[M],oppo[M],cover[6];
  void search(Cand p,Pairs y,int h,unsigned uncovered,unsigned isolated){
    nodes[h]++;
    if(h>=5&&!uncovered&&!isolated){
      checks[h]++;
      if(enough(y,11-h))fail("extension from a central window");
    }
    if(h==b)return;
    Cand domain=p;int few=p.count();
    if(few<max(1,5-h))return;
    for(unsigned u=uncovered;u;u&=u-1){
      Cand q=p&cover[countr_zero(u)];int n=q.count();
      if(!n)return;
      if(n<few){few=n;domain=q;}
    }
    for(unsigned u=isolated;u;u&=u-1){
      Cand q=p&oppo[sel[countr_zero(u)]];int n=q.count();
      if(!n)return;
      if(n<few){few=n;domain=q;}
    }
    for(size_t i=domain._Find_first();i<M;i=domain._Find_next(i)){
      p.reset(i);sel[h]=i;
      unsigned miss=uncovered&~hits[i];
      // Exchange the first h+1 selected words for the elements of inv(B)
      // conflicting with them. The central window cannot be enlarged.
      if(popcount(miss)>b-h-1)continue;
      Cand next=p&edge[i];
      if(h<4&&int(next.count())<4-h)continue;
      auto r=y&both[val[i]];
      if(int(r.count())<11-b||(r&weak).none())continue;
      unsigned hit=0;
      for(int j=0;j<=h;j++)if(oppo[i][sel[j]])hit|=1u<<j;
      unsigned req=hit?(isolated&~hit):(isolated|(1u<<h));
      search(next,r,h+1,miss,req);
    }
  }
  void run(Words pool,Pairs y){
    int n=0;Cand z;
    for(int j=0;j<b;j++)cover[j].reset();
    for(size_t i=pool._Find_first();i<N;i=pool._Find_next(i)){
      if(n>=M)fail("candidate capacity");
      val[n]=i;hits[n]=0;
      for(int j=0;j<b;j++)if(!nbr[inv[B[j]]][i]){cover[j].set(n);hits[n]|=1u<<j;}
      z.set(n++);
    }
    for(int j=0;j<b;j++)if(cover[j].none())return;
    for(int i=0;i<n;i++){
      edge[i].reset();oppo[i].reset();
      for(int j=0;j<n;j++){
        if(nbr[val[i]][val[j]])edge[i].set(j);
        if(!nbr[inv[val[i]]][val[j]])oppo[i].set(j);
      }
    }
    search(z,y,0,(1u<<b)-1,0);
  }
};
void test(Words p,Pairs y){
  int n=p.count();if(n<5||(y&weak).none())return;
  if(n<=64){static Engine<64> r;r.run(p,y);}
  else if(n<=128){static Engine<128> r;r.run(p,y);}
  else{static Engine<N> r;r.run(p,y);}
}
void process(const Root& x){
  for(unsigned mask=0;mask<256;mask++){
    b=popcount(mask);
    if(b!=5&&b!=6)continue;
    Words p=nbr[0];
    for(int i=0;i<8;i++)if(!(mask>>i&1))p&=paired[rep[x[i]]];
    for(int v=0;v<(1<<(b-1));v++){
      // Reversing the primary coordinate interchanges every choice of signs.
      int j=0;Words vpool=p;Pairs y0,y1;y0.set();y1.set();
      for(int i=0;i<8;i++)if(mask>>i&1){
        int w=rep[x[i]];if(v>>j&1)w=inv[w];B[j]=w;
        j++;
        vpool&=nbr[w];y0&=meet[w];y1&=meet[inv[w]];
      }
      arms++;
      test(vpool,y0|y1);
    }
  }
}
int main(){
  init();weak=~meet[0];findRoots(meet[0],0);
  if(roots.size()!=1597)fail("central count");
  int done=0;
  for(auto&x:roots){
    process(x);
    if((++done)%25==0)cerr<<"verified "<<done<<" CPU "<<clock()/double(CLOCKS_PER_SEC)<<endl;
  }
  cout<<"roots "<<done<<" assignments "<<arms<<endl;
  for(int j=0;j<=6;j++)cout<<"depth "<<j<<" nodes "<<nodes[j]<<" tests "<<checks[j]<<endl;
  cout<<"No central lifts."<<endl;
}
