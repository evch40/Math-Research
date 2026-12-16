// Complete rotated 5-orbits in length-five codes for the seven-antihole.
// GNU g++ -std=c++20 -O3 -march=native. No external inputs.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <string>
using namespace std;
using Word=array<int,5>;
constexpr int N=16807,M=3360;
using Words=bitset<N>;using Orbits=bitset<M>;
using Block=array<int,7>;
[[noreturn]] void fail(const char *s){cerr<<"FAIL: "<<s<<endl;exit(1);}
Word decode(int x){
  Word w;
  for(int i=4;i>=0;i--){w[i]=x%7;x/=7;}
  return w;
}
int pack(Word w){
  int z=0;for(int x:w)z=7*z+x;return z;
}
Word shift(Word w,int d){
  rotate(w.begin(),w.begin()+d,w.end());return w;
}
int first(Word w){
  int v=pack(w);for(int j=1;j<5;j++)v=min(v,pack(shift(w,j)));return v;
}
bool sep(Word x,Word y){
  for(int j=0;j<5;j++){int d=abs(x[j]-y[j]);if(d==1||d==6)return true;}
  return false;
}
int countOrbits,rep[M],orbit[N],images[56][M],least[M];
Orbits graph[M],all;
Words words[N],allowed[M],constants;
void init(){
  Words bins[5][7];
  for(int z=0;z<N;z++){
    auto w=decode(z);
    for(int j=0;j<5;j++)bins[j][w[j]].set(z);
    if(w==shift(w,1))constants.set(z);
    if(first(w)!=z||!sep(w,shift(w,1))||!sep(w,shift(w,2)))continue;
    int i=countOrbits++;
    rep[i]=z;orbit[z]=i;all.set(i);
  }
  for(int z=0;z<N;z++){
    auto w=decode(z);
    for(int j=0;j<5;j++)words[z]|=bins[j][(w[j]+1)%7]|bins[j][(w[j]+6)%7];
  }
  for(int i=0;i<countOrbits;i++){
    allowed[i].set();auto w=decode(rep[i]);
    for(int j=0;j<5;j++)allowed[i]&=words[pack(shift(w,j))];
    for(int k=0;k<countOrbits;k++)if(allowed[i][rep[k]])graph[i].set(k);
    int q=0;least[i]=i;
    for(int m=1;m<=4;m++)for(int t=0;t<7;t++)for(int s:{1,6}){
      Word v;
      for(int j=0;j<5;j++)v[j]=(s*w[(m*j)%5]+t)%7;
      int r=first(v),k=orbit[r];if(rep[k]!=r)fail("normalizer image");
      least[i]=min(least[i],k);images[q++][i]=k;
    }
  }
}
Block selected;

uint64_t full=0;
map<int,int> histogram;
set<Block> codes;

bool canonical(int k){
  for(auto &g:images){
    int z[7];
    for(int j=0;j<k;j++){
      int x=g[selected[j]],t=j;
      while(t&&z[t-1]>x){z[t]=z[t-1];--t;}
      z[t]=x;
    }
    if(lexicographical_compare(z,z+k,selected.begin(),selected.begin()+k))return false;
  }
  return true;
}
void check(){
  if(!canonical(7))return;
  full++;
  Words p;p.set();
  for(int z:selected)p&=allowed[z];
  histogram[int(p.count())]++;
  // Would ANY two additional words work?
  for(size_t z=p._Find_first();z<N;z=p._Find_next(z)){
    if((p&words[z]).any())fail("two-word extension");
  }
  p&=constants;
  if(p.none())fail("no constant extension");
  for(size_t z=p._Find_first();z<N;z=p._Find_next(z)){
    const int c=decode(z)[0];
    Block best;best.fill(N);
    for(int m=1;m<=4;m++)for(int s:{1,6}){
      Block q;
      for(int i=0;i<7;i++){
        Word x=decode(rep[selected[i]]),v;
        for(int j=0;j<5;j++)v[j]=(s*(x[(m*j)%5]+7-c))%7;
        q[i]=first(v);
      }
      sort(q.begin(),q.end());best=min(best,q);
    }
    codes.insert(best);
  }
}
void enumerate(Orbits p,int k){
  if(k==7){check();return;}
  int n=p.count();
  for(size_t z=p._Find_first();z<M&&n>=7-k;z=p._Find_next(z)){
    p.reset(z);--n;
    if(!k&&least[z]!=int(z))continue;
    if(k&&least[z]<selected[0])continue;
    selected[k]=z;
    enumerate(p&graph[z],k+1);
  }
}

// Inclusion of the whole orbit code in its image suffices for equality.
// Every column has the same marginal by rotation invariance. The same
// single-letter maps therefore suffice at each position.
void checkStabilizer(const Block& b){
  vector<Word> w(1,Word{});
  for(int x:b)for(int j=0;j<5;j++)w.push_back(shift(decode(x),j));
  Words used;
  array<int,7> freq{};
  for(auto x:w){
    int a=pack(x);
    if((used&~words[a]).any())fail("pair not separated");
    used.set(a);freq[x[0]]++;
  }
  vector<array<int,7>> maps;
  for(int s:{1,6})for(int t=0;t<7;t++){
    bool ok=true;array<int,7> q;
    for(int j=0;j<7;j++){
      q[j]=(s*j+t)%7;
      if(freq[q[j]]!=freq[j])ok=false;
    }
    if(ok)maps.push_back(q);
  }
  if(maps.empty()||maps.size()>2)fail("frequency group");
  int count=0;
  Word order={0,1,2,3,4};
  do{
    int top=maps.size()==1?1:32;
    for(int mask=0;mask<top;mask++){
      bool ok=true;
      for(auto x:w){
        int v=0;
        for(int i=0;i<5;i++)v=7*v+maps[(mask>>i)&1][x[order[i]]];
        if(!used[v]){ok=false;break;}
      }
      if(ok)count++;
    }
  }while(next_permutation(order.begin(),order.end()));
  if(count!=5)fail("unexpected stabilizer");
}
int main(int argc,char**argv){
  init();
  if(countOrbits!=2394)fail("orbit count");
  cout<<"rotation orbits "<<countOrbits<<endl;
  enumerate(all,0);
  cout<<"seven-orbit cores "<<full<<", residual histogram";
  for(auto [k,n]:histogram)cout<<" "<<k<<":"<<n;
  cout<<endl;
  for(auto b:codes){
    checkStabilizer(b);
    if(argc>1&&string(argv[1])=="--seeds"){
      cout<<"00000";
      for(int z:b){cout<<' ';for(int x:decode(z))cout<<x;}
      cout<<'\n';
    }
  }
  if(full!=175||codes.size()!=297)fail("classification count");
  cout<<"36-word code classes "<<codes.size()<<", each stabilizer order 5."<<endl;
}

