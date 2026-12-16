// Excluding 39-word Y7^5 codes with a coordinate fixed pointwise by a nonidentity involution.
// Compile with GNU g++ -std=c++20 -O3. Does not use prior output files.
#include <array>
#include <bitset>
#include <algorithm>
#include <iostream>
#include <cstdlib>
#include <vector>

using namespace std;
using Word = array<int,4>;
constexpr int L=2401, M=800;
using Set = bitset<M>;

[[noreturn]] void fail(const char* why) { cerr<<"CHECK FAILED: "<<why<<'\n'; exit(1); }
int id(Word w) {int z=0;for(int x:w)z=7*z+x;return z;}
bool adjacent(int x,int y) {return abs(x-y)==1||abs(x-y)==6;}
bool sep(Word x,Word y){
  for(int j=0;j<4;j++) if(adjacent(x[j],y[j]))return true;
  return false;
}

// Vertices in the following graph are internally separated two-element orbits;
// the graph represents complete cross separation.
struct Graph {
  Word word[L];
  int rev[L], rep[M], m=0;
  Set nb[M],at[L],all;
  Graph(int swaps,int reflections){
    for(int z=0;z<L;z++){
      int q=z;
      for(int j=3;j>=0;j--){word[z][j]=q%7;q/=7;}
      Word y=word[z];
      for(int j=0;j<2*swaps;j+=2)swap(y[j],y[j+1]);
      for(int j=2*swaps;j<2*swaps+reflections;j++)y[j]=(7-y[j])%7;
      rev[z]=id(y);
      if(z<rev[z]&&sep(word[z],y)){
        if(m==M) fail("orbit bound");
        rep[m]=z;all.set(m++);
      }
    }
    for(int z=0;z<L;z++)for(int i=0;i<m;i++){
      if(sep(word[z],word[rep[i]])&&sep(word[z],word[rev[rep[i]]]))at[z].set(i);
    }
    for(int i=0;i<m;i++)nb[i]=at[rep[i]];
  }
  // Visit cliques in strictly increasing order.
  template<class F>
  void visit(Set p,int k,F &fn,array<int,8> &chosen,int t=0) const{
    if(t==k){fn(chosen);return;}
    if(int(p.count())<k-t)return;
    for(size_t i=p._Find_first();i<M;i=p._Find_next(i)){
      p.reset(i);chosen[t]=i;
      visit(p&nb[i],k,fn,chosen,t+1);
    }
  }
  bool clique(Set p,int k) const{
    if(k==1)return p.any();
    if(int(p.count())<k)return false;
    for(size_t i=p._Find_first();i<M;i=p._Find_next(i)){
      p.reset(i);if(clique(p&nb[i],k-1))return true;
    }
    return false;
  }
  void exclude17(int fixed) const{
    if(fixed==1){
      if(clique(at[0],8))fail("17 with one fixed suffix");
    }else{
      for(int i=1;i<L;i++)if(rev[i]==i&&sep(word[i],word[0]))
        for(int j=i+1;j<L;j++)if(rev[j]==j&&sep(word[j],word[0])&&sep(word[i],word[j]))
          if(clique(at[0]&at[i]&at[j],7))fail("17 with three fixed suffixes");
    }
  }
};

// The external labels 1,3,5,6 have orbit block sizes 2,3,3,3.
// All cross blocks must separate, except {5,6}.
bool solve(const Graph &g,array<Set,4> p,array<int,4> k,int total) {
  if(!total)return true;
  if(!k[0]&&!k[1])return (!k[2]||g.clique(p[2],k[2]))&&(!k[3]||g.clique(p[3],k[3]));
  int best=9999,r=-1;
  for(int i=0;i<4;i++)if(k[i]){
    int m=p[i].count();
    if(m<k[i])return false;
    if(m<best){best=m;r=i;}
  }
  --k[r];
  for(size_t u=p[r]._Find_first();u<M;u=p[r]._Find_next(u)){
    p[r].reset(u);
    auto q=p;
    for(int t=0;t<4;t++)if(t==r||r<2||t<2)q[t]&=g.nb[u];
    if(solve(g,q,k,total-1))return true;
  }
  return false;
}
bool finish(const Graph &g,Set p1,Set p3,Set p5,Set p6) {
  return solve(g,{p1,p3,p5,p6},{2,3,3,3},11);
}

bool triple(int x,int y){
  if(!x||!y||x==y)return false;
  // Dihedral images of {0,1,2} or {0,1,4}.
  for(int t:{2,4}) for(int a=0;a<7;a++) for(int s:{1,6}){
    int mask=(1<<a)|(1<<((a+s)%7))|(1<<((a+s*t)%7));
    if(mask==(1|(1<<x)|(1<<y)))return true;
  }
  return false;
}

void extend(const Graph &g,bool swapcase,Word ft,int t){
  // Fixed suffixes at labels 0,t,1, the first normalized to 0000.
  vector<int> third;
  for(int z=0;z<L;z++)if(g.rev[z]==z){
    if(t==4&&!sep(ft,g.word[z]))continue;
    if(!swapcase&&(!triple(ft[2],g.word[z][2])||!triple(ft[3],g.word[z][3])))continue;
    third.push_back(z);
  }
  long long anchors=0,tests=0;
  array<int,8> chosen;
  auto test=[&](const array<int,8> &row){
    anchors++;
    Set c[128];c[0]=g.all;
    for(int mask=1;mask<128;mask++)c[mask]=c[mask&(mask-1)]&g.nb[row[__builtin_ctz(mask)]];
    for(int f:third){
      int bad=0;
      for(int i=0;i<7;i++)if(!g.at[f][row[i]])bad|=1<<i;
      Set nf=g.at[f],n0=g.at[0],nt=g.at[id(ft)];
      for(int b0=1;b0<128;b0++)if(__builtin_popcount(b0)==2)
        for(int b2=1;b2<128;b2++)if(!(b0&b2)&&__builtin_popcount(b2)==(t==2?2:3)){
          int b4=127^b0^b2;
          if(bad&b4)continue;
          // b0,b2,b4 partition the 7 anchor pairs at 0,2,4.
          // Label 1 must also separate from its own fixed suffix.
          Set p1=c[b4]&nf,p3=c[b0]&n0&nf,
              p5=c[b0|b2]&n0&nf,p6=c[b2|b4]&nt&nf;
          if(t==2)p5&=nt;else p1&=nt;
          tests++;
          if(finish(g,p1,p3,p5,p6))fail("lift from an invariant 16-window");
        }
    }
  };
  g.visit(g.at[0]&g.at[id(ft)],7,test,chosen);
  cout<<"swap="<<swapcase<<" t="<<t<<" suffix="<<id(ft)<<" anchors="<<anchors
      <<" tests="<<tests<<endl;
}

int main(){
  for(auto [a,b]:vector<pair<int,int>>{{1,1},{2,0},{0,2},{0,3},{1,2}}){
    Graph g(a,b);
    if(a+b==2)g.exclude17(3);
    if(a==1&&b==1)g.exclude17(1);
    if(a==2)g.exclude17(1);
    if(a==0&&b==3&&g.clique(g.at[0]&g.at[id({0,0,0,1})],7))fail("16 reflection");
    cout<<"inventory "<<a<<' '<<b<<" checked"<<endl;
    for(int t:{2,4}){
      if(a==0&&b==2)for(int j=1;j<=3;j++)extend(g,false,{0,0,1,j},t);
      if(a==1&&b==2)extend(g,true,{1,1,0,0},t);
    }
  }
  cout<<"All free-coordinate tests passed."<<endl;
}
