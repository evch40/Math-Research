// Uniform optimality at corank seven: exact finite and symbolic checks.
// g++ -std=c++17 -O3 seven.cpp -o seven && ./seven
// Keep assertions enabled. No external data files are read.
#ifdef NDEBUG
#error "This program requires assertions."
#endif
#include <string>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int n=12,m=3*n/2,rankK=n/2+1,N=1<<m;
using Row=array<int,n>;
using Edge=pair<int,int>;
using Graph=array<Edge,m>;
using Vec=array<int,m>;
// Enumerate all possible discovery-ordered cubic graphs. On seeing a new
// class, mark every discovery order obtained by changing the root and
// the order of new neighbors. No precomputed cubic-graph library is used.
struct Enum{
    Row A{},pos{},lab{};
    set<Row> seen;
    vector<Graph> G;
    long long leaves=0;
    void permute(int i,int B){
      if(i==n){
        Row code{};
        for(int j=0;j<n;j++)for(int t=A[lab[j]];t;t&=t-1)
          code[j]|=1<<pos[__builtin_ctz(t)];
        seen.insert(code);
        return;
      }
      int rest[3],cnt=0;
      for(int t=A[lab[i]];t;t&=t-1){
        int v=__builtin_ctz(t);if(pos[v]<0)rest[cnt++]=v;
      }
      do{
        for(int j=0;j<cnt;j++){
          lab[B+j]=rest[j];pos[rest[j]]=B+j;
        }
        permute(i+1,B+cnt);
      }while(next_permutation(rest,rest+cnt));
      for(int j=0;j<cnt;j++)pos[rest[j]]=-1;
    }
    void accept(){
      leaves++;
      if(seen.count(A))return;
      pos.fill(-1);
      for(int i=0;i<n;i++){
        lab[0]=i;pos[i]=0;permute(0,1);pos[i]=-1;
      }
      Graph g{};int t=0;
      for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i]>>j&1)
         g[t++]={i,j};
      assert(t==m);
      for(int S=1;S<(1<<(n-1));S++){
        int c=0;
        for(int x=S;x;x&=x-1)c+=__builtin_popcount(A[__builtin_ctz(x)]&~S);
        if(c<3)return;
      }
      G.push_back(g);
    }
    void walk(int i,int B){
      if(i==n){accept();return;}
      if(i>=B)return;
      int k=3-__builtin_popcount(A[i]),free=0;
      for(int j=i+1;j<B;j++)if(__builtin_popcount(A[j])<3)free|=1<<j;
      for(int sel=free;;sel=(sel-1)&free){
        int t=B+k-__builtin_popcount(sel);
        if(t>=B&&t<=n){
          int adj=sel+((1<<t)-(1<<B));
          A[i]^=adj;
          for(int x=adj;x;x&=x-1)A[__builtin_ctz(x)]^=1<<i;
          walk(i+1,t);
          A[i]^=adj;
          for(int x=adj;x;x&=x-1)A[__builtin_ctz(x)]^=1<<i;
        }
        if(!sel)break;
      }
    }
};
using Sets=array<vector<int>,rankK+1>;
// List the admissible deletion masks by excluding supersets of cuts.
Sets terms(const Graph &g){
  vector<uint8_t> disconnect(N);
  for(int S=1;S<(1<<(n-1));S++){
    int cut=0;
    for(int ei=0;ei<m;ei++)if(((S>>g[ei].first)^(S>>g[ei].second))&1)
      cut|=1<<ei;
    if(__builtin_popcount(cut)<=rankK){
      int other=N-1-cut;
      for(int w=other;;w=(w-1)&other){
        disconnect[cut|w]=1;
        if(!w)break;
      }
    }
  }
  Sets D;
  for(int x=0;x<N;x++){
    int k=__builtin_popcount(x);
    if(k<=rankK&&!disconnect[x])D[k].push_back(x);
  }
  return D;
}
using Poly=array<int,rankK+1>;
using Score=array<Poly,rankK+1>;
using Z=__int128_t;
using S=array<Z,rankK+1>;
struct Cand{
  int g,M; Score s{};
  Cand(int h=0,int mask=0):g(h),M(mask){}
  S eval(int q)const{
    S z{};for(int k=3;k<=rankK;k++)for(int l=k;l>=0;l--)z[k]=z[k]*q+s[k][l];
    return z;
  }
};
void zeta(vector<int>&a,bool sup){
  for(int d=1;d<N;d*=2)
    for(int i=0;i<N;i+=d*2){
      int *x=a.data()+i+(sup?0:d),*y=a.data()+i+(sup?d:0);
      for(int j=0;j<d;j++)x[j]+=y[j];
    }
}
// Coefficients of F_k(q 1 + chi(M)) for all star-balanced masks of a core
// having no disconnecting triples other than the twelve stars.
vector<Cand> scores(const Graph&g,int gi,const Sets &D){
 Row inc{};
 for(int i=0;i<m;i++){
   auto [a,b]=g[i];inc[a]|=1<<i;inc[b]|=1<<i;
 }
 vector<Cand> ans;
 if(D[3].size()!=804)return ans;
 for(int w=0;w<N-1;w++){
   int cnt=__builtin_popcount(w),a=cnt/6,b=(cnt+5)/6;
   bool ok=true;for(int st:inc){
     int t=__builtin_popcount(w&st);if(t<a||t>b){ok=false;break;}
   }
   if(ok)ans.emplace_back(gi,w);
 }
 for(int k=3;k<=rankK;k++){
   vector<int> f(N); for(int a:D[k])f[a]++;
   zeta(f,true); // f[J] = number of deletions D with J contained in D
   for(int j=0;j<=k;j++){
     vector<int> vals(N);
     for(int i=0;i<N;i++)if(__builtin_popcount(i)==j)vals[i]=f[i];
     zeta(vals,false); // vals[M] sums f[J] over j-subsets of M
     for(auto&c:ans)c.s[k][k-j]=vals[c.M];
   }
 }
 return ans;
}
using RowS=array<S,m>;

// Indices refer to the discovery order of the enumerator above.
constexpr int Y=55, A=56, B=51;
const Graph YG={Edge{0,1},{0,2},{0,3},{1,4},{1,5},{2,6},{2,7},{3,8},{3,9},{4,7},{4,9},{5,6},{5,8},{6,10},{7,11},{8,11},{9,10},{10,11},};
const Graph AG={Edge{0,1},{0,2},{0,3},{1,4},{1,5},{2,6},{2,7},{3,8},{3,9},{4,7},{4,9},{5,8},{5,10},{6,8},{6,11},{7,10},{9,11},{10,11},};
const Graph BG={Edge{0,1},{0,2},{0,3},{1,4},{1,5},{2,5},{2,6},{3,7},{3,8},{4,8},{4,9},{5,10},{6,9},{6,11},{7,9},{7,10},{8,11},{10,11},};
constexpr int X[]={0,1,131073,168,8833,131745,134337,134049,140241,142289,144361,145393,161715,163755,191997,192509,196591,196607};
constexpr int U[]={0,0,0,0,0,0,0,2731,8160,30610,58810,59315,126174,161275,125949,192447,192511,196607};
constexpr int threshold[]={9,9,16,1,2,14,14,9,1,2,1,5,5,5,1,4,6,5};
int targetMask(int q,int r){return !q?U[r]:(q==1&&r==3?16900:X[r]);}
int targetCore(int q,int r){return (q==1&&r==3)?A:Y;}
bool admitted(int q,int r){
  return (q>=1||r>=7)&&q<threshold[r]&&!(q==0&&r==14)&&!(q==1&&r==12);
}
Z direct(const vector<int>&D,int M,int q,int k){
 Z h[8]{},v=0;for(int t:D)h[__builtin_popcount(t&M)]++;
 for(int i=0;i<=k;i++){Z z=h[i];for(int j=0;j<k;j++)z*=q+(j<i);v+=z;}
 return v;
}


// For q>0 the matrix records the two edge colors, not the absolute
// lengths. For q=0 it records contracted multiplicities and loops.
struct Matrix {
  int size=0;
  array<Row,n> a{},sorted{};
  Matrix()=default;
  Matrix(const Graph&g,int M,bool positive){
    Row id{};for(int i=0;i<n;i++)id[i]=i;
    if(!positive)for(int i=0;i<m;i++)if(!(M>>i&1)){
      int s=id[g[i].first],t=id[g[i].second];
      assert(s!=t);
      for(int&v:id)if(v==t)v=s;
    }
    Row where{};where.fill(-1);
    for(int s:id)if(where[s]<0)where[s]=size++;
    if(!positive)assert(size==__builtin_popcount(M)-6);
    for(int i=0;i<m;i++)if(positive||(M>>i&1)){
      int u=where[id[g[i].first]],v=where[id[g[i].second]];
      int w=positive?1+(M>>i&1):1;
      a[u][v]+=w;
      if(u!=v)a[v][u]+=w;
    }
    sorted=a;
    for(auto &row:sorted)sort(row.begin(),row.end());
  }
  bool simple()const{
    for(int i=0;i<size;i++)if(a[i][i]||sorted[i].back()>1)return false;
    return true;
  }
  bool iso(const Matrix&b,Row p={},int used=0,int i=0)const{
    if(b.size!=size)return false;
    if(i==size)return true;
    for(int j=0;j<size;j++)if(!(used>>j&1)&&a[i][i]==b.a[j][j]&&sorted[i]==b.sorted[j]){
      bool ok=true;
      for(int h=0;h<i;h++)if(a[i][h]!=b.a[j][p[h]])ok=false;
      p[i]=j;
      if(ok&&iso(b,p,used|(1<<j),i+1))return true;
    }
    return false;
  }
};

using Data=vector<Sets>;
S goal(const Data&T,int q,int r){
  S z{};
  for(int k=3;k<=7;k++)z[k]=direct(T[targetCore(q,r)][k],targetMask(q,r),q,k);
  return z;
}
int choose(int a,int b){
  int z=1;
  for(int i=1;i<=b;i++)z=z*(a-i+1)/i;
  return z;
}
constexpr int raw[]={0,0,0,0,15,13,12,10};

// Compare all valid contractions. Also check the elementary bound for
// unbalanced vectors up to the cutoffs used by the branching routine.
void contractions(const Data&T,const vector<Graph>&G){
  array<S,m> best{};
  array<Matrix,m> target;
  for(int r=7;r<m;r++){
    assert(__builtin_popcount(U[r])==r);
    best[r]=goal(T,0,r);
    assert(best[r][7]>0);
    target[r]=Matrix(G[Y],U[r],false);
    if(r>=12)assert(target[r].simple());
    for(int k=3;k<=7;k++)if(k==3||r<=raw[k])
      assert(choose(r,k)-choose(r-2,k-2)<=best[r][k]);
  }
  int cases=0,ties=0;
  for(int g=0;g<(int)T.size();g++){
    vector<array<int,8>> val(N);
    for(int k=3;k<=7;k++){
      vector<int> f(N);
      for(int w:T[g][k])f[w]=1;
      zeta(f,false);
      for(int w=0;w<N;w++)val[w][k]=f[w];
    }
    for(int w=0;w<N-1;w++)if(val[w][7]){
      int r=__builtin_popcount(w);
      S z{};
      for(int k=3;k<=7;k++){
        z[k]=val[w][k];
        if(admitted(0,r))assert(z[k]<=best[r][k]);
      }
      cases++;
      assert(z<=best[r]);
      if(z==best[r]){
        ties++;
        assert(target[r].iso(Matrix(G[g],w,false)));
      }
    }
  }
  cout<<"Contractions: "<<cases<<" valid, "<<ties<<" ties."<<endl;
}


// Exact lexicographic comparison for the high-survival polynomial.
// Discard extra three-cuts and unbalanced vertex loads by convexity.
void near_one(const Data&T,const vector<Graph>&G){
  array<Cand,m> base{};
  array<S,m> small{};
  array<Matrix,m> graph1,graph2;
  int found=0;
  for(int r=0;r<m;r++){
    small[r]=goal(T,1,r);
    graph1[r]=Matrix(G[targetCore(1,r)],targetMask(1,r),true);
    graph2[r]=Matrix(G[Y],X[r],true);
  }
  for(auto&c:scores(G[Y],Y,T[Y])){
    int r=__builtin_popcount(c.M);
    if(c.M==X[r]){base[r]=c;found++;}
  }
  assert(found==18);
  bool foundAlt=false;
  int items=0,ties1=0,ties2=0,largeErr=0;
  for(int g=0;g<(int)T.size();g++)for(const auto&c:scores(G[g],g,T[g])){
    items++;
    int r=__builtin_popcount(c.M);
    if(c.M==16900&&g==A&&r==3)foundAlt=true;
    S z=c.eval(1);
    assert(z<=small[r]);
    if(z==small[r]){
      ties1++;
      assert(graph1[r].iso(Matrix(G[g],c.M,true)));
    }
    if(c.s==base[r].s){
      ties2++;
      assert(graph2[r].iso(Matrix(G[g],c.M,true)));
      continue;
    }
    for(int k=3;k<=7;k++)if(c.s[k]!=base[r].s[k]){
      // Compare on q >= 2 in powers of q-2.
      for(int j=0;j<=k;j++){
        Z d=0;
        for(int h=j;h<=k;h++)
           d+=Z(base[r].s[k][h]-c.s[k][h])*choose(h,j)*(1<<(h-j));
        if(d<0||(!j&&!d)){
          if(largeErr<10)cerr<<"check "<<g<<" "<<c.M<<" "<<r<<" "<<k<<" "<<j<<" "<<(long long)d<<endl;
          largeErr++;
        }
      }
      break;
    }
  }
  assert(foundAlt);
  cout<<"Balanced stars: "<<items<<" masks, "<<ties1<<" small ties, "<<ties2
      <<" large ties, "<<largeErr<<" errors."<<endl;
  assert(largeErr==0);
}

// Evaluate all marked sets at every admitted q>0, collecting the largest
// coefficient at fixed weight. The two entries for a bit transform as
// (u,v) -> (u+q v, u+(q+1) v).
void balanced(const Data&T){
  vector<int> bits(N);
  for(int i=0;i<N;i++)bits[i]=__builtin_popcount(i);
  int checks=0;
  for(int q=1;q<16;q++){
    RowS best{};
    for(int r=0;r<m;r++)if(admitted(q,r))best[r]=goal(T,q,r);
    for(const auto &D:T)for(int k=4;k<=7;k++){
      vector<int64_t> a(N);
      for(int w:D[k])a[w]=1;
      for(int d=1;d<N;d*=2)for(int j=0;j<N;j+=d*2){
        auto x=a.data()+j,y=x+d;
        for(int i=0;i<d;i++){x[i]+=q*y[i];y[i]+=x[i];}
      }
      for(int w=0;w<N-1;w++){
        int r=bits[w];
        if(best[r][k]){
          assert(a[w]<=best[r][k]);checks++;
        }
      }
    }
  }
  cout<<"Balanced positive comparisons: "<<checks<<endl;
}


// Offsets at the first excluded q and above. The three masks mark,
// respectively, offsets -1,+1,+2 relative to q.
constexpr int witness[18][3]={
    {2,1,0},
    {2,131073,0},
    {24586,2112,131073},
    {0,131105,0},
    {0,131713,0},
    {2,131744,1},
    {0,3072,131073},
    {0,4897,131072},
    {0,142273,0},
    {0,135137,0},
    {0,145377,0},
    {0,139232,1},
    {0,145395,0},
    {0,8181,131072},
    {0,192501,0},
    {0,196589,0},
    {0,196588,1},
    {0,49151,131072}
};
S expansion(const vector<int>&D,const Vec&x){
  S result{};
  for(int w:D){
    S v{};v[0]=1;int h=0;
    for(;w;w&=w-1){
      int i=__builtin_ctz(w);h++;
      for(int j=h;j>=0;j--)v[j]=v[j]*x[i]+(j?v[j-1]:0);
    }
    for(int j=0;j<=7;j++)result[j]+=v[j];
  }
  return result;
}
void exclusions(const Data&T){
  int count=0,largest=0;
  for(int r=0;r<m;r++){
    for(int q=0;q<threshold[r];q++)if(admitted(q,r)){
      count++;largest=max(largest,18*q+r);
    }
    int q=(r==3?2:threshold[r]);
    Vec x{},y{};
    int mass=0;
    for(int i=0;i<m;i++){
      x[i]=q+(X[r]>>i&1);
      y[i]=q-(witness[r][0]>>i&1)+(witness[r][1]>>i&1)+2*(witness[r][2]>>i&1);
      assert(y[i]>0);mass+=y[i];
    }
    assert(mass==18*q+r);
    auto u=expansion(T[Y][7],x),v=expansion(T[Y][7],y);
    assert(v[0]>u[0]);
    for(int i=1;i<=7;i++)assert(v[i]>=u[i]);
  }
  // Isolated comparisons (14,21,30 edges).
  assert(Matrix(YG,192471,false).simple());
  assert(__builtin_popcount(192471)==14&&direct(T[Y][7],192471,0,7)==1280&&goal(T,0,14)[7]==1254);
  assert(__builtin_popcount(131105)==3&&direct(T[Y][7],131105,1,7)==26411&&goal(T,1,3)[7]==26244);
  assert(__builtin_popcount(178099)==12&&direct(T[B][7],178099,1,7)==331776&&goal(T,1,12)[7]==330992);
  assert(count==100&&largest==272);
  cout<<"Exclusions passed. Admitted sizes: "<<count<<", largest "<<largest<<endl;
}
struct Node{ int u,w,i; };
struct Result{ Z f=0; array<Z,18> g{}; };
struct Oracle{
    // Nodes 0,1 are constants. Other nodes are u+x_i*w.
    vector<Node> nodes{{},{}};
    vector<Z> val,adj;
    int k;
    
    Oracle(const vector<int>& F,int degree):k(degree){
        vector<int> ids(N);
        for(int w:F)ids[w]=1;
        for(int i=0;i<18;i++){
            map<Edge,int> memo;
            for(int j=0;j<N>>(i+1);j++){
                int u=ids[2*j], w=ids[2*j+1];
                if(!w){ids[j]=u;continue;}
                int &t=memo[{u,w}];
                if(!t){t=nodes.size();nodes.push_back({u,w,i});}
                ids[j]=t;
            }
        }
        assert(ids[0]==int(nodes.size())-1);
        val.resize(nodes.size()); adj.resize(nodes.size());
    }
    Result operator()(const Vec &z){
        Result r;
        val[0]=0;val[1]=1;
        for(int t=2;t<(int)nodes.size();t++){
            const auto &n=nodes[t];
            val[t]=val[n.u]+z[n.i]*val[n.w];
        }
        r.f=val.back();
        fill(adj.begin(),adj.end(),0);
        adj.back()=1;
        for(int t=(int)nodes.size()-1;t>=2;t--){
            const auto &n=nodes[t];
            r.g[n.i]+=adj[t]*val[n.w];
            if(n.u>1)adj[n.u]+=adj[t];
            if(n.w>1)adj[n.w]+=adj[t]*z[n.i];
        }
        return r;
    }
    Z mixed(Vec z,int a,int b,Z gb){
        z[a]++;
        return (*this)(z).g[b]-gb;
    }
};
struct Search{
    Oracle &P;
    int m;
    Z T; // scaled by Q^k
    int Q;
    long long boxes=0,evals=0;
    bool prove(Vec lo,Vec hi,Vec z){
        boxes++;
        int L=0,H=0;
        for(int i=0;i<18;i++){L+=lo[i];H+=hi[i];}
        if(L>m||H<m)return true;
        int rest=m*Q;
        bool unbalancedPossible=false;
        for(int i=0;i<18;i++){
            int u=lo[i],v=hi[i];
            lo[i]=max(u,m-H+v);hi[i]=min(v,m-L+u);
            assert(lo[i]<=hi[i]);
            if(lo[i]<m/18||hi[i]>(m+17)/18)unbalancedPossible=true;
            z[i]=clamp(z[i],lo[i]*Q,hi[i]*Q);
            rest-=z[i];
        }
        if(!unbalancedPossible)return true;
        for(int i=0;i<18&&rest;i++){
            int d=clamp(rest,lo[i]*Q-z[i],hi[i]*Q-z[i]);
            z[i]+=d;rest-=d;
        }
        assert(rest==0);
        for(int it=0;;it++){
            Result w=P(z);evals++;
            if(w.f==0)break;
            int a=-1,b=-1;
            for(int i=0;i<18;i++){
                if(z[i]<hi[i]*Q&&(a<0||w.g[i]>w.g[a]))a=i;
                if(z[i]>lo[i]*Q&&(b<0||w.g[i]<w.g[b]))b=i;
            }
            if(a<0||b<0||w.g[a]<=w.g[b]){
                if(w.f<=T)return true;
                break;
            }
            // Every pruning test uses an exact upper bound for the tangent gap.
            if(w.f<=T){
                Z gap=0;
                for(int i=0;i<18;i++)
                    gap+=min(Z(0),w.g[i]-w.g[a])*(lo[i]*Q-z[i]);
                if(8*gap<=w.f&&8*w.f+9*gap<=8*T)return true;
                // Sharper exact linear maximum, by filling in decreasing order of gradient.
                if(it<5||it%3==1){
                    Vec ix{};
                    for(int i=0;i<18;i++)ix[i]=i;
                    sort(ix.begin(),ix.end(),[&](int i,int j){return w.g[i]>w.g[j];});
                    int room=m*Q;
                    for(int i=0;i<18;i++)room-=lo[i]*Q;
                    gap=0;
                    for(int i:ix){
                        int d=min(room,(hi[i]-lo[i])*Q);
                        room-=d;
                        gap+=w.g[i]*(lo[i]*Q+d-z[i]);
                    }
                    assert(room==0&&gap>=0);
                    if(8*gap<=w.f&&8*w.f+9*gap<=8*T)return true;
                }
            }
            // Diagonal-curvature projected ascent is only a search heuristic.
            if(it<4){
                int U=m*Q;
                Z C=(w.f/U*(P.k*(P.k-1)*18))/(17*U);
                C=P.k>=6?C*2:C+C/4;
                if(C>0){
                    Vec t;
                    Z low=*min_element(w.g.begin(),w.g.end());
                    for(int i=0;i<18;i++)
                        t[i]=z[i]+int(min(Z(2*U),(w.g[i]-low+C/2)/C));
                    int l=0,h=3*U;
                    while(l<h){
                        int shift=(l+h)/2,tot=0;
                        for(int i=0;i<18;i++)
                            tot+=clamp(t[i]-shift,lo[i]*Q,hi[i]*Q);
                        if(tot<=U)h=shift;else l=shift+1;
                    }
                    Vec next;
                    int rem=U;
                    for(int i=0;i<18;i++){
                        next[i]=clamp(t[i]-l,lo[i]*Q,hi[i]*Q);
                        rem-=next[i];
                    }
                    for(int i=0;i<18&&rem;i++)if(next[i]<hi[i]*Q&&t[i]-l>=lo[i]*Q){
                        next[i]++;rem--;
                    }
                    assert(!rem);
                    if(next!=z){z=next;continue;}
                }
            }
            // If useful, transfer along the most promising pair.
            if(it>=80)break;
            Z A=w.g[a]-w.g[b],B=P.mixed(z,a,b,w.g[b]);
            int d=min(hi[a]*Q-z[a],z[b]-lo[b]*Q);
            evals++;
            if(B)d=int(min(Z(d),(A+B)/(2*B)));
            if(!d)break;
            z[a]+=d;z[b]-=d;
        }
        int best=-1,split=-1;
        for(int i=0;i<18;i++)if(lo[i]<hi[i]){
            int d=z[i]%Q,merit=min(d,Q-d);
            if(merit>best){best=merit;split=i;}
        }
        if(best<=0){
            bool unbalanced=false;
            for(int t:z){
                assert(t%Q==0);
                if(t/Q<m/18||t/Q>(m+17)/18)unbalanced=true;
            }
            if(unbalanced) {
                evals++;
                if(P(z).f>T){
                    cerr<<"FAILED at m="<<m<<" k="<<P.k<<" x=";
                    for(int t:z)cerr<<" "<<t/Q;
                    cerr<<endl;
                    return false;
                }
            }
            if(split<0)return true;
        }
        int i=split,t=clamp(z[i]/Q,lo[i],hi[i]-1);
        Vec h=hi,l=lo;
        h[i]=t; l[i]=t+1;
        return prove(lo,h,z)&&prove(l,hi,z);
    }
};

// Data for the asymptotic transition at m=18q.
void gradients(const Data&T){
  auto grad=[](const vector<int>&F){
    Vec z{};
    for(int w:F)for(;w;w&=w-1)z[__builtin_ctz(w)]++;
    return z;
  };
  int count3=0,count4=0,count5=0;
  for(int g=0;g<(int)T.size();g++){
    assert(T[g][3].size()<=804);
    if(T[g][3].size()!=804)continue;
    count3++;
    for(int a:grad(T[g][3]))assert(a==134);
    assert(T[g][4].size()<=2862);
    if(T[g][4].size()!=2862)continue;
    count4++;
    for(int a:grad(T[g][4]))assert(a==636);
    assert(g==Y||g==A);
    assert(T[g][5].size()==(g==Y?7048:7047));
    if(g!=Y)continue;
    count5++;
    auto v=grad(T[g][5]);
    for(int i=0;i<m;i++)assert(v[i]==((i==0||i==17)?1960:(i>=5&&i<=12?1958:1957)));
  }
  cout<<"Surviving cores after degrees 3,4,5: "<<count3<<", "<<count4<<", "<<count5<<endl;
  assert(count4==2&&count5==1);
}

void boxes(const Data&T){
  const int Q=1008;
  long long roots=0,visited=0,evals=0;
  for(int k=7;k>=4;k--){
    for(int gi=0;gi<(int)T.size();gi++){
      Oracle P(T[gi][k],k);
      for(int size=7;size<=272;size++){
        int q=size/18,r=size%18;
        if(!admitted(q,r)||size<=raw[k])continue;
        Z bound=direct(T[targetCore(q,r)][k],targetMask(q,r),q,k);
        for(int j=0;j<k;j++)bound*=Q;
        Vec lo{},hi,z;
        hi.fill(size);z.fill(size*Q/18);
        Search test{P,size,bound,Q};
        assert(test.prove(lo,hi,z));
        roots++;visited+=test.boxes;evals+=test.evals;
      }
    }
    cout<<"Through degree "<<k<<": "<<roots<<" roots, "<<visited
        <<" boxes, "<<evals<<" evaluations."<<endl;
  }
  assert(roots==21375);
}

int main(int argc,char**argv){
  assert(argc<=2);
  string mode=argc==2?argv[1]:"all";
  assert(mode=="all"||mode=="algebra"||mode=="boxes");
  Enum e;e.walk(0,1);
  const auto &G=e.G;
  assert(e.leaves==9609&&e.seen.size()==9609&&G.size()==57);
  assert(G[Y]==YG&&G[A]==AG&&G[B]==BG);
  Data T;
  for(const auto &g:G)T.push_back(terms(g));
  if(mode!="boxes"){
    gradients(T);
    contractions(T,G);
    near_one(T,G);
    exclusions(T);
    balanced(T);
  }
  if(mode!="algebra")boxes(T);
  cout<<"Selected verification passed: "<<mode<<endl;
}

