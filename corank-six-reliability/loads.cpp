// Corank-six attenuation bounds: finite exceptional cases.
// Compile: g++ -O3 -std=c++17 loads.cpp -o loads && ./loads
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#ifdef NDEBUG
#error "Build with assertions enabled."
#endif
using namespace std;

using Z=int64_t;
using Vec=array<int,15>;
using Edge=pair<int,int>;
using Graph=array<Edge,15>;
const Graph cores[14]={
    {Edge{0,1},{1,2},{2,3},{3,4},{4,0},{5,7},{6,8},{7,9},{8,5},{9,6},{0,5},{1,6},{2,7},{3,8},{4,9}},
    {Edge{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,6},{3,7},{4,6},{4,8},{5,6},{5,9},{7,8},{7,9},{8,9}},
    {Edge{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,6},{3,7},{4,6},{4,8},{5,7},{5,9},{6,8},{7,9},{8,9}},
    {Edge{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,6},{3,7},{4,6},{4,8},{5,7},{5,9},{6,9},{7,8},{8,9}},
    {Edge{0,1},{0,2},{0,3},{1,4},{1,5},{2,4},{2,6},{3,7},{3,8},{4,7},{5,8},{5,9},{6,8},{6,9},{7,9}},
    {Edge{0,1},{0,2},{0,3},{1,4},{1,5},{2,4},{2,6},{3,5},{3,7},{4,8},{5,9},{6,7},{6,9},{7,8},{8,9}},
    {Edge{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,6},{3,7},{4,6},{4,8},{5,7},{5,8},{6,9},{7,9},{8,9}},
    {Edge{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,4},{3,6},{4,7},{5,6},{5,8},{6,9},{7,8},{7,9},{8,9}},
    {Edge{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,4},{3,6},{4,7},{5,8},{5,9},{6,8},{6,9},{7,8},{7,9}},
    {Edge{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,6},{3,7},{4,6},{4,7},{5,8},{5,9},{6,8},{7,9},{8,9}},
    {Edge{0,1},{0,2},{0,3},{1,4},{1,5},{2,4},{2,5},{3,6},{3,7},{4,8},{5,9},{6,8},{6,9},{7,8},{7,9}},
    {Edge{0,1},{0,2},{0,3},{1,2},{1,4},{2,5},{3,4},{3,6},{4,7},{5,8},{5,9},{6,7},{6,8},{7,9},{8,9}},
    {Edge{0,1},{0,2},{0,3},{1,4},{1,5},{2,4},{2,6},{3,5},{3,7},{4,8},{5,9},{6,8},{6,9},{7,8},{7,9}},
    {Edge{0,1},{0,2},{0,3},{1,4},{1,5},{2,4},{2,6},{3,5},{3,7},{4,8},{5,9},{6,7},{6,8},{7,9},{8,9}}
};
const Vec masks={0,1,40,1540,105,1226,235,1645,1662,1775,1023,4094,16125,16127,16383};
constexpr int small[]={63,1583,1662,1775,1023,4094,16125,16127,16383};
constexpr int N=1<<15;
struct Node{ int u,w,i; };
struct Result{ Z f=0; array<Z,15> g{}; };
struct Poly{
    // Nodes 0,1 are constants. Other nodes are u+x_i*w.
    vector<Node> nodes{{},{}};
    vector<array<int,4>> pairs[15][15];
    vector<Z> val,adj;
    int k,scale;
    int terms=0;
    Poly(const Graph &G,int degree):k(degree),scale(k==4?64:k==5?40:16){
        vector<int> ids(N);
        for(int D=0;D<N;D++)if(__builtin_popcount(D)==k){
            int seen=1;
            for(int j=0;j<9;j++)for(int i=0;i<15;i++)if(!(D>>i&1)){
                auto [u,v]=G[i];
                int pairmask=(1<<u)|(1<<v);
                if(seen&pairmask)seen|=pairmask;
            }
            if(seen!=1023)continue;
            ids[D]=1;terms++;
            for(int a=0;a<15;a++)if(D>>a&1)for(int b=0;b<15;b++)if(b!=a&&(D>>b&1)){
                array<int,4> t{};int h=0;
                for(int j=0;j<15;j++)if((D>>j&1)&&j!=a&&j!=b)t[h++]=j;
                pairs[a][b].push_back(t);
            }
        }
        for(int i=0;i<15;i++){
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
    Z mixed(const Vec&z,int a,int b){
        Z v=0;
        for(auto&t:pairs[a][b]){
            Z p=Z(z[t[0]])*z[t[1]];
            if(k>=5)p*=z[t[2]];
            if(k>=6)p*=z[t[3]];
            v+=p;
        }
        return v;
    }
};
struct Search{
    Poly &P;
    int m;
    Z T; // scaled by scale^k
    int Q;
    bool skipBalanced;
    long long boxes=0,evals=0;
    bool prove(Vec lo,Vec hi,Vec z){
        boxes++;
        int L=0,H=0;
        for(int i=0;i<15;i++){L+=lo[i];H+=hi[i];}
        if(L>m||H<m)return true;
        int rest=m*Q;
        bool unbalancedPossible=false;
        for(int i=0;i<15;i++){
            int u=lo[i],v=hi[i];
            lo[i]=max(u,m-H+v);hi[i]=min(v,m-L+u);
            assert(lo[i]<=hi[i]);
            if(lo[i]<m/15||hi[i]>(m+14)/15)unbalancedPossible=true;
            z[i]=clamp(z[i],lo[i]*Q,hi[i]*Q);
            rest-=z[i];
        }
        if(skipBalanced&&!unbalancedPossible)return true;
        for(int i=0;i<15&&rest;i++){
            int d=clamp(rest,lo[i]*Q-z[i],hi[i]*Q-z[i]);
            z[i]+=d;rest-=d;
        }
        assert(rest==0);
        for(int it=0;;it++){
            Result w=P(z);evals++;
            if(w.f==0)break;
            int a=-1,b=-1;
            for(int i=0;i<15;i++){
                if(z[i]<hi[i]*Q&&(a<0||w.g[i]>w.g[a]))a=i;
                if(z[i]>lo[i]*Q&&(b<0||w.g[i]<w.g[b]))b=i;
            }
            if(a<0||b<0||w.g[a]<=w.g[b]){
                if(w.f<=T)return true;
                break;
            }
            if(w.f<=T){
                Z gap=0;
                for(int i=0;i<15;i++)
                    gap+=min(Z(0),w.g[i]-w.g[a])*(lo[i]*Q-z[i]);
                if(2*gap<=w.f&&w.f+2*gap<=T)return true;
                // Sharper exact linear maximum, by filling in decreasing order of gradient.
                if(it%3==2){
                    Vec ix{};
                    for(int i=0;i<15;i++)ix[i]=i;
                    sort(ix.begin(),ix.end(),[&](int i,int j){return w.g[i]>w.g[j];});
                    int room=m*Q;
                    for(int i=0;i<15;i++)room-=lo[i]*Q;
                    gap=0;
                    for(int i:ix){
                        int d=min(room,(hi[i]-lo[i])*Q);
                        room-=d;
                        gap+=w.g[i]*(lo[i]*Q+d-z[i]);
                    }
                    assert(room==0&&gap>=0);
                    if(2*gap<=w.f&&w.f+2*gap<=T)return true;
                }
            }
            if(it>=35)break;
            Z A=w.g[a]-w.g[b],B=P.mixed(z,a,b);
            int d=min(hi[a]*Q-z[a],z[b]-lo[b]*Q);
            if(B)d=int(min(Z(d),(A+B)/(2*B)));
            if(!d)break;
            z[a]+=d;z[b]-=d;
        }
        int best=-1,split=-1;
        for(int i=0;i<15;i++)if(lo[i]<hi[i]){
            int d=z[i]%Q,merit=min(d,Q-d);
            if(merit>best){best=merit;split=i;}
        }
        if(best<=0){
            bool unbalanced=false;
            for(int t:z){
                assert(t%Q==0);
                if(t/Q<m/15||t/Q>(m+14)/15)unbalanced=true;
            }
            if(!skipBalanced||unbalanced) {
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
int main(){
    long long boxes=0,evals=0,roots=0,failed=0;
    constexpr int first=6,last=119;
    for(int k=4;k<=6;k++){
        Poly A(cores[0],k);
        int Q=A.scale;
        for(int g=0;g<14;g++){
            Poly P(cores[g],k);
            long long B=0,E=0;
            for(int m=first;m<=last;m++){
                int q=m/15,r=m%15;
                assert(m>=6&&m<=119);
                // Analytic inequalities cover these cases separately.
                if(g==0&&q>=(k==4?3:k==5?5:6))continue;
                if(g!=0&&q>=(k==4?8:k==5?4:3))continue;
                if(q==0&&m<=(k==4?12:k==5?10:9))continue;
                int X=(q?masks[r]:small[m-6]);
                Vec x;for(int i=0;i<15;i++)x[i]=(q+(X>>i&1))*Q;
                Z T=A(x).f;
                if(g!=0&&q>0&&k==6){
                    // Strict dominance of every other positive-regime core.
                    Z t=1;for(int h=0;h<k;h++)t*=Q;
                    T-=t;
                }
                for(int t=0;t<((g==0&&q>0)?2:1);t++){
                    Vec l{},h,z;
                    h.fill(m);z.fill(m*Q/15);
                    if(g==0&&q>0){
                        if(t==0)h[0]=q-1;
                        else l[0]=(m+14)/15+1;
                    }
                    Search S{P,m,T,Q,q==0||g==0};
                    if(!S.prove(l,h,z)){cerr<<"core "<<g<<endl;failed++;}
                    B+=S.boxes;E+=S.evals;roots++;
                }
            }
            boxes+=B;evals+=E;
            cout<<"k="<<k<<" g="<<g<<" poly="<<P.nodes.size()<<" boxes="<<B<<" evals="<<E<<endl;
        }
    }
    cout<<"roots "<<roots<<" boxes "<<boxes<<" evals "<<evals<<" failures "<<failed<<endl;
    return failed>0;
}
