#include <algorithm>
#include <array>
#include <cassert>
#include <complex>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z=long long;
using I=__int128_t;
using mask=uint64_t;
using C=complex<Z>;
constexpr Z M=1024;
Z ab(Z x){return x<0?-x:x;}
I ab(I x){return x<0?-x:x;}
constexpr Z scale=1LL<<24;
struct It{
    Z l,h;
    It(Z z):l(z*scale),h(l){}
    It(Z a,Z b):l(a),h(b){}
    It operator+(It a)const{return {l+a.l,h+a.h};}
    It operator-(It a)const{return {l-a.h,h-a.l};}
    It operator*(It a)const{
        I v=I(l)*a.l,w=I(h)*a.l,x=I(l)*a.h,y=I(h)*a.h;
        return {Z((min(min(v,w),min(x,y))-scale+1)/scale),Z((max(max(v,w),max(x,y))+scale-1)/scale)};
    }
    It sq()const{
        It u=*this**this;
        return {max(0LL,u.l),u.h};
    }
};
struct Box{
    array<Z,5> x,r; // center and radius in units of 1/M
    bool possible()const{
        auto get=[&](int j){return It((x[j]-r[j])*(scale/M),(x[j]+r[j])*(scale/M));};
        It t=get(0),a=get(1),b=get(2),c=get(3),d=get(4);
        It s=t.sq(),A=a.sq()+b.sq(),D=c.sq()+d.sq();
        if((s*3).l>scale||((It(1)-s)*A+D*6).l>2*scale)return false;
        if(((It(1)-s*2)*c-t*3*D).h<0)return false;
        It reN=a*(It(1)-s)-t*2,imN=b*(It(1)-s);
        It reP=It(1)-s*2-t*c*3,imP=It(0)-t*d*3;
        It reQ=c*(It(1)-s*3),imQ=d*(It(1)-s*3);
        It E=reP-reN*t,F=imP-imN*t;
        It G=reQ*4-reP*t*2+reN*s,H=imQ*4-imP*t*2+imN*s;
        It U=E*reN+F*imN,V=E*G+F*H,W=imN*G-reN*H;
        if(r[3]==0){
            if((reP*reN*2-t*(reN.sq()+imN.sq())).h<0)return false;
        }else if(U.h<0||V.h<0||(U*V*4-W.sq()).h<0)return false;
        if(((a-t*2).sq()+b.sq()-s.sq()*A).h<0)return false;
        return true;
    }
};
int choose(int n,int k){if(k<0||k>n)return 0;return k==0?1:choose(n-1,k)+choose(n-1,k-1);}
Z ipow(Z x,int n){return n?x*ipow(x,n-1):1;}
C cpow(C x,int n){return n?x*cpow(x,n-1):C(1);}
struct Poly{
    int N,k,q;
    C w0,w1;
    C operator()(int i,int j)const{
        Z m=(N==6?60:12)/choose(N,k)*ipow(q,N-i-j);
        C s{};
        for(int u=0;u<=i;u++)for(int v=0;v<=j;v++)
            s+=cpow(w0,i-u)*cpow(w1,u)*conj(cpow(w0,j-v)*cpow(w1,v))*Z(choose(i,u)*choose(j,v)*choose(N-i-j,k-u-v));
        return s*m;
    }
};
struct Wpoly{
    Z a,b,c,m,x;
    C d,e,f,g,z;
    Wpoly(Poly p){
        m=p(0,0).real(); x=p(1,0).real();
        b=p(1,1).real()-m;
        a=p(2,2).real()-4*p(1,1).real()+2*m;
        c=p(3,3).real()-9*p(2,2).real()+18*p(1,1).real()-6*m;
        d=p(2,1)-2LL*p(1,0);e=p(2,0);
        f=p(3,2)-6LL*p(2,1)+6LL*p(1,0);
        g=p(3,1)-3LL*p(2,0);z=p(3,0);
    }
    template<bool neg> bool check(const Box &B)const{
        Z t=B.x[0],rt=B.r[0],p=B.x[1],r=B.x[2],u=B.x[3],v=B.x[4],
           dp=B.r[1],dr=B.r[2],du=B.r[3],dv=B.r[4];
        for(int i=0;i<(neg?2:3);i++){
            Z T=i==0?t-rt:i==1?t+rt:t;
            Z R=i==2?t*t-rt*rt:T*T;
            I A=I(a)*M*M,B0=I(b)*M*M+I(2)*x*M*T+I(m)*R,D0=I(c)*M*M;
            I X=I(d.real())*M*M+I(e.real())*M*T,Y=I(d.imag())*M*M+I(e.imag())*M*T;
            I V=I(f.real())*M*M,U=-I(f.imag())*M*M;
            I L=I(g.real())*M*M+I(z.real())*M*T,K=I(g.imag())*M*M+I(z.imag())*M*T;
            I val=A*M*M+B0*(p*p+r*r)+D0*(u*u+v*v)+2*M*(X*p+Y*r+V*u+U*v)+2*(L*(p*u+r*v)+K*(r*u-p*v));
            if(neg&&val>=0)return false;
            I e0=2*(ab(B0*p+X*M+L*u-K*v)*dp+ab(B0*r+Y*M+L*v+K*u)*dr+
              ab(D0*u+V*M+L*p+K*r)*du+ab(D0*v+U*M+L*r-K*p)*dv+
              ab(L)*(dp*du+dr*dv)+ab(K)*(dp*dv+dr*du));
            if(neg){
                if(val+e0+max<I>(0,B0)*(dp*dp+dr*dr)+max<I>(0,D0)*(du*du+dv*dv)>=0)return false;
            }else{
                Z k=max(0LL,ab(p)-dp),l=max(0LL,ab(r)-dr),j=max(0LL,ab(u)-du),h=max(0LL,ab(v)-dv);
                I den=M*M-(t+rt)*(t+rt),num=I(2*M*M-6*(j*j+h*h))*M*M-den*(k*k+l*l);
                I R0=I(m)*M*M+I(2)*x*M*T+I(b)*R;
                I lo=val-e0+min<I>(0,B0)*(dp*dp+dr*dr)+min<I>(0,D0)*(du*du+dv*dv);
                if(lo<=0 || den*lo<=max<I>(0,num)*max<I>(0,R0))return false;
            }
        }
        return true;
    }
};
mask arc(Z x,Z y){
    if(!x&&!y)return 0;
    int a=0;
    if(y<0){x=-x;y=-y;a+=32;}
    if(x<0){Z t=x;x=y;y=-t;a+=16;}
    if(y>x){Z t=x;x=y;y=x-t;a+=8;}
    if(x==0)abort();
    int n=int(8*y/x);
    int k=(a+n+49)%64;
    mask m=(mask(1)<<((8*y)%x?31:30))-1;
    return (m<<k)|(m>>(63-k)>>1);
}
struct Hpoly{
    C a,b,c,d,e,f,g;
    Hpoly(Poly p){
        a=p(2,0);b=p(2,1)-2LL*p(1,0);
        c=p(1,0);d=p(1,1);e=p(0,1);
        f=p(3,0);g=p(3,1)-3LL*p(2,0);
    }
    mask signs(const Box &B)const{
        Z t=B.x[0],rt=B.r[0];
        mask v0=~mask(0);
        for(int i=0;i<3;i++){
            Z T=i==0?t-rt:i==1?t+rt:t;
            Z R=i==2?t*t-rt*rt:T*T;
            C K=M*M*a+M*T*b,J=M*M*c+M*T*d+R*e,W=M*M*f+M*T*g;
            C Z0=M*K+J*C(B.x[1],B.x[2])+W*C(B.x[3],B.x[4]);
            Z dx=ab(J.real())*B.r[1]+ab(J.imag())*B.r[2]+ab(W.real())*B.r[3]+ab(W.imag())*B.r[4];
            Z dy=ab(J.real())*B.r[2]+ab(J.imag())*B.r[1]+ab(W.real())*B.r[4]+ab(W.imag())*B.r[3];
            for(Z s:{-1,1}) for(Z u:{-1,1})
                v0&=arc(Z0.real()+s*dx,Z0.imag()+u*dy);
            if(!v0)return 0;
        }
        return v0;
    }
};

struct Edge{
    int l,r;
    vector<Wpoly> w;
    vector<Hpoly> h;
    Edge(int j,int k,int q,C a,C b):l(j),r(k){
        for(int i=1;i<6;i++) w.emplace_back(Poly{6,i,q,a,b});
        for(int i=1;i<4;i++) h.emplace_back(Poly{4,i,q,a,b});
    }
    bool W(const Box &B,bool neg)const{
        for(auto &p:w)if(!(neg?p.check<true>(B):p.check<false>(B)))return false;
        return true;
    }
    mask H(const Box &B,mask m)const{
        for(auto &p:h){m&=p.signs(B);if(!m)break;}
        return m;
    }
};
struct Grid{
    int q;
    vector<C> a;
    vector<Wpoly> w;
    vector<Hpoly> h;
    vector<Edge> edges;
    Grid(int s,int lo,int hi,int base,int top):q(s){
        for(int x=hi;x>=lo;x--)
          for(int y=base;y<=top;y++){
            int j=a.size();a.emplace_back(x,y);
            w.emplace_back(Poly{6,0,q,a[j],a[j]});
            h.emplace_back(Poly{4,0,q,a[j],a[j]});
            if(y>base)edges.emplace_back(j-1,j,q,a[j-1],a[j]);
            if(x<hi)edges.emplace_back(j-(top-base+1),j,q,a[j-(top-base+1)],a[j]);
          }
    }
    bool check(const Box &B)const{
        int n=a.size();
        vector<int> par(n);
        auto find=[&](int i){while(i!=par[i]){par[i]=par[par[i]];i=par[i];}return i;};
        vector<unsigned char> neg(n),ext(n);
        vector<mask> sign(n),reach(n),acc(n);
        for(int i=0;i<n;i++){
            par[i]=i;
            neg[i]=w[i].check<true>(B);
            ext[i]=2*M*q*a[i].real()+(B.x[0]-B.r[0])*norm(a[i])>0||(!a[i].real()&&a[i].imag());
            if(neg[i]&&ext[i])acc[i]=reach[i]=sign[i]=h[i].signs(B);
        }
        mask good=0;
        for(auto &e:edges)if(neg[e.l]&&neg[e.r]){
            int x=find(e.l),y=find(e.r);
            if(x!=y&&e.W(B,true)){
                par[y]=x;acc[x]|=acc[y];good|=acc[x]&(acc[x]>>32);
                if(mask(uint32_t(good))==0xffffffff)return true;
            }
        }
        vector<unsigned char> pos(n);
        for(int i=0;i<n;i++)pos[i]=!neg[i]&&w[i].check<false>(B);
        for(auto &e:edges)if(pos[e.l]&&pos[e.r]&&!(ext[e.l]&&ext[e.r])&&e.W(B,false)){
            int x=find(e.l),y=find(e.r);
            par[y]=x;ext[x]|=ext[y];
        }
        for(int i=0;i<n;i++){
            if(pos[i])ext[i]|=ext[find(i)];
            if((!neg[i]&&ext[i])||!ext[i])sign[i]=h[i].signs(B);
            if(ext[i])reach[i]=sign[i];
        }
        struct Jump{int x,y;mask m;};
        vector<Jump>jumps;
        for(auto &e:edges)if(!ext[e.l]||!ext[e.r]){
            mask m=sign[e.l]&sign[e.r];
            if(m&&(m=e.H(B,m)))jumps.push_back({e.l,e.r,m});
        }
        bool more=true;
        while(more){
            more=false;
            for(auto e:jumps){
                mask d=e.m&(reach[e.x]^reach[e.y]);
                if(d){reach[e.x]|=d;reach[e.y]|=d;more=true;}
            }
        }
        for(int i=0;i<n;i++)if(neg[i]){
            int j=find(i);
            acc[j]|=reach[i];
            good|=acc[j]&(acc[j]>>32);
        }
        return mask(uint32_t(good))==0xffffffff;
    }
};
Grid g0(2,-1,3,-3,4),g1(4,-2,7,-6,9),g2(8,-5,15,-14,19);
long long total=0,counts[4]={},death=0;
void dfs(Box B,int depth=0){
    total++;
    if(!B.possible()){counts[0]++;return;}
    if(depth>=14&&g0.check(B)){counts[1]++;return;}
    if(depth>=22&&g1.check(B)){counts[2]++;return;}
    if(depth>=32&&g2.check(B)){counts[3]++;return;}
    int j=0;
    Z S=0;
    for(int k=0;k<5;k++){
        Z n=B.r[k]*((k==1||k==2)?2:k==0?4:6);
        if(B.r[k]>1&&n>S){j=k;S=n;}
    }
    if(!S){
        if(++death<=10){
            cerr<<"fail ";for(auto x:B.x)cerr<<double(x)/M<<" ";cerr<<"\n";
        }
        return;
    }
    B.r[j]/=2;
    B.x[j]-=B.r[j];
    dfs(B,depth+1);
    B.x[j]+=2*B.r[j];dfs(B,depth+1);
}
int main(){
#ifdef QUADRATIC
    dfs({{M/2,M,M,0,0},{M/2,M,M,0,0}},9);
#else
    dfs({{M/2,0,M,M/2,0},{M/2,2*M,M,M/2,M}});
#endif
    cerr<<"tested "<<total<<" failed "<<death;
    for(auto x:counts)cerr<<" "<<x;
    cerr<<"\n";
    return death!=0;
}

