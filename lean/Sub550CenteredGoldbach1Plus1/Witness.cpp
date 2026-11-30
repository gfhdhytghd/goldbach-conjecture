// Construct small certificates by interpolating the same affine limbs at both ends.
// The generator can fail to find a proof. All returned proofs have separate checkers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <vector>
#include <map>
using namespace std;
namespace {
using I=int64_t;
constexpr I Q=2794176000LL;
struct Rule {int k,m;};
struct Span {int a,b,l,r;};
struct Choice { vector<int> masks; int den;};
int tau,hs,rs,far,cgl,n,lastH,lastR;
vector<int> factors, words;
vector<Choice> choices;
struct Pick { int rule; array<I,4> v; };
map<array<int,5>,array<Pick,2>> memo;
I bound(int k,int m,int length,int h,int r,int top) {
 const I p=k*length;
 auto f=[&](I num,int den){return num*(Q/(den*k));};
 if(m==0)return 0;
 I cap=f(r,2);
 if(m==1)return min(cap,f(r+p-h,2));
 if(m==2)return min(cap,f(r+2*p-h,6));
 if(m==3){
   int kap=far?(top>30005?3265:max(0,h-26740)):0;
   return min({f(r-kap,2),f(5*r+2*p-5*kap,20),f(5*r+8*p-5*h,20)});
 }
 if(m==4)return min({cap,f(2*r+2*p-h,8),f(5*r+8*p-5*h,20)});
 if(m>=13){
   int j=m-12,kap=far?(top>30005?3265:max(0,h-26740)):0;
   I branch=min({f(3*p,10),f(r-kap,2),f(2*r+2*p-h-kap,8),
        f((j+1)*r+j*(2*p-h)-kap,6*j),f((4*j+3)*r+4*j*p-2*h-(4*j+1)*kap,24*j)});
   return 6*p>5*top?branch:min(branch,f(5*r+8*p-5*h,20));
 }
 int j=m-4;
 return min({cap,f(r+2*j*p-h,8*j),f(r+j*(2*p-h),4*j)});
}
array<Pick,2> picks(int length,Span w){
 array<int,5> key={length,w.a,w.b,w.l,w.r};
 auto it=memo.find(key); if(it!=memo.end())return it->second;
 array<Pick,2> out={}; array<double,2> best={0,0};
 int midH=(w.a+w.b)/2,midR=(w.l+w.r+1)/2;
 for(int k=1;k<=(far?8:12);++k){
   if(best[0]>=double(Q)/(2*k) && best[1]>=double(Q)*midR/(2*k))break;
   for(int method=1;method<=15;++method){
     if(method==4 && (!cgl || 3*k*length<=2*w.b))continue;
     if(method>1 && k*length>=w.b)break; // MV saturates the common cap.
     I left=bound(k,method,length,w.b,w.l,w.b);
     I right=bound(k,method,length,w.b,w.r,w.b);
     double score=w.l?min(double(left)/w.l,double(right)/max(w.r,1)):(left<0?-1:double(right)/max(w.r,1));
     double mid=bound(k,method,length,midH,midR,w.b);
     if(score<=best[0] && mid<=best[1])continue;
     Pick p{(k-1)*16+method,{bound(k,method,length,w.a,w.l,w.b),bound(k,method,length,w.a,w.r,w.b),left,right}};
     if(score>best[0]){best[0]=score;out[0]=p;}
     if(mid>best[1]){best[1]=mid;out[1]=p;}
   }
 }
 if(memo.size()>350000)memo.clear();
 memo.emplace(key,out);
 return out;
}
bool paint(Span w,vector<int> &ticket){
 if(w.l>w.r){ticket={3};return true;}
 for(const auto &law:choices){
   array<array<I,4>,2> totals{};
   array<vector<int>,2> tags;
   for(int mask:law.masks){
     int m=0;for(int i=0;i<n;++i)if(mask&(1<<i))m+=factors[i];
     auto ps=picks(m,w);
     for(int t=0;t<2;++t){
       tags[t].push_back(mask*256+ps[t].rule);
       for(int i=0;i<4;++i)totals[t][i]+=ps[t].v[i];
     }
   }
   for(int t=0;t<2;++t){
     bool pass=true;
     for(int i=0;i<4;++i){
       int h=i<2?w.a:w.b,r=i%2?w.r:w.l;
       I diff=totals[t][i]+law.den*((h-tau)*(Q/2)-r*Q);
       if(r?diff<=0:diff<0)pass=false;
     }
     if(pass){ticket.clear(); ticket.push_back(4);ticket.push_back(law.den);ticket.push_back(tags[t].size());
       ticket.insert(ticket.end(),tags[t].begin(),tags[t].end());return true;}
   }
 }
 return false;
}
bool build(int ha,int hb,int ra,int rb){
 int a=min(lastH,tau+ha*hs),b=min(lastH,tau+hb*hs);
 int l=ra*rs,r=min(b,rb*rs);
 vector<int> ticket;
 if(paint({a,b,l,r},ticket)){words.insert(words.end(),ticket.begin(),ticket.end());return true;}
 // Bisect the longer coordinate. All final edges belong to the search mesh.
 if(rb-ra>1 && (r-l>=b-a || hb-ha<=1)){
   int m=(ra+rb)/2; words.push_back(2);
   return build(ha,hb,ra,m)&&build(ha,hb,m,rb);
 }
 if(hb-ha>1){
   int m=(ha+hb)/2;words.push_back(1);
   return build(ha,m,ra,rb)&&build(m,hb,ra,rb);
 }
 if(rb-ra>1){int m=(ra+rb)/2;words.push_back(2);return build(ha,hb,ra,m)&&build(ha,hb,m,rb);}
 return false;
}
}
extern "C" void witness_init(int S,int F,int CG,int H,int R){
 far=F;cgl=CG;hs=H;rs=R;tau=60000-S+(far?8:2);lastH=far?30010:tau;lastR=(lastH+rs-1)/rs;memo.clear();
}
extern "C" int witness(int N,const int* v){
 n=N;factors.assign(v,v+n);choices.clear();words.clear();
 if(count_if(factors.begin(),factors.end(),[](int p){return p>0;})<3)return -1;
 vector<int> single;for(int i=0;i<n;++i)single.push_back(1<<i);
 int full=(1<<n)-1;
 choices.push_back({single,1});
 if(n==4 || n==5){
   for(int g=1;g<full;++g){
     int pop=__builtin_popcount((unsigned)g);if(pop<2||pop>n-2)continue;
     vector<int> masks={g};for(int bit:single)if(!(bit&g))masks.push_back(bit);
     choices.push_back({masks,1});
   }
   if(n==5)for(int bit:single)for(int p=1;p<full;++p)
     if(!(p&bit)&&__builtin_popcount((unsigned)p)==2&&p<(full^p^bit))choices.push_back({{bit,p,full^p^bit},1});
   for(int g=1;g<=full;++g)if(__builtin_popcount((unsigned)g)==3){
     vector<int> masks;
     for(int bit:single){if(bit&g)masks.push_back(g^bit);else{masks.push_back(bit);masks.push_back(bit);}}
     choices.push_back({masks,2});
   }
 }
 return build(0,(lastH-tau+hs-1)/hs,0,lastR)?int(words.size()):-1;
}
extern "C" void witness_copy(int* dest){copy(words.begin(),words.end(),dest);}
