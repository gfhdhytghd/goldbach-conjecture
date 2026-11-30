// Search accelerator. Python and Lean recheck accepted tickets independently.
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <vector>
#include <memory>
using namespace std;
static int ceiling=30010;
constexpr int D=60000, K=120000, EXTRA=1<<23;
struct Box { int l,h; };
struct Cell { int h0,h,l,r; };
struct Profiles {
  int mesh,t;
  bool far,cgl;
  vector<Cell> cells;
  vector<int> bonus;
  vector<vector<int>> rows;
  vector<vector<int>> triples;
  map<vector<int>,bool> cache, simpleCache;
  vector<vector<pair<int,vector<int>>>> laws;
  int bound(int m,Cell c) const {
    int best=0;
    for(int k=1;k<=(far?8:12);++k) {
      int p=k*m, cap=K/(2*k);
      if (best>=cap) break;
      if (!c.l) {if(2*p>c.h+2*c.r)best=cap; continue;}
      auto edge=[&](int a,int b,int d){
        int r=b<0?c.l:c.r;
        return int(int64_t(K)*(a*r+b)/(int64_t(d)*k*r));
      };
      int v=max(min(cap,edge(1,p-c.h,2)),min(cap,edge(1,2*p-c.h,6)));
      int kap=far?min(max(0,c.h-26740),33275-ceiling):0;
      v=max(v,min({edge(1,-kap,2),edge(5,2*p-5*kap,20),edge(5,8*p-5*c.h,20)}));
      if(cgl && 3*p>2*c.h)
        v=max(v,min({cap,edge(2,2*p-c.h,8),edge(5,8*p-5*c.h,20)}));
      for(int j=1;v<cap && j<=8;++j)
        v=max(v,min({cap,edge(1,2*j*p-c.h,8*j),edge(1,j*(2*p-c.h),4*j)}));
      for(int j=1;j<=3 && v<cap;++j){
        int branch=min({edge(0,3*p,10),edge(1,-kap,2),edge(2,2*p-c.h-kap,8),
                        edge(j+1,j*(2*p-c.h)-kap,6*j),
                        edge(4*j+3,4*j*p-2*c.h-(4*j+1)*kap,24*j)});
        if(6*p<=5*c.h)branch=min(branch,edge(5,8*p-5*c.h,20));
        v=max(v,branch);
      }
      best=max(best,v);
    }
    return best;
  }
  Profiles(int s,bool f,bool cg,int m,int hs,int rs):mesh(m),t(D-s+(f?8:2)),far(f),cgl(cg) {
    for(int a=t;;a+=hs){
      int b=f?min(a+hs,ceiling):t;
      for(int r=0;r<b;r+=rs) cells.push_back({a,b,r,min(r+rs,b)});
      if(!f || b==ceiling)break;
    }
    // Test the lower height, difficult middle cardinalities and extreme heights early.
    stable_sort(cells.begin(),cells.end(),[&](Cell a,Cell b){
      auto rank=[&](Cell x){return (x.h0==t||x.h==ceiling?0:1)*100000+abs(x.l-2*x.h/3);};
      return rank(a)<rank(b);});
    for(auto c:cells)bonus.push_back(min(K+1,K*(c.h0-t)/(2*c.r)));
    int cap=(far?ceiling:t)/mesh+1;
    for(int i=0;i<=cap;++i){
      vector<int> row; row.reserve(cells.size());
      for(auto c:cells) row.push_back(bound(i*mesh,c));
      rows.push_back(move(row));
    }
    int L=D/mesh+1;
    triples=vector<vector<int>>(L/3+2,vector<int>(L+1,L+1));
    for(int i=0;i<=L/3;++i) {
      int threshold=cap+1;
      for(int j=i;j<=(L-i)/2+1;++j){
        while(threshold>j && simple({i,j,threshold-1}))--threshold;
        triples[i][j]=max(j,threshold<=cap?threshold:L+1);
      }
    }
    laws.resize(8);
    for(int n=3;n<=7;++n){
      vector<int> singles; for(int i=0;i<n;++i)singles.push_back(1<<i);
      laws[n].push_back({1,singles});
      if(n>5)continue;
      int full=(1<<n)-1;
      for(int g=1;g<full;++g){
        int pop=__builtin_popcount((unsigned)g);
        if(pop<2||pop>n-2)continue;
        vector<int> masks={g}; for(int b:singles)if(!(g&b))masks.push_back(b);
        laws[n].push_back({1,masks});
      }
      if(n==5)for(int b:singles)for(int p=1;p<full;++p)
        if(!(p&b)&&__builtin_popcount((unsigned)p)==2 && p<(full^b^p))
          laws[n].push_back({1,{b,p,full^b^p}});
      for(int g=1;g<=full;++g)if(__builtin_popcount((unsigned)g)==3){
        vector<int> masks;
        for(int b:singles)if(g&b)masks.push_back(g^b);else{masks.push_back(b);masks.push_back(b);}
        laws[n].push_back({2,masks});
      }
    }
  }
  const vector<int>& at(int i) const {return rows[min(i,(int)rows.size()-1)];}
  bool simple(array<int,3> v) const {
    const auto &a=at(v[0]),&b=at(v[1]),&c=at(v[2]);
    for(size_t x=0;x<a.size();++x)if(a[x]+b[x]+c[x]+bonus[x]<=K)return false;
    return true;
  }
  bool three(int a,int b,int c) const {
    array<int,3> v={max(0,a)/mesh,max(0,b)/mesh,max(0,c)/mesh};sort(v.begin(),v.end());
    return v[0]<int(triples.size()) && v[1]<int(triples[0].size()) && v[2]>=triples[v[0]][v[1]];
  }
  bool multi(vector<int> v) {
    int n=v.size();
    if(n<4||n>7)return false;
    // A fixed coarser mesh for multivariate keys keeps the search cache bounded.
    if(far){
      vector<int> fine;
      for(int x:v)fine.push_back(max(0,x)/mesh);
      sort(fine.begin(),fine.end());
      auto it=simpleCache.find(fine);
      if(it!=simpleCache.end()){if(it->second)return true;}
      else{
        array<const int*,7> ps;
        for(int i=0;i<n;++i)ps[i]=at(fine[i]).data();
        bool hit=fine[n-3]>0;
        for(int x=0;hit && x<int(cells.size());++x){
          int val=bonus[x];
          for(int i=0;i<n;++i)val+=ps[i][x];
          hit=val>K;
        }
        if(simpleCache.size()>200000)simpleCache.clear();
        simpleCache.emplace(fine,hit);
        if(hit)return true;
      }
    }
    const int jump=4;
    for(int &x:v)x=jump*(max(0,x)/(jump*mesh));
    sort(v.begin(),v.end());if(v[n-3]==0)return false;
    auto it=cache.find(v);if(it!=cache.end())return it->second;
    vector<int> lens(1<<n);
    for(int i=1;i<(1<<n);++i)lens[i]=lens[i&(i-1)]+v[__builtin_ctz((unsigned)i)];
    vector<int> remaining(cells.size());
    for(int i=0;i<int(cells.size());++i)remaining[i]=i;
    for(auto &[den,masks]:laws[n]){
      array<const int*,8> ps;
      for(int i=0;i<int(masks.size());++i)ps[i]=at(lens[masks[i]]).data();
      int keep=0;
      for(int x:remaining){
        int sum=den*(bonus[x]-K);
        for(int i=0;i<int(masks.size());++i)sum+=ps[i][x];
        if(sum<=0)remaining[keep++]=x;
      }
      remaining.resize(keep);
      if(!keep)return cache[v]=true;
    }
    return cache[v]=false;
  }
};
static unique_ptr<Profiles> narrow,hybrid;
static int s,t,z,gammaEnd;
bool small(int u){return u<4*s-2*D && 11*u<min(20*s-9*D,72*s-37*D);}
bool mixed(Box a,Box b,int l){return b.l>t || (3*b.l>2*t && (4*a.h+b.h<4*s ||5*a.h<6*s-D ||12*a.h+b.h+4*l<12*s));}
bool basic(Box m,Box n,int l){
  return (max(m.h-n.l,n.h-m.l)<2*s-D && small(l)) ||
    ((max(m.l,n.l)>t || (20*t<9*D && 7*l<7*D-12*t)) && mixed(m,n,l)&&mixed(n,m,l)) ||
    narrow->three(m.l,n.l,D-m.h-n.h);
}
bool wide(int lo,int hi){return 26700<=t+2 && t+2<=27060 && 10800<lo && 3*hi+5*(t+2)<3*D;}
bool nearPass(Box m,Box n,int l){
 int diff=max(m.h-n.l,n.h-m.l);
 return (diff<2*s-D && l<gammaEnd) || (diff<8400 && wide(D-m.h-n.h,l)) || basic(m,n,l);
}
extern "C" int init(int S,int Z,int cg,int mesh,int hs,int rs,int B){
 ceiling=B+10; s=S;t=D-S;z=Z;narrow=make_unique<Profiles>(s,false,cg,60,120,120);
 hybrid=make_unique<Profiles>(s,true,cg,mesh,hs,rs);
 int start=60*((min({4*s-2*D,(20*s-9*D)/11,(72*s-37*D)/11})-1)/60);
 for(gammaEnd=start;gammaEnd<D/2;gammaEnd+=60)for(int m=(2*t-gammaEnd-60)/2;m<=(D-gammaEnd)/2;m+=60)
   if(!basic({m,m+60},{D-m-120-gammaEnd,D-m-gammaEnd},gammaEnd+60))return gammaEnd;
 return gammaEnd;
}
bool fourth(int m,int n){return 6*max(m,t)+3*max(2*n,t)+4*t<6*D;}
extern "C" int findtag(int n,const int* coords,int top,int mode){
  int sz=1<<n,full=2*sz-1, f=0; Box v[128]={};vector<int> lengths;
  for(int i=1;i<sz;++i){int j=__builtin_ctz((unsigned)i);Box a=v[i&(i-1)];v[i]={a.l+coords[2*j],a.h+coords[2*j+1]};}
  for(int i=0;i<sz;++i)v[full-i]={D-v[i].h,D-v[i].l};
  for(int i=1;i<sz;++i)if(t<v[i].l&&v[i].h<s){f=i;break;}
  for(int i=0;i<n;++i)lengths.push_back(coords[2*i]);lengths.push_back(max(0,v[sz].l));
  int radix=mode==2?2*sz:(mode==1?32:16);
  int base=mode==2?0:(mode==1?16384:0);
  int hy=mode==2?EXTRA:(mode==1?175000:10000);
  if(f){
    for(int i=2;i<full;++i)for(int j=((full^i)&((1<< (32-__builtin_clz((unsigned)i)))-1));j;j=(j-1)&(full^i)){
      if(j>=i || i+j>=full)continue;
      if(nearPass(v[i],v[j],v[full-i-j].h))return base+f+radix*i+radix*radix*j;
    }
    if(n<=4 && narrow->multi(lengths))return base+f+2*radix+radix*radix;
  }
  if(mode==0){
    if(f){
      int g=v[sz-1].h<s?0:-1;
      for(int i=1;g<0&&i<sz-1;++i)if(fourth(v[i].h,v[sz-1-i].h))g=i;
      if(g>=0)for(int i=1;i<sz;++i)if(t<v[i].l&&v[i].h<s){
        bool ok=true;
        for(int j=0;j<4;++j){int hi=((j+1)*top+3)/4;ok &=nearPass(v[i],{D-v[i].h-hi,D-v[i].l-j*top/4},hi);}
        if(ok)return 4096+16*g+i;
      }
    }
    bool stop=top<2*s-D && v[sz-1].h<s;
    if(f||stop)for(int i=0;i<n;++i){
      auto b=v[1<<i];int g=v[(sz-1)^(1<<i)].h;
      if(fourth(t,b.h) && ((top<2*s-D && b.h<gammaEnd && 2*g+b.h<2*s)||
          (wide(b.l,b.h)&&top<8400&&2*g+b.h<D+8400)))return 8192+16*i+(stop?0:f);
    }
  }
  for(int i=2;i<full;++i)for(int j=(full^i)&((1<<(32-__builtin_clz((unsigned)i)))-1);j;j=(j-1)&(full^i)){
    int k=full-i-j;if(j>=i||j<k||!k)continue;
    if(hybrid->three(v[i].l,v[j].l,v[k].l))return hy+(mode==2?128:64)*i+j;
  }
  return hybrid->multi(lengths)?hy:0;
}
extern "C" int baseline(int a,int b,int c){return narrow->three(a,b,c);}
extern "C" int coupled(int n,const int* parts){return narrow->multi(vector<int>(parts,parts+n));}
