// Independent counting sieve. Prime sums and input sums are reported mod 2^64.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=std::uint64_t;
using W=unsigned __int128;
struct Stats { U count,sum; };
Stats all(U x){return {x,U(W(x)*(x+1)/2)};}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    const U cap=std::stoull(argv[1]),y=std::stoull(argv[2]);
    if(cap<4||cap>250000000000ULL||y<2||y>1000000||y*y<cap)return 2;
    U r=std::sqrt(double(cap));
    while(r*r>cap)--r;
    while((r+1)*(r+1)<=cap)++r;
    std::vector<Stats> a(2*r+1);
    std::vector<U> ordered;
    auto at=[&](U v)->Stats&{return a[v<=r?v:r+cap/v];};
    for(U i=1;i<=r && cap/i>r;++i)ordered.push_back(cap/i);
    for(U i=r;i>0;--i)ordered.push_back(i);
    for(U v:ordered)at(v)={v-1,all(v).sum-1};
    for(U p=2;p<=r;++p){
        auto before=at(p-1);
        if(at(p).count==before.count)continue;
        for(U v:ordered){
            if(v<p*p)break;
            auto d=at(v/p);
            auto &s=at(v);
            s.count-=d.count-before.count;
            s.sum-=p*(d.sum-before.sum);
        }
    }
    std::vector<bool> composite(y+1);
    Stats base{0,0};
    for(U p=2;p<=y;++p)if(!composite[p]){
        base.count++;base.sum+=p;
        for(U j=p*p;j<=y;j+=p)composite[j]=true;
        if(p<=r && (at(p).count!=base.count||at(p).sum!=base.sum))return 3;
    }
    Stats big{0,0},total=all(cap);
    for(U t=1;t<=cap/(y+1);++t){
        auto c=at(cap/t);
        big.count+=c.count-base.count;
        big.sum+=t*(c.sum-base.sum);
    }
    std::cout<<"primes "<<at(cap).count<<" "<<at(cap).sum<<"\n";
    std::cout<<"large "<<big.count<<" "<<big.sum<<"\n";
    std::cout<<"smooth "<<total.count-big.count<<" "<<total.sum-big.sum<<"\n";
    std::cout<<"all "<<total.count<<" "<<total.sum<<"\n";
}
