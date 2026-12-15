// Independent segmented Euler sieve with direct unsigned 128-bit remainders.
// Requires a C++17 compiler with __int128. No group or factorization library.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <string>
#include <numeric>
#include <thread>
#include <vector>
#include <utility>
using U=std::uint64_t;
using W=unsigned __int128;
struct Answer {
    U count=0, sumphi=0;
    std::vector<std::pair<U,U>> hits;
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    U n=std::stoull(argv[1]),low=std::stoull(argv[2]),high=std::stoull(argv[3]);
    unsigned nt=std::stoul(argv[4]);
    if(!n||n>1000000||!low||low>high||high>250000000000ULL||!nt||nt>16)return 2;
    U fn=0;
    for(U i=1;i<=n;++i) fn+=std::gcd(i,n)==1;
    // Generate trial primes by division against all earlier relevant primes.
    std::vector<U> primes;
    for(U c=2;c*c<=high;++c){
        bool good=true;
        for(U p:primes){
            if(p*p>c)break;
            if(c%p==0){good=false;break;}
        }
        if(good)primes.push_back(c);
    }
    const U width=1ULL<<17;
    std::atomic<U> start{low};
    std::vector<Answer> blocks(nt);
    std::vector<std::thread> threads;
    for(unsigned i=0;i<nt;++i)threads.emplace_back([&,i](){
        Answer a;
        std::vector<U> rest(width),phi(width);
        while(true){
            U first=start.fetch_add(width,std::memory_order_relaxed);
            if(first>high)break;
            U len=std::min(width,high-first+1);
            for(U j=0;j<len;++j) rest[j]=phi[j]=first+j;
            for(U p:primes){
                U next=((first-1)/p+1)*p-first;
                for(U j=next;j<len;j+=p){
                    phi[j]-=phi[j]/p;
                    U v=rest[j]/p;
                    while(v%p==0)v/=p;
                    rest[j]=v;
                }
            }
            for(U j=0;j<len;++j){
                U f=phi[j],v=rest[j];
                if(v!=1)f-=f/v;
                a.sumphi+=f;
                if((W(f)*f+W(fn)*fn)%(first+j+n)==0)
                    a.hits.emplace_back(first+j,f);
            }
            a.count+=len;
        }
        blocks[i]=std::move(a);
    });
    for(auto&t:threads)t.join();
    Answer total;
    for(auto& a:blocks){
        total.sumphi+=a.sumphi;total.count+=a.count;
        total.hits.insert(total.hits.end(),a.hits.begin(),a.hits.end());
    }
    if(total.count!=high-low+1)return 3;
    std::sort(total.hits.begin(),total.hits.end());
    for(auto [m,f]:total.hits)
        std::cout<<"witness "<<m<<" "<<f<<"\n";
    std::cout<<"complete "<<n<<" "<<low<<" "<<high<<" "<<fn<<" "<<total.count<<" "<<total.sumphi<<" "<<total.hits.size()<<"\n";
}
