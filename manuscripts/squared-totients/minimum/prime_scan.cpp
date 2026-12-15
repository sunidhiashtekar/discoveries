// Direct disjoint enumeration of m with a prime divisor above the cutoff.
// Compile with -O3 -std=c++17 -pthread. No external arithmetic library.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <thread>
#include <utility>
#include <vector>
using U=std::uint64_t;
struct Result{
    U primes=0, count=0, sum=0;
    std::vector<std::pair<U,U>> hits;
};
int main(int argc,char** argv) {
    if(argc!=5)return 2;
    U n=std::stoull(argv[1]), cap=std::stoull(argv[2]), cut=std::stoull(argv[3]);
    unsigned threads=std::stoul(argv[4]);
    if(!n||n>1000000||cap<4||cap>250000000000ULL||cut<2||
        cut>1000000||cut*cut<cap||!threads||threads>16)return 2;
    // t <= cap/(cut+1) < cut. Precompute Euler's product on this range and n.
    U limit=std::max(n,cut);
    std::vector<unsigned> phi(limit+1),primes;
    std::iota(phi.begin(),phi.end(),0u);
    for(U p=2;p<=limit;++p)if(phi[p]==p) {
        if(p>2 && p*p<=cap)primes.push_back(p);
        for(U j=p;j<=limit;j+=p)phi[j]-=phi[j]/p;
    }
    U fn2=U(phi[n])*phi[n];
    // Short early segments share the many small-q rows among workers.
    std::vector<std::pair<U,U>> blocks;
    for(U first=(cut+1)|1;first<=cap;){
        U size=std::clamp<U>(first/1024,512,1<<20);
        U len=std::min(size,(cap-first)/2+1);
        blocks.emplace_back(first,len);
        first+=2*len;
    }
    std::atomic<size_t> cursor{0};
    std::vector<Result> answers(threads);
    std::vector<std::thread> workers;
    for(unsigned i=0;i<threads;++i)workers.emplace_back([&,i](){
        Result r;
        std::vector<unsigned char> sieve;
        for(;;){
            size_t k=cursor.fetch_add(1,std::memory_order_relaxed);
            if(k>=blocks.size())break;
            auto [low,len]=blocks[k];
            sieve.assign(len,1);
            for(U p:primes){
                if(p*p>low+2*(len-1))break;
                U first=std::max(p*p,((low+p-1)/p)*p);
                if(!(first&1))first+=p;
                for(U j=(first-low)/2;j<len;j+=p)sieve[j]=0;
            }
            for(U j=0;j<len;++j)if(sieve[j]){
                U q=low+2*j;
                ++r.primes;
                U bound=cap/q;
                r.count+=bound;
                for(U t=1;t<=bound;++t){
                    U m=t*q, d=m+n, h=U(phi[t])*(q-1);
                    r.sum+=m;
                    // h < 2^38. Write h = 2^19 A + B before squaring.
                    // Both A*h and B*h fit in 57 bits. Also d < 2^39.
                    U residue=((((h>>19)*h)%d)<<19) + (h&524287)*h + fn2;
                    if(residue%d==0){
                        if(((unsigned __int128)h*h+fn2)%d)std::abort();
                        r.hits.emplace_back(m,h);
                    }
                }
            }
        }
        answers[i]=std::move(r);
    });
    for(auto &w:workers)w.join();
    Result total;
    for(auto&a:answers){
        total.count+=a.count;total.sum+=a.sum;total.primes+=a.primes;
        total.hits.insert(total.hits.end(),a.hits.begin(),a.hits.end());
    }
    std::sort(total.hits.begin(),total.hits.end());
    for(auto [m,h]:total.hits)std::cout<<"witness "<<m<<" "<<h<<"\n";
    std::cout<<"complete "<<n<<" "<<cap<<" "<<cut<<" "<<total.primes<<" "<<total.count<<" "<<total.sum<<" "<<total.hits.size()<<"\n";
}
