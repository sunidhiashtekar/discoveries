// Nondecreasing prime factors, repetitions allowed. Every node of the factor tree
// is an input. Split across workers at the first prefix >= 64.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <thread>
#include <vector>
#include <utility>
using U = std::uint64_t;
using W = unsigned __int128;
U n,cap,fn,cut;
std::vector<unsigned> primes;
struct Node { U m,h; unsigned last; };
struct Result {
    U count=0;
    U sum=0;
    std::vector<std::pair<U,U>> hits;
    void check(U m,U phi){
        ++count;
        sum+=m; // unsigned fingerprint modulo 2^64
        U d=m+n;
        W y=W(phi)*phi+fn*fn;
        // At the permitted bounds y < 2^77 and d < 2^39. The high
        // part is below 2^53 and the reconstructed residue is below 2^63.
        U top = U(y >> 24);
        U short_y = ((top%d)<<24) | (U(y)&0xffffffu);
        if(short_y%d==0){
            if (y%d) std::abort();
            hits.emplace_back(m,phi);
        }
    }
};
std::vector<Node> jobs;
void visit(U m, U h, unsigned last, Result &r, bool setup){
    const U high=cap/m;
    unsigned k=last;
    if (m>1) {
        U q=primes[k++];
        if(q<=high) r.check(m*q,h*q);
    }
    for(unsigned i=k;i<primes.size() && primes[i]<=high;++i){
        U q=primes[i];
        r.check(m*q,h*(q-1));
    }
    for(unsigned i=last;i<primes.size();++i){
        U q=primes[i];
        if(q*q>high)break;
        U child=m*q;
        U f=h*((m!=1 && i==last)?q:q-1);
        if(setup && child>=64) jobs.push_back({child,f,i});
        else visit(child,f,i,r,setup);
    }
}
U totient(U x){
    U v=x;
    for(U i=2;i<=x/i;++i) if(x%i==0){
        v-=v/i;
        do{x/=i;}while(x%i==0);
    }
    return x>1?v-v/x:v;
}
int main(int argc,char **argv){
    if(argc!=5)return 2;
    n=std::stoull(argv[1]);cap=std::stoull(argv[2]);
    cut=std::stoull(argv[3]);unsigned nt=std::stoul(argv[4]);
    if(!n||n>1000000||!cap||cap>250000000000ULL||cut<2||cut>1000000||!nt||nt>16) return 2;
    fn=totient(n);
    std::vector<bool> marked(cut+1);
    for(U i=2;i<=cut;++i)if(!marked[i]){
        primes.push_back(i);
        for(U j=i*i;j<=cut;j+=i)marked[j]=true;
    }
    Result root;
    root.check(1,1);
    visit(1,1,0,root,true);
    std::sort(jobs.begin(),jobs.end(),[](Node a, Node b){return a.m<b.m;});
    std::cout<<"split "<<jobs.size()<<" tasks, "<<root.count<<" prefix values"<<std::endl;
    std::atomic<size_t> step{0};
    std::vector<Result> results(nt);
    std::vector<std::thread> pool;
    for(unsigned i=0;i<nt;++i)pool.emplace_back([&,i](){
        Result r;
        while(true){
            size_t lo=step.fetch_add(1,std::memory_order_relaxed);
            if(lo>=jobs.size())break;
            auto a=jobs[lo];visit(a.m,a.h,a.last,r,false);
        }
        results[i]=std::move(r);
    });
    for(auto &t:pool)t.join();
    for(auto &r:results){
        root.count+=r.count;root.sum+=r.sum;
        root.hits.insert(root.hits.end(),r.hits.begin(),r.hits.end());
    }
    std::sort(root.hits.begin(),root.hits.end());
    for(auto [m,f]:root.hits){
        if(totient(m)!=f)std::abort();
        std::cout<<"witness "<<m<<" "<<f<<"\n";
    }
    std::cout<<"complete "<<n<<" "<<cap<<" "<<cut<<" "<<root.count<<" "<<root.sum<<" "<<root.hits.size()<<std::endl;
}
