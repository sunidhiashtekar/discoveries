#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using U=uint64_t;
using W=unsigned __int128;

U trial_phi(U k) {
    U value=k;
    for(U p=2;p<=k/p;++p) {
        if(k%p)continue;
        value-=value/p;
        do {k/=p;} while(k%p==0);
    }
    return k>1?value-value/k:value;
}
struct Check {
    const U n, B, f;
    std::vector<U> primes;
    U examined=0;
    bool good(U m,U g) {
        ++examined;
        if((W(g)*g+W(f)*f)%(n+m)!=0)return false;
        if(trial_phi(m)!=g)std::abort();
        std::cout<<"witness "<<n<<" "<<m<<std::endl;
        return true;
    }
    // Largest permitted prime goes first. Powers are complete before recursion.
    bool small(U m,U g,size_t count) {
        if(good(m,g))return true;
        while(count>0) {
            const U q=primes[--count];
            if(q>B/m)continue;
            U k=m*q,h=g*(q-1);
            for(;;) {
                if(small(k,h,count))return true;
                if(k>B/q)break;
                k*=q;h*=q;
            }
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    const U n=std::stoull(argv[1]),cut=std::stoull(argv[2]),B=n*n;
    Check c{n,B,trial_phi(n),{},0};
    // Smallest-prime-factor sieve, with phi given by the recursion for p*t.
    const U M=std::max(n,B/(cut+1));
    std::vector<uint32_t> spf(M+1),phi(M+1);
    phi[1]=1;
    for(U p=2;p<=M;++p){
        if(!spf[p]){
            spf[p]=p;
            if(p<=n)c.primes.push_back(p);
            if(p<=M/p)for(U j=p*p;j<=M;j+=p)if(!spf[j])spf[j]=p;
        }
        U q=spf[p],t=p/q;
        phi[p]=phi[t]*(t%q==0?q:q-1);
    }
    const size_t small_count=std::upper_bound(c.primes.begin(),c.primes.end(),cut)-c.primes.begin();
    if(c.small(1,1,small_count))return 0;
    std::cout<<"small class checked "<<c.examined<<std::endl;
    // Here all represented numbers have a prime divisor in (cut,n].
    for(size_t i=small_count;i<c.primes.size();++i){
        const U q=c.primes[i],end=B/q;
        for(U t=1;t<=end;++t){
            // Test ordinary and repeated prime powers separately to avoid
            // a varying modulus in the hot loop.
            if((W(phi[t])*(q-1)*phi[t]*(q-1)+W(c.f)*c.f)%(t*q+n)==0 && t%q!=0){
                if(!c.good(t*q,U(phi[t])*(q-1)))std::abort();
                return 0;
            }
        }
        for(U t=q;t<=end;t+=q)if(c.good(t*q,U(phi[t])*q))return 0;
        if(i%5000==0)std::cout<<"through "<<q<<std::endl;
    }
    std::cout<<"complete for largest prime <= "<<n<<std::endl;
}
