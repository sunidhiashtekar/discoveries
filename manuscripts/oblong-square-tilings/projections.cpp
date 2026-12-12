#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

// Enumerate the projection of a rectangle tiling. At every interior x, the
// total height of tiles ending there must equal the total starting there.
// For a complete projected solution recover y by filling the lowest hole.
using Mask = std::uint32_t;
using Lengths = std::bitset<256>;
struct Tile { int x, y, w, h; };

class Search {
    int width, height;
    std::vector<int> labels;
    std::vector<Tile> tiles;
    std::array<int,256> ending{};
    std::vector<int> skyline;
    std::uint64_t limit, nodes = 0, projections = 0, lifts = 0;
    bool found = false, stopped = false;
    bool pure;
    int prefixDepth;
    bool collecting=false;
    Mask rightAvailable=0;
    std::vector<std::uint64_t> rightTable;

    bool oppositePossible() const {
        return !prefixDepth || collecting ||
               ((rightTable[rightAvailable>>6] >> (rightAvailable&63))&1);
    }
    void allowSupersets() {
        // Low label bits choose a bit inside a word; high bits choose a word.
        for (int b=0;b<6 && b<(int)labels.size();++b) {
            int step=1<<b;
            std::uint64_t upper=0;
            for (int j=0;j<64;++j) if (j&step) upper|=std::uint64_t(1)<<j;
            for (auto& word:rightTable) word|=(word<<step)&upper;
        }
        for (int b=6;b<(int)labels.size();++b) {
            std::size_t step=std::size_t(1)<<(b-6);
            for (std::size_t base=0;base<rightTable.size();base+=2*step)
                for (std::size_t j=0;j<step;++j)
                    rightTable[base+step+j]|=rightTable[base+j];
        }
    }
    std::uint64_t runIndex = 0;
    int shards, shard;
    int split;
    std::vector<Lengths> lo, hiReversed;

    std::vector<Lengths> lengths(int offset, int count, bool reverse) {
        std::vector<Lengths> ans(1u << count);
        ans[0][reverse ? 255 : 0] = true;
        for (Mask m=1; m<ans.size(); ++m) {
            auto prev=ans[m & (m-1)];
            int k=labels[offset+std::countr_zero(m)];
            ans[m]=reverse ? prev|(prev>>k)|(prev>>(k+1)) :
                             prev|(prev<<k)|(prev<<(k+1));
        }
        return ans;
    }
    bool can(Mask m, int sum) const {
        return sum>=0 && sum<256 && (lo[m & ((1u<<split)-1)] &
                    (hiReversed[m>>split] >> (255-sum))).any();
    }
    int smallCount, cutoff;
    Mask smallMask, largeMask;
    std::unordered_map<std::uint64_t,bool> boundaryCache;
    std::array<int,256> earlyEnds{};
    unsigned earlySteps = 0;

    // Inspect the first cutoff columns. Large labels cannot end inside this
    // window. Relax their identities between events but retain the exact
    // smaller labels. Failure rules out an entire class of initial profiles.
    bool earlyEvent(int from, Mask free) {
        if (++earlySteps>20000) return true;
        int x=from+1;
        while (x<cutoff && !earlyEnds[x]) ++x;
        if (x>=cutoff) return true;
        return earlyStart(x,earlyEnds[x],free,free);
    }
    bool earlyStart(int x,int h,Mask free,Mask options) {
        if (can(largeMask,h) && earlyEvent(x,free)) return true;
        for (Mask m=options;m;m&=m-1) {
            int i=std::countr_zero(m),k=labels[i];
            if (k>h) break;
            for (int e=0;e<2 && k+e<=h;++e) {
                int end=x+k+1-e;
                if (end<cutoff) earlyEnds[end]+=k+e;
                bool success=earlyStart(x,h-k-e,free^(1u<<i),m&(m-1));
                if (end<cutoff) earlyEnds[end]-=k+e;
                if (success) return true;
            }
        }
        return false;
    }
    bool possibleBoundary(Mask selected) {
        Mask small=selected&smallMask, tall=0;
        for (Mask m=small;m;m&=m-1) {
            int i=std::countr_zero(m);
            if (tiles[i].h>labels[i]) tall|=1u<<i;
        }
        std::uint64_t key=small|(std::uint64_t(tall)<<smallCount);
        auto saved=boundaryCache.find(key);
        if (saved!=boundaryCache.end()) return saved->second;
        earlyEnds.fill(0);
        for (Mask m=small;m;m&=m-1) {
            auto t=tiles[std::countr_zero(m)];
            earlyEnds[t.w]+=t.h;
        }
        earlySteps=0;
        bool possible=earlyEvent(0,smallMask^small);
        boundaryCache.emplace(key,possible);
        return possible;
    }
    void lift(Mask remaining) {
        ++lifts;
        if (!remaining) {
            found=std::all_of(skyline.begin(),skyline.end(),[&](int y){return y==height;});
            return;
        }
        int x=std::min_element(skyline.begin(),skyline.end())-skyline.begin();
        int y=skyline[x];
        for (Mask m=remaining;m && !found;m&=m-1) {
            int i=std::countr_zero(m); auto& t=tiles[i];
            if (t.x>x || x>=t.x+t.w || y+t.h>height) continue;
            auto left=skyline.begin()+t.x, right=left+t.w;
            if (!std::all_of(left,right,[y](int z){return z==y;})) continue;
            t.y=y;
            std::fill(left,right,y+t.h);
            lift(remaining^(1u<<i));
            std::fill(left,right,y);
        }
    }
    void event(int lastX, Mask remaining) {
        if (found || stopped) return;
        if (++nodes>limit) {stopped=true;return;}
        int x=lastX+1;
        while (x<width && !ending[x]) ++x;
        if (collecting && x>=prefixDepth) {
            Mask used=((1u<<labels.size())-1)^remaining;
            rightTable[used>>6]|=std::uint64_t(1)<<(used&63);
            return;
        }
        if (x==width) {
            if (remaining || ending[x]!=height) return;
            ++projections;
            lift((1u<<labels.size())-1);
            return;
        }
        if (!pure && !can(remaining,height-ending[width])) return;
        int h=ending[x];
        if (!can(remaining,h)) return;
        // A horizontal row through a fresh left edge reaches x via completed
        // tiles. Their widths are fixed as soon as their projection is chosen.
        if (!pure) {
            Lengths left(1);
            for (int i=0;i<(int)tiles.size();++i)
                if (!(remaining&(1u<<i)) && tiles[i].x+tiles[i].w<=x)
                    left|=left<<tiles[i].w;
            if (!left[x]) return;
        }
        start(x,h,remaining,remaining,0);
    }
    void start(int x,int h,Mask remaining,Mask pool,Mask sameStart) {
        if (found || stopped) return;
        if (!oppositePossible()) return;
        if (!h) {
            if (!pure && x==0 && !(sameStart&largeMask) && !possibleBoundary(sameStart)) return;
            if (x==0 && (runIndex++%shards)!=shard && !collecting) return;
            // After a tile, each horizontal row uses a subset of the future
            // inventory. Tiles already started lie to the left or overlap it.
            for (Mask m=pure?0:sameStart;m;m&=m-1) {
                auto t=tiles[std::countr_zero(m)];
                if (!can(remaining,width-x-t.w)) return;
            }
            event(x,remaining);
            return;
        }
        if (!can(pool,h)) return;
        for (Mask m=pool;m && !found && !stopped;m&=m-1) {
            int i=std::countr_zero(m), k=labels[i]; Mask bit=1u<<i;
            if (k>h) break;
            if (!pure && x==0 && i>=smallCount && !(sameStart&largeMask) && !possibleBoundary(sameStart)) break;
            for (int e=0;e<2;++e) {
                int th=k+e, tw=k+1-e;
                if (th>h || x+tw>width) continue;
                tiles[i]={x,0,tw,th};
                ending[x+tw]+=th;
                Mask oldAvailable=rightAvailable;
                if (prefixDepth && x+tw<=width-prefixDepth) rightAvailable&=~bit;
                start(x,h-th,remaining^bit,m&(m-1),sameStart|bit);
                rightAvailable=oldAvailable;
                ending[x+tw]-=th;
                if (found || stopped) return;
            }
        }
    }
public:
    Search(int w,int h,std::vector<int> k,std::uint64_t cap,int s,int part,bool pureFlow,int depth):
        width(w),height(h),labels(k),tiles(k.size()),skyline(w),limit(cap),
        pure(pureFlow),prefixDepth(depth),shards(s),shard(part),split(k.size()/2) {
        smallCount=std::min<int>(9,labels.size()-1);
        cutoff=labels[smallCount];
        smallMask=(1u<<smallCount)-1;
        largeMask=((1u<<labels.size())-1)^smallMask;
        lo=lengths(0,split,false);
        hiReversed=lengths(split,labels.size()-split,true);
    }
    void run() {
        Mask all=(1u<<labels.size())-1;
        rightAvailable=all;
        if (prefixDepth) {
            rightTable.resize(((std::uint64_t(1)<<labels.size())+63)/64);
            collecting=true;
            start(0,height,all,all,0);
            std::cout<<"prefix depth "<<prefixDepth<<" events "<<nodes;
            if (stopped) {
                std::cout<<" unfinished; skipping opposite-boundary filter\n";
                prefixDepth=0;
            } else {
                allowSupersets();
                std::cout<<" complete\n";
            }
            std::cout.flush();
            stopped=false; collecting=false; nodes=0; runIndex=0;
        }
        start(0,height,all,all,0);
        std::cout<<(found?"WITNESS":stopped?"LIMIT":"EXHAUSTED")<<" events "<<nodes
                 <<" projections "<<projections<<" lift nodes "<<lifts
                 <<" initial profiles visited "<<runIndex<<'\n';
        if (found) for (int i=0;i<(int)labels.size();++i) {
            auto t=tiles[i];
            std::cout<<labels[i]<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<'\n';
        }
    }
};
int main(int argc,char**argv) {
    int w,h,k,area=0;
    if (!(std::cin>>w>>h) || w<=0 || h<=0 || w>=256 || h>=256) return 2;
    std::vector<int> labels;
    while(std::cin>>k){if(k<1||k>250)return 2;labels.push_back(k);area+=k*(k+1);}
    std::sort(labels.begin(),labels.end());
    if(area!=w*h || labels.empty() || labels.size()>31 || std::adjacent_find(labels.begin(),labels.end())!=labels.end())return 2;
    int shards=argc>2?std::stoi(argv[2]):1, shard=argc>3?std::stoi(argv[3]):0;
    if(shard<0 || shard>=shards)return 2;
    int depth=argc>5?std::stoi(argv[5]):0;
    if (depth<0 || depth>w) return 2;
    Search(w,h,labels,argc>1?std::stoull(argv[1]):10000000,shards,shard,argc>4 && std::string(argv[4])=="pure",depth).run();
}
