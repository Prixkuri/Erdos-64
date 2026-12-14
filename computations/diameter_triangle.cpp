// A rejected branch proves a subgraph obstruction. A resource cutoff proves nothing.
// C++20. Arguments: diameter, seconds, node cap, maximum degree (0=none), single triangle (0/1), optional proof output.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;
constexpr int capacity = 48;
Mask bit(int x) { return Mask(1) << x; }
int pop(Mask x) { return std::popcount(x); }
int take(Mask &x) { int y=std::countr_zero(x); x &= x-1; return y; }

struct Graph {
    int n=0;
    std::array<Mask,capacity> adj{};
    void edge(int a,int b) { adj[a] |= bit(b); adj[b] |= bit(a); }
    int degree(int a) const { return pop(adj[a]); }
};

struct Checks {
    const Graph &g;
    Mask bad;
    int last;
    std::array<std::array<unsigned char,capacity>,capacity> dist{};
    std::array<std::array<Mask,32>,capacity> ends{};
    Mask computed=0;
    Checks(const Graph &g, Mask forbidden) : g(g),bad(forbidden),last(0) {
        for (int k=1;k<=31;k++) if ((bad & bit(k+1)) && k<g.n) last=k;
        for (int a=0;a<g.n;a++) {
            dist[a].fill(255);
            Mask frontier=bit(a),seen=frontier;
            for (int d=0;frontier;d++) {
                Mask next=0;
                while (frontier) {
                    int v=take(frontier);
                    dist[a][v]=d;
                    next |= g.adj[v];
                }
                frontier=next & ~seen;
                seen |= frontier;
            }
        }
    }
    void paths(int root,int v,int length,Mask seen) {
        ends[root][length] |= bit(v);
        if (length>=last) return;
        Mask next=g.adj[v] & ~seen;
        while (next) {
            int w=take(next);
            paths(root,w,length+1,seen|bit(w));
        }
    }
    bool ear(int a,int b,int length) {
        if (!(computed & bit(a))) {
            paths(a,a,0,bit(a));
            computed |= bit(a);
        }
        for (int k: {3,4,8,16,32})
            if ((bad&bit(k)) && k>length && k-length<g.n &&
                (ends[a][k-length]&bit(b))) return false;
        return true;
    }
};

bool closes(const Graph &g,int v,int dst,int length,Mask used,Mask banned,int maxd) {
    if (g.adj[v]&bit(dst)) {
        if (banned & bit(length+2)) return true;
    }
    if (length+1>=maxd) return false;
    Mask next = g.adj[v] & ~used & ~bit(dst);
    while (next) {
        int w=take(next);
        if (closes(g,w,dst,length+1,used|bit(w),banned,maxd)) return true;
    }
    return false;
}

struct Search {
    int D,seconds,degreeCap;
    Mask banned;
    long long cap, nodes=0, closed=0;
    int largest=0;
    std::chrono::steady_clock::time_point start=std::chrono::steady_clock::now();
    std::unordered_set<std::string> done;
    std::ofstream proof;
    void time_check() {
        if (std::chrono::steady_clock::now()-start>std::chrono::seconds(seconds))
            throw std::runtime_error("time cutoff");
    }
    std::string key(const Graph &g) {
        std::string s;
        for (int i=0;i<g.n;i++) {
            Mask xs=g.adj[i] & (bit(i)-1);
            while (xs) s.push_back(char(take(xs)+1));
            s.push_back(0);
        }
        return s;
    }
    using Options = std::vector<Graph>;
    bool at_cap(const Graph &g,int v) const { return degreeCap && g.degree(v)>=degreeCap; }

    // Enumerate shortest paths, minimizing the number of edges outside g among all shortest paths.
    void extend(const Graph &g,Checks &check,int target,int length,int i,int fresh,Mask seen,
                std::array<int,6> &path,Options &out,size_t stop) {
        const int at=path[i];
        for (int step=0;step<=g.n && out.size()<stop;step++) {
            int w=step==g.n ? g.n+fresh : step;
            if (i+1==length) { if (step!=target) continue; }
            else if (step==target) continue;
            if (w>=capacity) throw std::runtime_error("representation cutoff");
            if (seen & bit(w)) continue;
            bool added = at>=g.n || w>=g.n || !(g.adj[at]&bit(w));
            if (added && ((at<g.n && at_cap(g,at)) || (w<g.n && at_cap(g,w)))) continue;
            path[i+1]=w;
            if (w<g.n) {
                bool outside=false,allowed=true;
                bool checkedEar=false;
                for (int j=i; j>=0; --j) {
                    int a=path[j], b=path[j+1], l=i+1-j;
                    outside |= a>=g.n || b>=g.n || !(g.adj[a]&bit(b));
                    if (a>=g.n) continue;
                    if (check.dist[a][w]<l || (outside && check.dist[a][w]==l)) {
                        allowed=false;break;
                    }
                    if (!checkedEar) {
                        if (outside && !check.ear(a,w,l)) {allowed=false;break;}
                        checkedEar=true;
                    }
                }
                if (!allowed) continue;
            }
            if (i+1<length) {
                extend(g,check,target,length,i+1,fresh+(step==g.n),seen|bit(w),path,out,stop);
                continue;
            }
            Graph next=g;
            next.n+=fresh;
            bool valid=true;
            for (int j=0;j<length;j++) {
                int a=path[j], b=path[j+1];
                if (next.adj[a]&bit(b)) continue;
                if (at_cap(next,a) || at_cap(next,b)) {valid=false;break;}
                int maxd=std::min(31,next.n-1);
                if (maxd<31) maxd=std::min(15,maxd);
                if (maxd<15) maxd=std::min(7,maxd);
                if (maxd<7) maxd=std::min(3,maxd);
                if (next.adj[a] && next.adj[b] && closes(next,a,b,0,bit(a),banned,maxd)) {
                    valid=false;break;
                }
                next.edge(a,b);
            }
            if (valid) out.push_back(next);
        }
    }
    void verify(const Graph &g) {
        time_check();
        if (g.n>capacity-4) throw std::runtime_error("representation cutoff");
        auto identity=key(g);
        if (done.count(identity)) return;
        if (++nodes>cap) throw std::runtime_error("node cutoff");
        largest=std::max(largest,g.n);
        Checks check(g,banned);
        Options best;
        bool found=false;
        int witnessA=-1,witnessB=-1;
        std::vector<std::array<int,3>> far;
        for (int a=0;a<g.n;a++) for (int b=a+1;b<g.n;b++)
            if (check.dist[a][b]>D) far.push_back({check.dist[a][b],a,b});
        for (int v=0;far.empty() && v<g.n;v++) if (g.degree(v)<3) {
            Options option;
            for (int w=0;w<=g.n;w++) {
                if (w==v || (g.adj[v]&bit(w))) continue;
                if (w<g.n && (at_cap(g,w)||!check.ear(v,w,1))) continue;
                Graph next=g;
                if (w==g.n) ++next.n;
                next.edge(v,w);
                option.push_back(next);
            }
            if (!found || option.size()<best.size()) {best=std::move(option);found=true;witnessA=v;witnessB=-1;}
        }
        std::sort(far.rbegin(),far.rend());
        for (auto [distance,a,b]:far) {
            Options option;
            size_t stop=found?best.size():std::numeric_limits<size_t>::max();
            std::array<int,6> path{a};
            for (int l=1;l<=D && option.size()<stop;l++)
                extend(g,check,b,l,0,0,bit(a),path,option,stop);
            if (!found || option.size()<best.size()) {best=std::move(option);found=true;witnessA=a;witnessB=b;}
            if (best.empty()) break;
        }
        if (!found) throw std::runtime_error("candidate graph meets all conditions");
        for (const Graph &next:best) verify(next);
        if (proof.is_open()) {
            proof<<witnessA<<' '<<witnessB;
            for (int i=0;i<g.n;i++) proof<<' '<<g.adj[i];
            proof<<'\n';
        }
        done.insert(std::move(identity));
        ++closed;
    }
};

int main(int argc,char **argv) {
    int D=argc>1?std::atoi(argv[1]):4;
    if (D<2||D>4) return 2;
    int seconds=argc>2?std::atoi(argv[2]):30;
    long long cap=argc>3?std::atoll(argv[3]):1000000;
    int dc=argc>4?std::atoi(argv[4]):0;
    bool only=argc>5 && std::atoi(argv[5]);
    Mask banned=bit(4)|bit(8)|bit(16)|(only?bit(3):0);
    Search s{D,seconds,dc,banned,cap};
    if (argc>6) {s.proof.open(argv[6]);if (!s.proof) return 2;}
    Graph seed;
    seed.n=6;
    for (int i=0;i<3;i++) {seed.edge(i,(i+1)%3);seed.edge(i,i+3);}
    bool complete=true;
    try {s.verify(seed);std::cout<<"EMPTY";}
    catch (const std::runtime_error &e) {complete=false;std::cout<<"UNDECIDED "<<e.what();}
    std::cout<<" diameter="<<D<<" degreeCap="<<dc<<" onlyTriangle="<<only
             <<" nodes="<<s.nodes<<" closed="<<s.closed<<" maxOrder="<<s.largest<<"\n";
    return complete ? 0 : 1;
}
