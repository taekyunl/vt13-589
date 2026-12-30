// Independent checks of two scalar components. No AVX-512 or OpenMP needed.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#ifdef NDEBUG
#error "build with assertions"
#endif
using namespace std;
constexpr int N=8192, M=4096, K=299;
vector<int> parents[M], columns;
#include "../../fusion.inc"
#include "parity.inc"

static void profiles() {
    budget::init();
    long long entries=0, possible=0, feasible=0;
    int stronger=0;
    for (int E=0;E<=6;++E) for (int L=0;L<=11;++L)
    for (int a=0;a<=min(L,6);++a)
    for (int g=0;g<=5;++g) for (int m=0;m<=2*g;++m)
    for (int d=0;d<=7;++d) for (int k=0;k<=3;++k) {
        int pairs=255,total=255;
        // Count selected parents directly: triangles, mixed, pure.
        for (int t=0;3*t<=E;++t)
        for (int c=0;c+3*t<=E && c<=L;++c)
        for (int s=0;s<=a && s+c<=L;++s) {
            int u=E-3*t-c, v=L-s-c;
            if (c+u<g || g+u<m || u+v<k) continue;
            int q=0;
            while (3*t+2*c+2*q<d) ++q;
            ++feasible;
            pairs=min(pairs,u+v);
            total=min(total,u+v+q);
        }
        auto z=budget::lut[E][a][L][g][m][d][k];
        assert(z.pairs==pairs && z.all==total);
        ++entries;
        if (pairs<255) ++possible;
        if (pairs<total) ++stronger;
    }
    cout<<"table entries "<<entries<<" nonempty "<<possible<<" minTotal>minPairs "<<stronger
        <<" count patterns "<<feasible<<"\n";
}

static set<int> drops(int x) {
    // Mathematical set of distinct outputs by direct bit deletion.
    set<int> ys;
    for (int i=0;i<13;++i)
        ys.insert((x%(1<<i))+((x>>(i+1))<<i));
    return ys;
}

static void events(const char *fanPath, const char *pricePath) {
    vector<set<int>> D;
    for (int x=0;x<N;++x) {
        D.push_back(drops(x));
        for (int y:D.back()) parents[y].push_back(x);
    }
    int margin;
    array<int,M> p;
    array<int,N> fee;
    ifstream prices(pricePath);
    prices>>margin;
    for (auto &q:p) prices>>q;
    for (auto &f:fee) prices>>f;
    assert(prices && margin==144462660 && fee[0]==0);
    int reserve=100000000,pairMinimum=100000000;
    for (int y=0;y<M;++y) {
        assert(parents[y].size()==14 && p[y]>=0);
        if (__builtin_popcount(y)<=3) {
            columns.push_back(y);
            reserve=min(reserve,p[y]);
            if (__builtin_popcount(y)==2) pairMinimum=min(pairMinimum,p[y]);
        }
    }
    assert(columns.size()==K && reserve==9000000 && pairMinimum==10678568);
    stable_sort(columns.begin(),columns.end(),[&](int y,int z) {
        int a=__builtin_popcount(y), b=__builtin_popcount(z);
        if (a!=b) return a<b;
        return a>=2 && p[y]<p[z];
    });
    for (int y:columns) D.push_back({y});
    init_events(fanPath);
    ifstream in(fanPath);
    int len;in>>len;
    assert(len==251);
    vector<set<int>> pools(len);
    for (int j=0;j<len;++j) {
        int w,c;in>>w>>c;
        assert(w>0 && w==weight[j]);
        while (c--) {int y;in>>y;assert(in && pools[j].insert(y).second);}
    }
    long long cap=accumulate(weight,weight+len,0LL);
    assert(cap+*max_element(p.begin(),p.end())<INT32_MAX);
    assert(*min_element(fee.begin(),fee.end())>=0 && cap+*max_element(fee.begin(),fee.end())<INT32_MAX);
    long long checks=0;
    for (int x=0;x<N+K;++x) {
        Events toggles{};
        for (int j=0;j<len;++j) {
            int cnt=0;
            for (int y:D[x]) cnt+=pools[j].count(y);
            if (cnt%2) toggles.v[j/64]|=1ULL<<(j%64);
        }
        for (int j=-1;j<len;++j) {
            Events cur{},next{};
            int expected=0;
            if (j>=0) {
                cur.v[j/64]=1ULL<<(j%64);
                if (cur.v[j/64]&toggles.v[j/64]) expected=weight[j];
            }
            assert(use(next,cur,x)==expected);
            for (int t=0;t<NB;++t) assert(next.v[t]==(cur.v[t]^toggles.v[t]));
            ++checks;
        }
    }
    cout<<"events "<<len<<" fee sum "<<cap<<" labels "<<D.size()<<" zero and singleton tests "<<checks<<"\n";
}
int main(int argc,char**argv) {
    assert(argc==3);
    profiles();
    events(argv[1],argv[2]);
    cout<<"PASS\n";
}
