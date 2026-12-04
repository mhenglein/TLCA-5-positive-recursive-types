// Independent finite check using literal de Bruijn syntax, online unification
// and a parity colouring inside each strongly connected component.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

struct Pair { int a=-1, b=-1; };
struct Node { char tag; int a=-1, b=-1; };
// Indices 0,1,2 are the de Bruijn variables, then come applications and lambdas.
const Node atoms[] = {
    {'v',0}, {'v',1}, {'v',2}, {'@',2,0}, {'@',1,0}, {'@',3,4},
    {'l',5}, {'l',6}, {'l',7}, {'l',1}, {'l',9}
};
constexpr int S=8, K=10, capacity=256;

struct Graph {
    int count=0, parent[capacity], binder[capacity];
    Pair edge[capacity];
    unsigned role[capacity]{};
    int vertex() {
        assert(count < capacity);
        parent[count]=count;
        return count++;
    }
    int root(int i) {
        while (parent[i]!=i) { parent[i]=parent[parent[i]]; i=parent[i]; }
        return i;
    }
    void equal(int a,int b) {
        a=root(a); b=root(b);
        if (a==b) return;
        auto right=edge[b];
        parent[b]=a;
        role[a]|=role[b];
        constrain(a,right);
    }
    void constrain(int a, Pair p) {
        if (p.a<0) return;
        a=root(a);
        auto old=edge[a];
        if (old.a<0) edge[a]=p;
        else { equal(old.a,p.a); equal(old.b,p.b); }
    }
    int apply(int fn,int arg) {
        const int result=vertex();
        role[root(fn)]|=2;
        constrain(fn,{arg,result});
        return result;
    }
    int literal(int position,int depth) {
        auto t=atoms[position];
        if (t.tag=='v') return binder[depth-1-t.a];
        if (t.tag=='l') {
            const int param=vertex(); binder[depth]=param;
            const int body=literal(t.a,depth+1), result=vertex();
            role[result]|=1;
            constrain(result,{param,body});
            return result;
        }
        const int fn=literal(t.a,depth), arg=literal(t.b,depth);
        return apply(fn,arg);
    }
    int tree(const std::string& shape,int& pos,unsigned& bits) {
        if (shape[pos++]=='x') {
            const int comb=(bits&1) ? S : K; bits>>=1;
            return literal(comb,0);
        }
        const int fn=tree(shape,pos,bits),arg=tree(shape,pos,bits);
        return apply(fn,arg);
    }
};

struct Parity {
    Graph& g;
    int entered[capacity]{}, low[capacity], component[capacity]{}, stack[capacity];
    int colour[capacity], clock=0, height=0, groups=0;
    explicit Parity(Graph& graph) : g(graph) { std::fill_n(colour,capacity,-1); }
    void visit(int v) {
        const int index=++clock;
        entered[v]=low[v]=index;
        stack[height++]=v;
        Pair p=g.edge[v];
        if (p.a>=0) for (int w : {p.a,p.b}) {
            if (!entered[w]) { visit(w); low[v]=std::min(low[v],low[w]); }
            else if (!component[w]) low[v]=std::min(low[v],entered[w]);
        }
        if (low[v]==index) {
            ++groups;
            int w;
            do { w=stack[--height]; component[w]=groups; } while (w!=v);
        }
    }
    bool paint(int v,int sign,bool& cyclic) {
        if (colour[v]>=0) return colour[v]==sign;
        colour[v]=sign;
        Pair p=g.edge[v];
        if (p.a>=0) {
            if (component[p.a]==component[v]) {
                cyclic=true;
                if (!paint(p.a,1-sign,cyclic)) return false;
            }
            if (component[p.b]==component[v]) {
                cyclic=true;
                if (!paint(p.b,sign,cyclic)) return false;
            }
        }
        return true;
    }
    bool restricted(int v,unsigned mask,int* state) {
        if ((g.role[v]&mask)!=mask) return false;
        if (state[v]) return state[v]==1;
        state[v]=1;
        Pair p=g.edge[v];
        if (p.a>=0 && (restricted(p.a,mask,state) || restricted(p.b,mask,state))) return true;
        state[v]=2;
        return false;
    }
    bool cycle(unsigned mask) {
        int state[capacity]{};
        for (int i=0;i<g.count;++i)
            if (g.parent[i]==i && restricted(i,mask,state)) return true;
        return false;
    }
    int classify() {
        for (int i=0;i<g.count;++i) if (g.parent[i]==i && g.edge[i].a>=0)
            g.edge[i]={g.root(g.edge[i].a),g.root(g.edge[i].b)};
        for (int i=0;i<g.count;++i) if (g.parent[i]==i && !entered[i]) visit(i);
        bool cyclic=false;
        for (int i=0;i<g.count;++i)
            if (g.parent[i]==i && colour[i]<0 && !paint(i,0,cyclic)) return 1;
        if (!cyclic) return 0;
        if (!cycle(1)) return 2;
        if (!cycle(2)) return 3;
        return cycle(3) ? 5 : 4;
    }
};

using Counts=std::array<unsigned long long,6>;
// Fill the pending child slots in prefix order. Iterate all independent leaf labels.
void shapes(int n,int slots,int leaves,int branches,std::string& prefix,Counts& totals) {
    if (!slots) {
        if (leaves!=n) return;
        for (unsigned labels=0;labels<(1u<<n);++labels) {
            Graph g; int pos=0; unsigned bits=labels;
            g.tree(prefix,pos,bits);
            ++totals[Parity(g).classify()];
        }
        return;
    }
    if (leaves<n) {
        prefix.push_back('x'); shapes(n,slots-1,leaves+1,branches,prefix,totals); prefix.pop_back();
    }
    if (branches+1<n) {
        prefix.push_back('@'); shapes(n,slots+1,leaves,branches+1,prefix,totals); prefix.pop_back();
    }
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int limit=std::atoi(argv[1]);
    if (limit<1 || limit>12) return 2;
    for (int n=1;n<=limit;++n) {
        Counts totals{}; std::string prefix;
        shapes(n,1,0,0,prefix,totals);
        std::cout<<n;
        for (auto value:totals) std::cout<<' '<<value;
        std::cout<<std::endl;
    }
}
