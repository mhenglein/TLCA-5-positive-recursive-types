// A second census. Enumerate prefix strings with a counter of open slots,
// then choose the absolute position of the binder at each leaf.
// Does not call Lean, the Q110 generators or the Python graph code.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;

namespace {
constexpr int capacity = 18, sites = 2 * capacity;
enum Tag { Var, Lam, App };
struct Node {
    Tag tag;
    int end, depth, binder;
    array<int,capacity> choices;
};
array<Node,capacity> t;
array<int,capacity> scope, leaves, applications;
int n, root, nv, na;
uint64_t shapes, total, structural, eligible, finiteF, simple, negative, residual;

int parse(int p, int d) {
    Node& m = t.at(p);
    m.depth = d;
    if (m.tag == Var) {
        leaves[nv++] = p;
        copy_n(scope.begin(), d, m.choices.begin());
        return m.end = p + 1;
    }
    if (m.tag == Lam) {
        scope.at(d) = p;
        return m.end = parse(p+1, d+1);
    }
    applications[na++] = p;
    int u = parse(p+1, d);
    return m.end = parse(u, d);
}

bool operatorPosition(int p) { return p > 0 && t[p-1].tag == App; }

int uses(int binder, bool bareOnly = false) {
    int count = 0;
    for (int j = binder+1; j < t[binder].end; ++j)
        if (t[j].tag == Var && t[j].binder == binder &&
            !(bareOnly && operatorPosition(j))) ++count;
    return count;
}

// Outside the initial prefix, a local binder has absolute position in
// [root,p). Both flags are required, possibly at different occurrences.
bool dependent(int p, int u) {
    bool used = false, called = false;
    for (int j = u; j < t[u].end; ++j) {
        const Node& m = t[j];
        if (m.tag == Lam && operatorPosition(j)) called = true;
        if (m.tag == Var && m.binder >= root && m.binder < p) {
            used = true;
            if (operatorPosition(j)) called = true;
        }
    }
    return used && called;
}

bool possible() {
    for (int a = 0; a < na; ++a) {
        int p = applications[a], f = p+1, u = t[f].end;
        if (t[f].tag == Var && t[f].binder < root && !dependent(p,u)) return false;
        if (t[f].tag != Lam) continue;
        int count = uses(f);
        if (count == 1 || (count == 0 && !dependent(p,u))) return false;
        // At the surface [root,p) has no enclosing local binder, so
        // the preceding test has already excluded erasures there.
        int len = t[u].end - u;
        bool projection = (len == 2 && t[u+1].binder == u)
                       || (len == 3 && t[u+2].binder == u);
        if (t[u].tag == Lam && projection && uses(f,true) == 0) return false;
    }
    return true;
}

// A small System F derivation by construction. The base tags are bottom,
// I, K, and the first projection on three arguments. A stack frame is
// either a constant function or an arrow out of bottom.
using Scheme = uint64_t;
constexpr Scheme Bot = 0, Id = 1, K = 2, Three = 3, Const = 4, Arrow = 5;
array<Scheme,capacity> env;
Scheme push(Scheme tag, Scheme tail) {
    if (tail >> 61) throw overflow_error("type too large");
    return (tail << 3) | tag;
}

bool assign(int p, Scheme& out) {
    const Node& m = t[p];
    if (m.tag == Var) {
        out = env[m.binder];
        return true;
    }
    if (m.tag == Lam) {
        int len = m.end - p;
        if (len == 2 && t[p+1].binder == p) { out = Id; return true; }
        if (len == 3 && t[p+2].binder == p) { out = K; return true; }
        if (len == 4 && t[p+1].tag == Lam && t[p+2].tag == Lam && t[p+3].binder == p) {
            out = Three;
            return true;
        }
        env[p] = Bot;
        Scheme body;
        if (!assign(p+1,body)) return false;
        out = push(uses(p) ? Arrow : Const, body);
        return true;
    }
    int f = p+1;
    Scheme arg, fun;
    if (!assign(t[f].end,arg)) return false;
    if (t[f].tag == Lam) {
        env[f] = arg;
        return assign(f+1,out);
    }
    if (!assign(f,fun)) return false;
    switch (fun & 7) {
        case Bot: out = Bot; break;
        case Id: out = arg; break;
        case K: out = push(Const,arg); break;
        case Three: out = push(Const,push(Const,arg)); break;
        case Const: out = fun >> 3; break;
        case Arrow:
            if (arg != Bot) return false;
            out = fun >> 3;
            break;
        default: throw logic_error("invalid type");
    }
    return true;
}

// Occurrences use their binder's input site directly. Merge equations
// by decomposition, then compute both parities of nonempty paths.
struct Graph {
    int parent[sites], left[sites], right[sites];
    Graph() {
        for (int i = 0; i < sites; ++i) {
            parent[i] = i;
            left[i] = right[i] = -1;
        }
    }
    static int result(int p) {
        return t[p].tag == Var ? capacity + t[p].binder : p;
    }
    int rep(int x) {
        while (x != parent[x]) x = parent[x];
        return x;
    }
    void join(int a, int b) {
        a = rep(a);
        b = rep(b);
        if (a == b) return;
        parent[b] = a;
        if (left[a] < 0) {
            left[a] = left[b];
            right[a] = right[b];
        } else if (left[b] >= 0) {
            int l = left[a], r = right[a], s = left[b], q = right[b];
            join(l,s);
            join(r,q);
        }
    }
    void equation(int h, int a, int b) {
        h = rep(h);
        if (left[h] < 0) {
            left[h] = a;
            right[h] = b;
        } else {
            int l = left[h], r = right[h];
            join(l,a);
            join(r,b);
        }
    }
    enum Verdict { Simple, Odd, Cyclic };
    Verdict solve() {
        for (int j = n-1; j >= 0; --j) {
            if (t[j].tag == Lam) equation(j,capacity+j,result(j+1));
            if (t[j].tag == App) equation(result(j+1),result(t[j+1].end),j);
        }
        uint64_t odd[sites] = {}, even[sites] = {};
        int active[sites], size = 0;
        for (int j = 0; j < sites; ++j) {
            if (rep(j) != j || left[j] < 0) continue;
            active[size++] = j;
            odd[j] = uint64_t(1) << rep(left[j]);
            even[j] = uint64_t(1) << rep(right[j]);
        }
        bool changed = true;
        while (changed) {
            changed = false;
            for (int j = 0; j < size; ++j) {
                int a = active[j], l = rep(left[a]), r = rep(right[a]);
                auto o = odd[a] | even[l] | odd[r];
                auto e = even[a] | odd[l] | even[r];
                if ((o >> a) & 1) return Odd;
                if (o != odd[a] || e != even[a]) {
                    changed = true;
                    odd[a] = o;
                    even[a] = e;
                }
            }
        }
        for (int j = 0; j < size; ++j)
            if ((even[active[j]] >> active[j]) & 1) return Cyclic;
        return Simple;
    }
};

void emit() {
    for (int p = 0; p < n; ++p) {
        if (t[p].tag == Lam) cout << 'L';
        if (t[p].tag == App) cout << 'A';
        if (t[p].tag == Var) cout << char('a' + t[p].depth - 1 - t[t[p].binder].depth);
    }
    cout << '\n';
}

void fill(int i) {
    if (i != nv) {
        Node& m = t[leaves[i]];
        for (int j = 0; j < m.depth; ++j) {
            m.binder = m.choices[j];
            fill(i+1);
        }
        return;
    }
    ++structural;
    if (!possible()) return;
    ++eligible;
    Scheme out;
    if (assign(0,out)) { ++finiteF; return; }
    switch (Graph().solve()) {
        case Graph::Simple: ++simple; return;
        case Graph::Odd: ++negative; return;
        case Graph::Cyclic: ++residual; emit(); return;
    }
}

void shape() {
    ++shapes;
    nv = na = 0;
    if (parse(0,0) != n) throw logic_error("parse");
    uint64_t terms = 1;
    for (int j = 0; j < nv; ++j) terms *= t[leaves[j]].depth;
    total += terms;
    if (terms == 0) return;
    root = 0;
    while (t[root].tag == Lam) ++root;
    if (t[root].tag == Var) return;
    for (int j = 0; j < na; ++j) {
        int p = applications[j], f = p+1, u = t[f].end;
        if (t[p].depth == root && t[f].tag == Var) return;
        if (t[f].tag == Lam && t[u].tag == Var) return;
    }
    fill(0);
}

void generate(int i, int slots) {
    if (i == n) {
        if (slots == 0) shape();
        return;
    }
    if (slots == 0 || slots > n-i) return;
    for (Tag tag : {Var,Lam,App}) {
        t[i].tag = tag;
        generate(i+1,slots + (tag == Var ? -1 : tag == Lam ? 0 : 1));
    }
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 2 || (string(argv[1]) != "17" && string(argv[1]) != "18")) return 2;
    n = stoi(argv[1]);
    generate(0,1);
    cout.flush();
    if (!cout) throw runtime_error("incomplete output");
    if (eligible != finiteF + simple + negative + residual)
        throw logic_error("incomplete partition");
    cerr << n << " nodes, " << shapes << " shapes, " << total << " closed terms, "
         << structural << " after shape tests, " << eligible << " after term tests\n"
         << finiteF << " finite, " << simple << " simple, " << negative << " odd, "
         << residual << " to check\n";
}
