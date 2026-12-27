// Independent arithmetic checks of the ranked identity, C++23.
// Uses conventional dense transforms as finite base cases.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using Row = std::vector<I>;
using Poly = std::vector<Row>;

I addmod(I a, I b, I q) {
    I z = a + b;
    if (z >= q) z -= q;
    if (z < 0) z += q;
    return z;
}

void zeta(Row& f, I q, int sign) {
    const int N = static_cast<int>(f.size());
    for (int bit = 1; bit < N; bit *= 2)
        for (int j = 0; j < N; ++j)
            if (j & bit) f[j] = addmod(f[j], sign*f[j ^ bit], q);
}

Poly transform(const Row& x, int n, I q) {
    const int N = 1 << n;
    Poly F(n+1, Row(N));
    for (int j = 0; j < N; ++j)
        F[std::popcount(static_cast<unsigned>(j))][j] = x[j];
    for (auto& row : F) zeta(row, q, 1);
    return F;
}

void check(const Row& f, const Row& g, const Poly& F, const Poly& G, Row& scratch, int n, I q) {
    const int N = 1 << n;
    for (int k = 0; k <= n; ++k) {
        for (int j = 0; j < N; ++j) {
            I v = 0;
            for (int a = 0; a <= k; ++a)
                v = addmod(v, F[a][j] * G[k-a][j] % q, q);
            scratch[j] = v;
        }
        zeta(scratch, q, -1);
        for (int j = 0; j < N; ++j) {
            if (std::popcount(static_cast<unsigned>(j)) != k) continue;
            I h = 0;
            for (int t = j; ; t = (t-1)&j) {
                h = addmod(h, f[t]*g[j^t] % q, q);
                if (t == 0) break;
            }
            if (scratch[j] != h) throw std::logic_error("rank cancellation failed");
        }
    }
}

I exhaustive(int n, int q) {
    const int N = 1 << n;
    int count = 1;
    for (int i = 0; i < N; ++i) count *= q;
    std::vector<Row> X;
    std::vector<Poly> Z;
    for (int id = 0; id < count; ++id) {
        int w = id;
        Row x(N);
        for (auto& a : x) { a = w % q; w /= q; }
        X.push_back(x);
        Z.push_back(transform(x, n, q));
    }
    Row scratch(N);
    for (int i = 0; i < count; ++i)
        for (int j = 0; j < count; ++j)
            check(X[i], X[j], Z[i], Z[j], scratch, n, q);
    std::cout << "exhaustive n=" << n << " q=" << q << " pairs=" << I(count)*count << '\n';
    return I(count)*count;
}

int main() {
    std::mt19937_64 rng(20261227);
    I pairs = 0;
    for (int q : {2,3,4,6,8,9,12,30,72}) pairs += exhaustive(1, q);
    for (int q : {2,3,4,6}) pairs += exhaustive(2, q);
    pairs += exhaustive(3, 2);
    std::cout << "exhaustive total=" << pairs << '\n';
    int random_pairs = 0;
    for (int q : {2,3,4,5,6,8,9,12,30,72,998244353})
        for (int n = 0; n <= 12; ++n)
            for (int rep = 0; rep < 12; ++rep) {
                Row f(1 << n), g(1 << n), scratch(1 << n);
                for (auto& x : f) x = static_cast<I>(rng() % q);
                for (auto& x : g) x = static_cast<I>(rng() % q);
                check(f, g, transform(f, n, q), transform(g, n, q), scratch, n, q);
                ++random_pairs;
            }
    std::cout << "random total=" << random_pairs << " n=0..12\n";
}
