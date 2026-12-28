// C++23. Small exact experiments for the word packing identities.
// Outer loops use direct sums so they test the reduction independently
// of the fast asymptotic program. Packed words use dense radix notation.
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

using Word = std::uint32_t;
using List = std::vector<Word>;

struct Tables {
    unsigned base, width, size = 1;
    List add, sc, truncated;
    Tables(unsigned q, unsigned w) : base(q), width(w) {
        for (unsigned i = 0; i < width; ++i) size *= base;
        add.resize(size*size);
        sc.resize(size*size);
        truncated.resize(size*size);
        std::vector<List> digits(size, List(w));
        for (Word t = 0; t < size; ++t) {
            Word n = t;
            for (auto &x : digits[t]) {
                x = n % base;
                n /= base;
            }
        }
        for (Word a = 0; a < size; ++a) for (Word b = 0; b < size; ++b) {
            const auto k = a*size + b;
            List s(w), p(w), f(w);
            for (unsigned i = 0; i < w; ++i) {
                s[i] = digits[a][i]+digits[b][i];
                for (unsigned j = 0; j < w; ++j) {
                    const auto z = digits[a][i]*digits[b][j];
                    if (!(i&j)) p[i|j] += z;
                    if (i+j < w) f[i+j] += z;
                }
            }
            add[k] = pack(s);
            sc[k] = pack(p);
            truncated[k] = pack(f);
        }
    }
    Word pack(const List &a) const {
        Word p = 0;
        for (auto it = a.rbegin(); it != a.rend(); ++it)
            p = p*base + *it%base;
        return p;
    }
    List blocks(const List &a, unsigned stride) const {
        List out;
        for (unsigned i = 0; i < a.size(); i += stride) {
            List x(width);
            for (unsigned j = 0; j < stride && i+j<a.size(); ++j)
                x[j] = a[i+j];
            out.push_back(pack(x));
        }
        return out;
    }
    void check(const List &a, const List &b, bool poly) const {
        const unsigned stride = poly ? width/2 : width;
        const auto x = blocks(a,stride), y = blocks(b,stride);
        const auto &mul = poly ? truncated : sc;
        List z(poly ? x.size()+y.size()-1 : x.size());
        for (unsigned i = 0; i < x.size(); ++i) for (unsigned j = 0; j < y.size(); ++j) {
            if (!poly && (i&j)) continue;
            auto &slot = z[i+j];
            slot = add[slot*size + mul[x[i]*size+y[j]]];
        }
        List actual(z.size()*stride + width-stride), expected(actual.size());
        for (unsigned i = 0; i < z.size(); ++i) {
            auto word = z[i];
            for (unsigned j = 0; j < width; ++j) {
                actual[i*stride+j] += word % base;
                word /= base;
            }
        }
        for (unsigned k = 0; k < actual.size(); ++k) {
            if (poly) {
                for (unsigned i = 0; i <= k && i < a.size(); ++i)
                    if (k-i < b.size()) expected[k] += a[i]*b[k-i];
            } else {
                for (unsigned i = k;; i = (i-1)&k) {
                    expected[k] += a[i]*b[k^i];
                    if (!i) break;
                }
            }
            if (actual[k] % base != expected[k] % base)
                throw std::logic_error("packed convolution mismatch");
        }
    }
};

int main() {
    std::mt19937 rng(6302);
    std::uint64_t count = 0;
    for (unsigned q : std::array<unsigned, 7>{2,3,4,6,8,9,12}) {
        Tables t(q, q<=4 ? 4u : 2u);
        for (int i = 0; i < 96; ++i) {
            const unsigned n = 1u << (2 + i % 7);
            List a(n), b(n);
            for (auto &x : a) x = static_cast<Word>(rng()%q);
            for (auto &x : b) x = static_cast<Word>(rng()%q);
            t.check(a,b,false);
            a.resize(n-1);
            b.resize(n-2);
            t.check(a,b,true);
            count += 2;
        }
    }
    std::cout << "packed reductions: " << count << " reference comparisons\n";
}
