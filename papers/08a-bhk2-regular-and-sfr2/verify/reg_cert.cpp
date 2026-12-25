// Rigorous outward-rounded interval certificate verifier for one (N, [p1, p2], strategy).
// Input lines: N p1n p2n den K  (k qn qd rn rd)*K
// Compile with strict IEEE-754 flags (no fast-math, no FMA contraction):
//   g++ -O2 -std=c++17 -fno-fast-math -ffp-contract=off reg_cert.cpp -o reg_cert
// (On x86_64 additionally pass -msse2 -mfpmath=sse to prevent x87 80-bit double-rounding;
//  on ARM64/Apple Silicon hardware double arithmetic is strictly IEEE-754 binary64.)
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <vector>

using namespace std;

struct I {
  double a, b;
  I(double x = 0) : a(x), b(x) {}
  I(double x, double y) : a(x), b(y) {}
};

static inline double dn(double r) { return r - fabs(r) * 2.3e-16 - 1e-300; }
static inline double up(double r) { return r + fabs(r) * 2.3e-16 + 1e-300; }

static inline I operator+(I x, I y) { return I(dn(x.a + y.a), up(x.b + y.b)); }
static inline I operator-(I x, I y) { return I(dn(x.a - y.b), up(x.b - y.a)); }
static inline I operator*(I x, I y) {
  double p = x.a * y.a, q = x.a * y.b, r = x.b * y.a, s = x.b * y.b;
  return I(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s))));
}
static inline I operator/(I x, I y) {
  if (y.a <= 0.0 && y.b >= 0.0) {
    fprintf(stderr, "DIV0\n");
    exit(4);
  }
  double p = x.a / y.a, q = x.a / y.b, r = x.b / y.a, s = x.b / y.b;
  return I(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s))));
}

static I ipow(I x, int k) {
  I r(1);
  while (k) {
    if (k & 1) r = r * x;
    x = x * x;
    k >>= 1;
  }
  return r;
}

static vector<I> TG, TH;  // prefix integrals of G and H_2

static I seg(vector<I>& T, int which, I c) {
  auto ev = [&](double u, bool hi) {
    if (u <= 0) return 0.0;
    int j = (int)floor(u);
    if (j + 1 >= (int)T.size()) {
      fprintf(stderr, "TABLE RANGE\n");
      exit(3);
    }
    int m = j + 1;
    I s = which == 0 ? (m == 1 ? I(1) : m == 2 ? I(1) / I(3) : I(1) / I(m))
                     : (m <= 2 ? I(0.5) : I(1) / I(m));
    I v = T[j] + s * (I(u) - I(j));
    return hi ? v.b : v.a;
  };
  return I(ev(c.a, false), ev(c.b, true));
}

struct CA {
  I lam, QN, cw, cn, sy;
};
struct CB {
  I T1, T2, sy, cv, c0;
};

static I rat(long a, long b) { return I((double)a) / I((double)b); }

static __int128 i128_gcd(__int128 a, __int128 b) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  while (b != 0) {
    __int128 t = a % b;
    a = b;
    b = t;
  }
  return a;
}

int main(int argc, char** argv) {
  double maxbox = argc > 1 ? atof(argv[1]) : 3e6;
  bool noAB = argc > 2 && !strcmp(argv[2], "noAB");
  int N, K;
  long p1n, p2n, den;
  while (scanf("%d %ld %ld %ld %d", &N, &p1n, &p2n, &den, &K) == 5) {
    if (N < 3 || den <= 0 || p1n < 0 || p2n < p1n || K < 1) {
      puts("BADINPUT");
      return 1;
    }
    vector<int> k(K);
    vector<I> q(K), r(K);
    long qs = 0, qd = 0;
    bool common_den = true;
    __int128 exact_qnum = 0, exact_qden = 1;
    for (int j = 0; j < K; j++) {
      long a, b, c, d;
      if (scanf("%d %ld %ld %ld %ld", &k[j], &a, &b, &c, &d) != 5) return 1;
      if (a < 0 || b <= 0 || c < 0 || d <= 0 || k[j] < 1) {
        puts("BADINPUT");
        return 1;
      }
      q[j] = rat(a, b);
      r[j] = rat(c, d);
      if (j == 0) {
        qd = b;
      } else if (b != qd) {
        common_den = false;
      }
      qs += a;
      // Exact rational accumulation of sum(a/b)
      __int128 g = i128_gcd(exact_qden, (__int128)b);
      exact_qnum = exact_qnum * ((__int128)b / g) + (__int128)a * (exact_qden / g);
      exact_qden = exact_qden * ((__int128)b / g);
      __int128 g2 = i128_gcd(exact_qnum, exact_qden);
      exact_qnum /= g2;
      exact_qden /= g2;
    }
    I P1 = rat(p1n, den), P2 = rat(p2n, den), P(P1.a, P2.b), NN(N), one(1);
    bool ok = (exact_qnum == exact_qden) && (!common_den || qs == qd);
    const char* why = "";
    if (!ok) why = "qsum";

    TG.assign(1, I(0));
    TH.assign(1, I(0));
    for (int m = 1; m <= 2 * N + 20; m++) {
      TG.push_back(TG.back() + (m == 1 ? I(1) : m == 2 ? I(1) / I(3) : I(1) / I(m)));
      TH.push_back(TH.back() + (m <= 2 ? I(0.5) : I(1) / I(m)));
    }
    I beta = (one - ipow(one - one / NN, N)) / NN, nb = NN * beta;

    vector<CA> A;
    vector<CB> B;
    int nl = 15, nt = 19;
    long LAM[] = {0, 10, 20, 30, 40, 50, 60, 75, 90, 110, 130, 160, 200, 250, 300};
    long TT[] = {0, 1, 3, 5, 7, 10, 15, 20, 30, 45, 60, 80, 100, 120, 140, 160, 180, 200, 220};
    if (noAB) {
      nl = 1;
      nt = 1;
    }
    for (int a = 0; a < nl; a++) {
      for (int b = 0; b < nt; b++) {
        I lam = rat(LAM[a], 100), T = rat(TT[b], 1000), pi = lam / NN, qq = one - pi;
        if (pi.b >= 1) continue;
        I q2 = ipow(qq, N - 2), q1 = ipow(qq, N - 1), qN = ipow(qq, N);
        I kp = (one - q2) / I(N - 2), cM = q2 - I(2) * kp;
        if (cM.a < 0) continue;
        I t1 = I(2) * T - T * T, t2 = I(2) * T * T;
        I G = seg(TG, 0, NN * qN);
        I mv = one - (lam + G) / NN - I(4) * T + I(4) * T * T;
        if (mv.a < 0) continue;  // 2-cell move condition
        CA c;
        c.lam = lam;
        c.QN = qN;
        c.cw = t2 * NN * kp - t1;
        c.cn = t2 * cM;
        c.sy = NN * (t1 * q1 - t2 * (cM + kp));
        if (c.sy.a < 0) continue;
        A.push_back(c);
      }
    }
    if (!noAB) {
      for (int b = 0; b < nt; b++) {
        I T = rat(TT[b], 1000), t1 = I(2) * T - T * T, t2 = I(2) * T * T;
        I mv = one - seg(TH, 1, NN) / NN - I(2) * t1 + t2 * (one - nb);
        if (mv.a < 0) continue;
        CB c;
        c.T1 = t1;
        c.T2 = t2;
        c.sy = NN * (t1 - t2 * (one - nb));
        if (c.sy.a <= 0 && TT[b] > 0) continue;
        c.cv = I(0.5) - t2 * NN * nb;
        c.c0 = t2;
        B.push_back(c);
      }
    }

    double e0 = 0, W1 = 0;
    for (double w = 1.0; w > 1e-3; w *= 0.9) {
      I s(0);
      for (int j = 0; j < K; j++) {
        double sl = min(1.0, (I(2) * r[j] * NN * (I(2) - I(w))).a);
        s = s + q[j] * (I(k[j]) / NN + r[j] +
                        (one - I(sl) / I(2)) * ipow(I(w), k[j] - 1) * ipow(I(0.5), k[j]));
      }
      if ((P2 * s).b <= 1) {
        W1 = w;
        break;
      }
    }
    if (ok && W1 == 0) {
      ok = false;
      why = "tiny";
    }

    struct Bx {
      double e1, e2, u1, u2;
    };
    vector<Bx> st;
    if (ok) st.push_back({e0, P2.b, 0, (double)N});
    long nbx = 0;
    Bx f0{0, 0, 0, 0};
    double worst = 9;
    while (ok && !st.empty()) {
      Bx b = st.back();
      st.pop_back();
      if (++nbx > maxbox) {
        ok = false;
        why = "maxbox";
        f0 = b;
        break;
      }
      I E(b.e1, b.e2), U(b.u1, b.u2);
      I W = P - E;
      if (W.b <= W1) continue;
      if (W.a < 0) W.a = 0;
      I x = W / NN, f = one - x;
      bool closed = false;
      double y = 0;
      if (b.u2 < b.e1) continue;  // U >= eta
      y = max(y, (I(2) - W - I(2) * U / NN).a);
      double Wl = W.a, Wh = W.b;
      I fh(up(f.b));
      I U2(b.u2), U1(b.u1);
      double lastl = -1;
      I g0(0);
      for (auto& c : A) {
        if (c.lam.b != lastl) {
          g0 = fh * (c.lam + seg(TG, 0, U2 * c.QN / fh));
          lastl = c.lam.b;
        }
        I R = g0 + c.cn * (NN - U1);
        double cwU = max((c.cw * I(Wl)).b, (c.cw * I(Wh)).b);
        double Ru = up(R.b + cwU);
        double df = dn(b.e1 - Ru);
        if (df > 0) {
          if (c.sy.a <= 1e-9) {
            closed = true;
            break;
          }
          y = max(y, (I(df) / c.sy).a);
        }
      }
      if (closed) continue;
      if (!B.empty()) {
        double yb = 1e9;
        double Vm = min(1.0, b.u2);
        int nv = (b.e2 - b.e1) < 0.02 ? 64 : 16;
        I h0 = fh * seg(TH, 1, U2 / fh);
        for (int v = 0; v < nv && yb > y; v++) {
          double v1 = Vm * v / nv, v2 = v == nv - 1 ? Vm : Vm * (v + 1) / nv;
          double yv = 0;
          for (auto& c : B) {
            I Vt(max((c.cv * I(v1)).b, (c.cv * I(v2)).b));
            I R = h0 + Vt - c.T1 * I(Wl) + c.c0 * ((one - nb) * (NN - U1) + NN * nb);
            double df = dn(b.e1 - R.b);
            if (df > 0) {
              if (c.sy.a <= 1e-9) {
                yv = 1e9;
                break;
              }
              yv = max(yv, (I(df) / c.sy).a);
            }
          }
          yb = min(yb, yv);
        }
        y = max(y, yb);
        if (yb >= 1e8) continue;
      }
      double o = min((one - (I(Wl) + U1) / NN - I(max(0.0, dn(y - x.b)))).b,
                     ((one - one / NN) * I(Wh) / I(2)).b);
      if (o < 0) continue;
      double D = (I(2) * U1 / NN + I(y)).a;
      I C(0);
      I ml = one - I(Wh) / NN;
      o = min(o, ml.a);
      for (int j = 0; j < K; j++) {
        double s = min(1.0, (I(2) * r[j] * NN * I(D)).a);
        I ch(min(0.5, (r[j] * I(Wh)).b));
        I mk = ipow(I(ml.a), k[j]), ok_ = ipow(I(o), k[j]);
        C = C + q[j] * (one - I(mk.a) * (one - ch) +
                        I(max(0.0, (one - I(s) / I(2) - ch).b)) * I(ok_.b));
      }
      double rhs = (one - I(b.e2) / P1).a;
      if (C.b <= rhs) {
        worst = min(worst, rhs - C.b);
        continue;
      }
      if (max((b.e2 - b.e1), (b.u2 - b.u1) / (1 + b.u1)) < 1e-5) {
        ok = false;
        why = "point";
        f0 = b;
        break;
      }
      if ((b.e2 - b.e1) * 1.0 >= (b.u2 - b.u1) / (1 + b.u1) * 0.6) {
        double m = (b.e1 + b.e2) / 2;
        st.push_back({b.e1, m, b.u1, b.u2});
        st.push_back({m, b.e2, b.u1, b.u2});
      } else {
        double m = b.u2 > 4 * (b.u1 + 1) ? sqrt((b.u1 + 1) * (b.u2 + 1)) - 1 : (b.u1 + b.u2) / 2;
        st.push_back({b.e1, b.e2, b.u1, m});
        st.push_back({b.e1, b.e2, m, b.u2});
      }
    }
    printf("%d %.5f %.5f %s %ld e0=%.3f W1=%.3f %s eta=%.9f U=%.9f\n", N, P1.a, P2.b,
           ok ? "OK" : "FAIL", nbx, e0, W1, why, f0.e1, f0.u1);
    fflush(stdout);
  }
  return 0;
}
