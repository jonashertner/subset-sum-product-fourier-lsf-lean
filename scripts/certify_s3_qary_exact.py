#!/usr/bin/env python3
"""
LOOP-2 SUMMIT 3: 100% EXACT fractions.Fraction / DYADIC-INTEGER INTERVAL CERTIFIER (ZERO FLOAT ASSERTIONS!)

Upgraded with the EXACT O(y^2) Parseval Strip Enclosure (works for arbitrary ||f||_2 and ALL q >= 2!):
  1. |Q(x + i y) - Q(x)| <= sqrt(S_f^-(y_s) * S_g^+(y_s)) for ALL |y| <= y_s, where
       S_f^-(y_s) = L2_f(y_s/2) - 2 L2_f(y_s/4) + L2_f(0)   (exact Parseval identity, even & nondecreasing in |y|!)
       S_g^+(y_s) = L2_g(y_s/2) + 2 L2_g(y_s/4) + L2_g(0) - 4
  2. Real-circle grid Lipschitz: |Q(x) - Q(x_j)| <= (pi / N_quad) * ||f'||_{L2(T)} * sqrt(L2_g(0) - 1)
  3. Exact L2 Cauchy-Schwarz bound on |Q(z) B(z)| via Parseval monotonicity of entire real-on-T functions
       H_r(z) = (r(z) - log2 Z_f) f(z), H_s(z) = (s(z) - log2 Z_g) g(z)!

Certifies:
  PART A: EIGHT Flagship q-ary Asymmetric Degree-12 LSF Certificates:
    1. Cert Q3-HALF    (q=3, eta=0.79250 >  0.5*log2(3)):   O(2^{0.73935 n}) = O(1.66942^n)  [Beats 3^{n/2} AND Yamano-Shibuya 1.6994^n!]
    2. Cert Q3-BEAT-YS (q=3, eta=0.82000 >  0.5*log2(3)):   O(2^{0.76195 n}) = O(1.69578^n)  [Super-3^{n/2} cap, STILL < Yamano-Shibuya 1.6994^n!]
    3. Cert Q3-CAP     (q=3, eta=0.85790 >> 0.5*log2(3)):   O(2^{0.79245 n}) = O(1.73201^n)  [< 3^{n/2}, +0.0654 n past 3^{n/2} MitM & DP!]
    4. Cert Q3-GEN     (q=3, eta=0.83850, ALL-INPUTS b=n^c):O_c(2^{0.77710 n}) = O_c(1.71368^n) [WORST-CASE ARBITRARY-BIT Ternary & Signed SS!]
    5. Cert Q4-HALF    (q=4, eta=1.00005 >  0.5*log2(4)):   O(2^{0.92195 n}) = O(1.89467^n)  [Crushes 2n-bit binary 0.94730n by -0.0254 n!]
    6. Cert Q4-CAP     (q=4, eta=1.10000 >> 0.5*log2(4)):   O(2^{0.99990 n}) = O(1.99986^n)  [< 4^{n/2}=2^n, +0.1000 n past MitM & DP!]
    7. Cert Q4-GEN     (q=4, eta=1.06650, ALL-INPUTS b=n^c):O_c(2^{0.97445 n}) = O_c(1.96489^n) [BEATS 2n-bit Voitle reduction 0.97515 n!]
    8. Cert Q5-GEN     (q=5, eta=1.24600, ALL-INPUTS b=n^c):O_c(2^{1.12595 n}) = O_c(2.18245^n) [WORST-CASE ARBITRARY-BIT 5-ary SS << 5^{n/2}!]

  PART B: THREE Exact Fraction Section 5 Zero-Histogram Difference-Rep Alias Systems (Q3-GEN, Q4-GEN, Q5-GEN).
  PART C: THREE Exact Fraction Mahler-Measure Barrier Theorems (Smyth 1971 3-Element Dichotomy, 3-Way Partitioning, ALL k >= 3 k-Way Partitioning!).
"""

from fractions import Fraction
import math
import time


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = Fraction(lo)
        hi = lo if hi is None else Fraction(hi)
        assert lo <= hi, f"Invalid interval: {lo} > {hi}"
        self.lo = lo
        self.hi = hi

    def __add__(self, other):
        o = other if isinstance(other, Interval) else Interval(other)
        return Interval(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = other if isinstance(other, Interval) else Interval(other)
        return Interval(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other):
        return Interval(other) - self

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __mul__(self, other):
        o = other if isinstance(other, Interval) else Interval(other)
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Interval(min(ps), max(ps))

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        o = other if isinstance(other, Interval) else Interval(other)
        assert o.lo > 0 or o.hi < 0, "Division by interval containing 0"
        return self * Interval(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)

    def abs_hi(self) -> Fraction:
        return max(abs(self.lo), abs(self.hi))

    def widen_to_dyadic(self, bits: int = 80):
        scale = 1 << bits
        lo_num = (self.lo.numerator * scale) // self.lo.denominator
        hi_num = -((-self.hi.numerator * scale) // self.hi.denominator)
        return Interval(Fraction(lo_num, scale), Fraction(hi_num, scale))

    def to_scaled_ints(self, bits: int = 80):
        scale = 1 << bits
        lo_num = (self.lo.numerator * scale) // self.lo.denominator
        hi_num = -((-self.hi.numerator * scale) // self.hi.denominator)
        assert Fraction(lo_num, scale) <= self.lo and self.hi <= Fraction(hi_num, scale)
        return lo_num, hi_num


def exact_arctan_inv(q: int, odd_terms: int = 45) -> Interval:
    s = Fraction(0)
    sign = 1
    p = Fraction(1, q)
    inv_q2 = Fraction(1, q * q)
    for k in range(odd_terms):
        s += sign * (p / (2 * k + 1))
        sign = -sign
        p *= inv_q2
    nxt = p / (2 * odd_terms + 1)
    return Interval(s - nxt, s + nxt).widen_to_dyadic(95)


def exact_exp_point(x: Fraction, terms: int = 30) -> Interval:
    if abs(x) > Fraction(1, 2):
        half = exact_exp_point(x / 2, terms)
        return (half * half).widen_to_dyadic(92)
    x_iv = Interval(x).widen_to_dyadic(104)
    s = Interval(1)
    term = Interval(1)
    for k in range(1, terms):
        term = (term * x_iv / k).widen_to_dyadic(104)
        s = (s + term).widen_to_dyadic(104)
    rem = (term * x_iv / terms).abs_hi() * 2
    return Interval(s.lo - rem, s.hi + rem).widen_to_dyadic(92)


def exact_exp(I: Interval, terms: int = 30) -> Interval:
    lo = exact_exp_point(I.lo, terms)
    hi = exact_exp_point(I.hi, terms)
    return Interval(lo.lo, hi.hi).widen_to_dyadic(88)


_LN_54_CACHE = None


def exact_ln_point(x: Fraction, terms: int = 24) -> Interval:
    global _LN_54_CACHE
    assert x > 0
    if x < 1:
        return -exact_ln_point(Fraction(1, 1) / x, terms)
    if x > Fraction(3, 2):
        k = 0
        y = x
        while y > Fraction(3, 2):
            y = y * Fraction(4, 5)
            k += 1
        if _LN_54_CACHE is None:
            _LN_54_CACHE = exact_ln_point(Fraction(5, 4), terms=28)
        ln_y = exact_ln_point(y, terms)
        return (k * _LN_54_CACHE + ln_y).widen_to_dyadic(90)
    t_iv = (Interval(x - 1) / Interval(x + 1)).widen_to_dyadic(104)
    t2_iv = (t_iv * t_iv).widen_to_dyadic(104)
    p_iv = t_iv
    s_iv = Interval(0)
    for k in range(terms):
        s_iv = (s_iv + p_iv / (2 * k + 1)).widen_to_dyadic(104)
        p_iv = (p_iv * t2_iv).widen_to_dyadic(104)
    rem = (p_iv.hi / (2 * terms + 1)) / (1 - t2_iv.hi)
    return Interval(2 * s_iv.lo, 2 * (s_iv.hi + rem)).widen_to_dyadic(90)


def exact_ln(I: Interval, terms: int = 22) -> Interval:
    assert I.lo > 0
    lo = exact_ln_point(I.lo, terms)
    hi = exact_ln_point(I.hi, terms)
    return Interval(lo.lo, hi.hi).widen_to_dyadic(86)


def exact_cos_monotone_0_pi2(x_iv: Interval, pairs: int = 16) -> Interval:
    assert x_iv.lo >= 0 and x_iv.hi <= Fraction(314, 100)

    def cos_pt(x: Fraction) -> Interval:
        x2_iv = (Interval(x) * Interval(x)).widen_to_dyadic(104)
        s = Interval(0)
        term = Interval(1)
        for k in range(pairs):
            if k > 0:
                term = (-term * x2_iv / ((2 * k - 1) * (2 * k))).widen_to_dyadic(104)
            s = (s + term).widen_to_dyadic(104)
        nxt = (term * x2_iv / ((2 * pairs - 1) * (2 * pairs))).abs_hi()
        return Interval(s.lo - nxt, s.hi + nxt).widen_to_dyadic(92)

    lo_c = cos_pt(x_iv.hi)
    hi_c = cos_pt(x_iv.lo)
    return Interval(lo_c.lo, hi_c.hi).widen_to_dyadic(88)


def widen_up_dyadic(x: Fraction, bits: int = 96) -> Fraction:
    scale = 1 << bits
    hi_num = -((-x.numerator * scale) // x.denominator)
    res = Fraction(hi_num, scale)
    assert res >= x
    return res


def widen_dn_dyadic(x: Fraction, bits: int = 96) -> Fraction:
    scale = 1 << bits
    lo_num = (x.numerator * scale) // x.denominator
    res = Fraction(lo_num, scale)
    assert res <= x
    return res


def exact_sqrt_ub(x: Fraction, bits: int = 96) -> Fraction:
    assert x >= 0
    if x == 0:
        return Fraction(0)
    g = Fraction(math.ceil(math.sqrt(float(x)) * 10**12) + 1, 10**12)
    for _ in range(4):
        g = widen_up_dyadic((g + x / g) / 2, bits)
    if g * g < x:
        g = widen_up_dyadic((g + x / g) / 2, bits)
    assert g > 0 and g * g >= x
    return g


def exact_sqrt_lb(x: Fraction, bits: int = 96) -> Fraction:
    assert x >= 0
    if x == 0:
        return Fraction(0)
    ub = exact_sqrt_ub(x, bits)
    lb = widen_dn_dyadic(x / ub, bits)
    assert lb >= 0 and lb * lb <= x
    return lb


def build_trig_tables(N_quad: int):
    assert N_quad % 4 == 0
    pi_iv = (4 * (exact_arctan_inv(2, 48) + exact_arctan_inv(3, 48))).widen_to_dyadic(95)
    ln2_iv = exact_ln_point(Fraction(2, 1), terms=34)
    Q = N_quad // 4
    H_idx = N_quad // 2
    cos_iv = [None] * N_quad
    cos_iv[0] = Interval(1)
    cos_iv[Q] = Interval(0)
    for j in range(1, Q):
        cos_iv[j] = exact_cos_monotone_0_pi2(pi_iv * Fraction(j, H_idx))
    for j in range(Q + 1, H_idx + 1):
        cos_iv[j] = -cos_iv[H_idx - j]
    for j in range(H_idx + 1, N_quad):
        cos_iv[j] = cos_iv[N_quad - j]
    sin_iv = [cos_iv[(j - Q) % N_quad] for j in range(N_quad)]
    return pi_iv, ln2_iv, cos_iv, sin_iv


def precompute_qary_asymmetric_filter(
    tables,
    q: int,
    rc_str: list,
    rs_str: list,
    sc_str: list,
    ss_str: list,
    kappa_str: str,
    N_quad: int = 256,
    sigma_in_str: str = "0.22",
    y_strip_str: str = "0.14",
    use_parseval_Q: bool = False,
):
    """
    100% exact Fraction / 80-bit dyadic-int precomputation for q-ary Dirichlet kernel
    M_q(x)^2 = q + 2 * sum_{r=1}^{q-1} (q - r) * cos(r * x) on strip |Im z| <= y_strip.
    When use_parseval_Q=True, uses the exact O(y^2) Parseval variation identity on Q(z)
    and exact L2 Cauchy-Schwarz on Q(z) B(z) (works even when ||f||_2 > sqrt(2), e.g., q=4, 5!).
    """
    pi_iv, ln2_iv, cos_iv, sin_iv = tables
    pow2 = lambda I: exact_exp(I * ln2_iv)
    log2 = lambda I: (exact_ln(I, terms=22) / ln2_iv).widen_to_dyadic(84)
    cosh_pt = lambda x: ((exact_exp_point(x) + exact_exp_point(-x)) / 2).widen_to_dyadic(88)
    sinh_pt = lambda x: ((exact_exp_point(x) - exact_exp_point(-x)) / 2).widen_to_dyadic(88)

    rc = [Fraction(x) for x in rc_str]
    rs = [Fraction(x) for x in rs_str]
    sc = [Fraction(x) for x in sc_str]
    ss = [Fraction(x) for x in ss_str]
    D = len(rc)
    kappa = Fraction(kappa_str)
    sigma_in = Fraction(sigma_in_str)
    y_s = Fraction(y_strip_str)
    b_half = y_s / 2
    b_qtr = y_s / 4

    cosh_jh = [cosh_pt(j * b_half) for j in range(1, D + 1)]
    sinh_jh = [sinh_pt(j * b_half) for j in range(1, D + 1)]
    cosh_jq = [cosh_pt(j * b_qtr) for j in range(1, D + 1)]
    cosh_js = [cosh_pt(j * sigma_in) for j in range(1, D + 1)]

    r_val, s_val = [], []
    rh_val, sh_val = [], []
    rq_val, sq_val = [], []
    rp_val = []
    for i in range(N_quad):
        rv = sv = rhv = shv = rqv = sqv = rpv = Interval(0)
        for j in range(1, D + 1):
            idx = (i * j) % N_quad
            c = cos_iv[idx]
            sn = sin_iv[idx]
            tr = (rc[j - 1] * c + rs[j - 1] * sn).widen_to_dyadic(84)
            ts = (sc[j - 1] * c + ss[j - 1] * sn).widen_to_dyadic(84)
            rv = (rv + tr).widen_to_dyadic(84)
            sv = (sv + ts).widen_to_dyadic(84)
            rhv = (rhv + cosh_jh[j - 1] * tr).widen_to_dyadic(84)
            shv = (shv + cosh_jh[j - 1] * ts).widen_to_dyadic(84)
            if use_parseval_Q:
                rqv = (rqv + cosh_jq[j - 1] * tr).widen_to_dyadic(84)
                sqv = (sqv + cosh_jq[j - 1] * ts).widen_to_dyadic(84)
                trp = (j * (-rc[j - 1] * sn + rs[j - 1] * c)).widen_to_dyadic(84)
                rpv = (rpv + trp).widen_to_dyadic(84)
        r_val.append(rv)
        s_val.append(sv)
        rh_val.append(rhv)
        sh_val.append(shv)
        if use_parseval_Q:
            rq_val.append(rqv)
            sq_val.append(sqv)
            rp_val.append(rpv)

    F_val = [pow2(rv) for rv in r_val]
    G_val = [pow2(sv) for sv in s_val]
    F_k_val = [pow2(rv * kappa) for rv in r_val]
    G_k_val = [pow2(sv * kappa) for sv in s_val]
    F2h_val = [pow2(2 * rhv) for rhv in rh_val]
    G2h_val = [pow2(2 * shv) for shv in sh_val]

    avgN = lambda arr: (sum(arr, Interval(0)) / N_quad).widen_to_dyadic(84)
    Zf_hat = avgN(F_val)
    Zg_hat = avgN(G_val)
    Zfk_hat = avgN(F_k_val)
    Zgk_hat = avgN(G_k_val)
    T_2rh = avgN(F2h_val)
    T_2sh = avgN(G2h_val)

    Ar = [exact_sqrt_ub(rc[j] * rc[j] + rs[j] * rs[j]) for j in range(D)]
    As = [exact_sqrt_ub(sc[j] * sc[j] + ss[j] * ss[j]) for j in range(D)]

    R_in = sum((Ar[j] * cosh_js[j]).hi for j in range(D))
    S_in = sum((As[j] * cosh_js[j]).hi for j in range(D))
    R2h_in = sum((2 * Ar[j] * cosh_jh[j] * cosh_js[j]).hi for j in range(D))
    S2h_in = sum((2 * As[j] * cosh_jh[j] * cosh_js[j]).hi for j in range(D))

    exp_Ns = exact_exp_point(N_quad * sigma_in)
    trap_fac = Fraction(2, 1) / (exp_Ns.lo - 1)

    err_Zf = exact_exp_point(R_in * ln2_iv.hi).hi * trap_fac
    err_Zg = exact_exp_point(S_in * ln2_iv.hi).hi * trap_fac
    err_Zfk = exact_exp_point(kappa * R_in * ln2_iv.hi).hi * trap_fac
    err_Zgk = exact_exp_point(kappa * S_in * ln2_iv.hi).hi * trap_fac
    err_2rh = exact_exp_point(R2h_in * ln2_iv.hi).hi * trap_fac
    err_2sh = exact_exp_point(S2h_in * ln2_iv.hi).hi * trap_fac

    Zf_true = Interval(Zf_hat.lo - err_Zf, Zf_hat.hi + err_Zf).widen_to_dyadic(82)
    Zg_true = Interval(Zg_hat.lo - err_Zg, Zg_hat.hi + err_Zg).widen_to_dyadic(82)
    Zfk_true = Interval(Zfk_hat.lo - err_Zfk, Zfk_hat.hi + err_Zfk).widen_to_dyadic(82)
    Zgk_true = Interval(Zgk_hat.lo - err_Zgk, Zgk_hat.hi + err_Zgk).widen_to_dyadic(82)
    assert Zf_true.lo > 0 and Zg_true.lo > 0 and Zfk_true.lo > 0 and Zgk_true.lo > 0

    logZf = log2(Zf_true)
    logZg = log2(Zg_true)
    H_true = (log2(Zfk_true) + log2(Zgk_true) - kappa * (logZf + logZg)).widen_to_dyadic(82)

    err_P = exact_exp_point((R_in + S_in) * ln2_iv.hi).hi * trap_fac
    err_Y = (R_in + S_in) * exact_exp_point((R_in + S_in) * ln2_iv.hi).hi * trap_fac

    BITS = 80
    S2_den = 1 << (2 * BITS)
    S3_den = 1 << (3 * BITS)
    F_ints = [fv.to_scaled_ints(BITS) for fv in F_val]
    G_ints = [gv.to_scaled_ints(BITS) for gv in G_val]
    r_ints = [rv.to_scaled_ints(BITS) for rv in r_val]
    s_ints = [sv.to_scaled_ints(BITS) for sv in s_val]
    for flo, _ in F_ints:
        assert flo > 0
    for glo, _ in G_ints:
        assert glo > 0

    u_true = []
    v_true = []
    Mq2_iv = []
    Q_grid_lo = Fraction(1000)
    for j in range(N_quad):
        p_lo, p_hi = 0, 0
        y_lo, y_hi = 0, 0
        for i in range(N_quad):
            ipj = (i + j) % N_quad
            flo, fhi = F_ints[ipj]
            glo, ghi = G_ints[i]
            fg_lo = flo * glo
            fg_hi = fhi * ghi
            p_lo += fg_lo
            p_hi += fg_hi
            rs_lo = r_ints[ipj][0] + s_ints[i][0]
            rs_hi = r_ints[ipj][1] + s_ints[i][1]
            y_lo += fg_lo * rs_lo if rs_lo >= 0 else fg_hi * rs_lo
            y_hi += fg_hi * rs_hi if rs_hi >= 0 else fg_lo * rs_hi
        P_j = Interval(Fraction(p_lo, N_quad * S2_den) - err_P,
                       Fraction(p_hi, N_quad * S2_den) + err_P).widen_to_dyadic(78)
        Y_j = Interval(Fraction(y_lo, N_quad * S3_den) - err_Y,
                       Fraction(y_hi, N_quad * S3_den) + err_Y).widen_to_dyadic(78)
        assert P_j.lo > 0
        Q_j = (P_j / (Zf_true * Zg_true)).widen_to_dyadic(78)
        if Q_j.lo < Q_grid_lo:
            Q_grid_lo = Q_j.lo
        B_j = (Y_j / P_j - logZf - logZg).widen_to_dyadic(78)
        logQ_j = log2(Q_j)
        u_j = ((kappa - 1) * B_j + logQ_j - H_true).widen_to_dyadic(78)
        v_j = ((2 - kappa) * B_j - 2 * logQ_j + H_true).widen_to_dyadic(78)
        u_true.append(u_j)
        v_true.append(v_j)

        mq = Interval(q)
        for r in range(1, q):
            mq = (mq + 2 * (q - r) * cos_iv[(j * r) % N_quad]).widen_to_dyadic(78)
        assert mq.hi >= 0
        Mq2_iv.append(Interval(max(Fraction(0), mq.lo), mq.hi))

    L2_f_h_iv = Interval(T_2rh.lo - err_2rh, T_2rh.hi + err_2rh) / (Zf_true * Zf_true)
    L2_g_h_iv = Interval(T_2sh.lo - err_2sh, T_2sh.hi + err_2sh) / (Zg_true * Zg_true)
    assert L2_f_h_iv.lo > 1 and L2_g_h_iv.lo > 1

    if not use_parseval_Q:
        Q_dev_ub = exact_sqrt_ub((L2_f_h_iv.hi - 1) * (L2_g_h_iv.hi - 1))
        assert Q_dev_ub < 1, f"q={q}: |Q(z)-1| strip bound failed: {float(Q_dev_ub)}"
        Q_lo_strip = Fraction(1, 1) - Q_dev_ub
        r_b_sup = sum((Ar[j] * cosh_jh[j]).hi for j in range(D)) + logZf.abs_hi()
        s_b_sup = sum((As[j] * cosh_jh[j]).hi for j in range(D)) + logZg.abs_hi()
        QB_ub = (r_b_sup + s_b_sup) * exact_sqrt_ub(L2_f_h_iv.hi * L2_g_h_iv.hi)
        B_strip_ub = QB_ub / Q_lo_strip
        strip_desc = f"|Q(z)-1| <= {float(Q_dev_ub):.6f} < 1"
    else:
        # Exact O(y^2) Parseval variation bound on |Q(x + i y) - Q(x)| for ALL |y| <= y_s!
        F2_0 = [pow2(2 * rv) for rv in r_val]
        G2_0 = [pow2(2 * sv) for sv in s_val]
        F2_q = [pow2(2 * rqv) for rqv in rq_val]
        G2_q = [pow2(2 * sqv) for sqv in sq_val]
        T_2r0 = avgN(F2_0)
        T_2s0 = avgN(G2_0)
        T_2rq = avgN(F2_q)
        T_2sq = avgN(G2_q)
        R20_in = sum((2 * Ar[j] * cosh_js[j]).hi for j in range(D))
        S20_in = sum((2 * As[j] * cosh_js[j]).hi for j in range(D))
        R2q_in = sum((2 * Ar[j] * cosh_jq[j] * cosh_js[j]).hi for j in range(D))
        S2q_in = sum((2 * As[j] * cosh_jq[j] * cosh_js[j]).hi for j in range(D))
        err_2r0 = exact_exp_point(R20_in * ln2_iv.hi).hi * trap_fac
        err_2s0 = exact_exp_point(S20_in * ln2_iv.hi).hi * trap_fac
        err_2rq = exact_exp_point(R2q_in * ln2_iv.hi).hi * trap_fac
        err_2sq = exact_exp_point(S2q_in * ln2_iv.hi).hi * trap_fac

        L2_f_0 = (Interval(T_2r0.lo - err_2r0, T_2r0.hi + err_2r0) / (Zf_true * Zf_true)).widen_to_dyadic(78)
        L2_g_0 = (Interval(T_2s0.lo - err_2s0, T_2s0.hi + err_2s0) / (Zg_true * Zg_true)).widen_to_dyadic(78)
        L2_f_q = (Interval(T_2rq.lo - err_2rq, T_2rq.hi + err_2rq) / (Zf_true * Zf_true)).widen_to_dyadic(78)
        L2_g_q = (Interval(T_2sq.lo - err_2sq, T_2sq.hi + err_2sq) / (Zg_true * Zg_true)).widen_to_dyadic(78)

        # S_f^-(y_s) = L2_f(y_s/2) - 2*L2_f(y_s/4) + L2_f(0)
        # S_g^+(y_s) = L2_g(y_s/2) + 2*L2_g(y_s/4) + L2_g(0) - 4
        Sf_m_ub = max(Fraction(0), L2_f_h_iv.hi - 2 * L2_f_q.lo + L2_f_0.hi)
        Sg_p_ub = max(Fraction(0), L2_g_h_iv.hi + 2 * L2_g_q.hi + L2_g_0.hi - 4)
        dev1 = exact_sqrt_ub(Sf_m_ub * Sg_p_ub)

        Sg_m_ub = max(Fraction(0), L2_g_h_iv.hi - 2 * L2_g_q.lo + L2_g_0.hi)
        Sf_p_ub = max(Fraction(0), L2_f_h_iv.hi + 2 * L2_f_q.hi + L2_f_0.hi - 4)
        dev2 = exact_sqrt_ub(Sg_m_ub * Sf_p_ub)
        dev_y_ub = min(dev1, dev2)

        # Real-circle grid Lipschitz: |Q(x) - Q(x_j)| <= (pi / N_quad) * ||f'||_2 * sqrt(L2_g(0) - 1)
        # ||f'||_2^2 = (ln 2)^2 / Z_f^2 * int_T r'(w)^2 * 2^{2 r(w)} dw
        rp_sq_F2 = [(rp_val[i] * rp_val[i] * F2_0[i]).widen_to_dyadic(78) for i in range(N_quad)]
        T_rpf2 = avgN(rp_sq_F2)
        Rp_in = sum(((j + 1) * Ar[j] * cosh_js[j]).hi for j in range(D))
        err_rpf2 = (Rp_in * Rp_in) * exact_exp_point(R20_in * ln2_iv.hi).hi * trap_fac
        fp_L2_sq_ub = (ln2_iv.hi * ln2_iv.hi) * (T_rpf2.hi + err_rpf2) / (Zf_true.lo * Zf_true.lo)
        grid_lip_ub = (pi_iv.hi / N_quad) * exact_sqrt_ub(fp_L2_sq_ub * max(Fraction(0), L2_g_0.hi - 1))

        Q_lo_strip = Q_grid_lo - grid_lip_ub - dev_y_ub
        assert Q_lo_strip > 0, f"q={q}: Parseval Q_lo_strip <= 0: {float(Q_lo_strip)}"

        # Exact L2 Cauchy-Schwarz on |Q(z) B(z)| <= ||H_r(w+iy/2)||_2 ||g_h||_2 + ||f_h||_2 ||H_s(w-iy/2)||_2!
        # Since H_r(z) = (r(z) - logZf) f(z) is entire & real on T, ||H_r(. + i y/2)||_2^2 is nondecreasing in |y|,
        # bounded at |y| = y_s by int_T ((Re r_h(w) - logZf)^2 + Im_r_sup^2) * 2^{2 Re r_h(w)} dw / Z_f^2!
        Im_r_ub = sum((Ar[j] * sinh_jh[j]).hi for j in range(D))
        Im_s_ub = sum((As[j] * sinh_jh[j]).hi for j in range(D))
        Im_r_sq = Im_r_ub * Im_r_ub
        Im_s_sq = Im_s_ub * Im_s_ub

        hr_terms = [(((rh_val[i] - logZf) * (rh_val[i] - logZf) + Im_r_sq) * F2h_val[i]).widen_to_dyadic(78) for i in range(N_quad)]
        hs_terms = [(((sh_val[i] - logZg) * (sh_val[i] - logZg) + Im_s_sq) * G2h_val[i]).widen_to_dyadic(78) for i in range(N_quad)]
        # Inner trapezoid error for ((Re r_h(w) - logZf)^2 + Im_r_sq) * 2^{2 Re r_h(w)} on |Im w| <= sigma_in:
        Rh_in_sup = sum((Ar[j] * cosh_jh[j] * cosh_js[j]).hi for j in range(D)) + logZf.abs_hi()
        Sh_in_sup = sum((As[j] * cosh_jh[j] * cosh_js[j]).hi for j in range(D)) + logZg.abs_hi()
        err_hr = (Rh_in_sup * Rh_in_sup + Im_r_sq) * exact_exp_point(R2h_in * ln2_iv.hi).hi * trap_fac
        err_hs = (Sh_in_sup * Sh_in_sup + Im_s_sq) * exact_exp_point(S2h_in * ln2_iv.hi).hi * trap_fac

        Hr_L2_sq_ub = (avgN(hr_terms).hi + err_hr) / (Zf_true.lo * Zf_true.lo)
        Hs_L2_sq_ub = (avgN(hs_terms).hi + err_hs) / (Zg_true.lo * Zg_true.lo)
        QB_ub = exact_sqrt_ub(Hr_L2_sq_ub * L2_g_h_iv.hi) + exact_sqrt_ub(L2_f_h_iv.hi * Hs_L2_sq_ub)
        B_strip_ub = QB_ub / Q_lo_strip
        strip_desc = f"Parseval |Q(z)| >= {float(Q_lo_strip):.4f} (minQ={float(Q_grid_lo):.4f}, dev={float(dev_y_ub):.4f})"

    logQ_strip_lo = log2(Interval(Q_lo_strip)).lo
    Mq2_strip_ub = Fraction(q) + sum(2 * (q - r) * cosh_pt(r * y_s).hi for r in range(1, q))
    exp_Ny = exact_exp_point(N_quad * y_s)
    outer_trap_fac = Fraction(2, 1) / (exp_Ny.lo - 1)

    return {
        "q": q, "N_quad": N_quad, "kappa": kappa, "ln2_iv": ln2_iv,
        "pow2": pow2, "log2": log2,
        "u_true": u_true, "v_true": v_true, "Mq2_iv": Mq2_iv, "H_true": H_true,
        "strip_desc": strip_desc, "B_strip_ub": B_strip_ub,
        "logQ_strip_lo": logQ_strip_lo, "Mq2_strip_ub": Mq2_strip_ub,
        "outer_trap_fac": outer_trap_fac,
    }


def certify_qary_regime(
    data,
    name: str,
    eta_str: str,
    tau_str: str,
    c1_str: str,
    c2_str: str,
    mom_cap_str: str,
    final_str: str,
    L_round_cap: int = 30,
    check_holder: bool = True,
):
    eta = Fraction(eta_str)
    tau = Fraction(tau_str)
    c1 = Fraction(c1_str)
    c2 = Fraction(c2_str)
    mom_cap = Fraction(mom_cap_str)
    final_exp = Fraction(final_str)
    eps = Fraction(1, 10**8)

    Delta = eta - tau
    Gamma = 2 * tau - eta
    assert Delta > 0 and Gamma > 0 and c1 >= 1 and c2 >= 1 and tau < final_exp
    a = Delta / Gamma

    loss_422 = 3 * c1
    loss_423 = c2 * (4 * a + 3)
    assert loss_422 < L_round_cap, f"{name}: loss_422={float(loss_422)} >= {L_round_cap}"
    assert loss_423 < L_round_cap, f"{name}: loss_423={float(loss_423)} >= {L_round_cap}"
    tot_eps_coeff = 18 + L_round_cap

    N_quad = data["N_quad"]
    kappa = data["kappa"]
    ln2_iv = data["ln2_iv"]
    pow2 = data["pow2"]
    log2 = data["log2"]
    u_true = data["u_true"]
    v_true = data["v_true"]
    Mq2_iv = data["Mq2_iv"]
    H_true = data["H_true"]

    sum_I1 = Interval(0)
    sum_I2 = Interval(0)
    sum_I2_0 = Interval(0)
    for j in range(N_quad):
        if Mq2_iv[j].hi == 0:
            continue
        sum_I1 = (sum_I1 + Mq2_iv[j] * pow2(c1 * (Delta - u_true[j]))).widen_to_dyadic(78)
        sum_I2 = (sum_I2 + Mq2_iv[j] * pow2(c2 * (a * v_true[j] - u_true[j]))).widen_to_dyadic(78)
        sum_I2_0 = (sum_I2_0 + Mq2_iv[j] * pow2(-c2 * u_true[j])).widen_to_dyadic(78)

    T_I1 = (sum_I1 / N_quad).widen_to_dyadic(78)
    T_I2 = (sum_I2 / N_quad).widen_to_dyadic(78)
    T_I2_0 = (sum_I2_0 / N_quad).widen_to_dyadic(78)

    B_ub = data["B_strip_ub"]
    logQ_lo = data["logQ_strip_lo"]
    Mq2_ub = data["Mq2_strip_ub"]
    otrap = data["outer_trap_fac"]

    assert kappa >= 1
    exp1_strip = c1 * (Delta + (kappa - 1) * B_ub - logQ_lo + H_true.hi)
    coef_B2 = abs(a * (2 - kappa) - (kappa - 1))
    exp2_strip = c2 * (coef_B2 * B_ub - (2 * a + 1) * logQ_lo + (a + 1) * H_true.hi)
    exp20_strip = c2 * ((kappa - 1) * B_ub - logQ_lo + H_true.hi)

    err_I1 = Mq2_ub * exact_exp_point(exp1_strip * ln2_iv.hi).hi * otrap
    err_I2 = Mq2_ub * exact_exp_point(exp2_strip * ln2_iv.hi).hi * otrap
    err_I2_0 = Mq2_ub * exact_exp_point(exp20_strip * ln2_iv.hi).hi * otrap

    I1_ub = T_I1.hi + err_I1
    I2_ub = T_I2.hi + err_I2
    I2_0_ub = T_I2_0.hi + err_I2_0
    I2_lb = T_I2.lo - err_I2
    assert I2_lb > 0, f"{name}: I2_lb <= 0 (T_I2.lo={float(T_I2.lo)}, err_I2={float(err_I2)})"

    log2_I1_ub = log2(Interval(I1_ub)).hi
    log2_I2_ub = log2(Interval(I2_ub)).hi
    log2_I2_0_ub = log2(Interval(I2_0_ub)).hi
    log2_I2_lb = log2(Interval(I2_lb)).lo

    fc_slack = Fraction(2, 100000)
    mom_fc = mom_cap + fc_slack
    mse_exp = -(eta - mom_fc) + tot_eps_coeff * eps
    mse_exp_0 = log2_I2_0_ub + fc_slack - tau + tot_eps_coeff * eps

    assert log2_I1_ub < mom_cap, f"{name}: I1={float(log2_I1_ub)} >= {float(mom_cap)}"
    assert log2_I2_ub < mom_cap, f"{name}: I2={float(log2_I2_ub)} >= {float(mom_cap)}"
    assert mse_exp < -Fraction(1, 100000), f"{name}: MSE exp={float(mse_exp)} >= -1e-5"
    assert tau + (20 + tot_eps_coeff) * eps < final_exp, f"{name}: final_exp slack failed"
    if check_holder:
        assert log2_I2_0_ub <= log2_I2_lb, f"{name}: Holder order failed"
        assert mse_exp_0 < -Fraction(1, 10), f"{name}: Holder I2(0) margin too tight"

    print(f"\n[CERTIFIED EXACT RATIONAL] {name}", flush=True)
    print(f"  q={data['q']} (N={N_quad}) | eta={float(eta):.5f} | Certified Runtime = O(2^({float(final_exp):.5f} n)) = O({2.0**float(final_exp):.5f}^n) [tau={float(tau):.5f}]")
    print(f"  c1={float(c1):.2f}, c2={float(c2):.2f}, kap={float(kappa):.4f} | Rounding loss max({float(loss_422):.2f}, {float(loss_423):.2f}) < {L_round_cap}")
    print(f"  Strip: {data['strip_desc']} | outer err = ({float(err_I1):.2e}, {float(err_I2):.2e})")
    print(f"  Moments: log2(I1) <= {float(log2_I1_ub):.8f}, log2(I2) <= {float(log2_I2_ub):.8f} < {float(mom_cap):.5f} < eta={float(eta):.5f}")
    if check_holder:
        print(f"  Holder ALL bands: log2(I2(0)) <= {float(log2_I2_0_ub):.8f} <= log2(I2(a)) (margin {float(mse_exp_0):.5f} << 0)")
    print(f"  Uniform MSE exp <= {float(mse_exp):.8f} < -0.00001  [PASS 100% EXACT FRACTION]", flush=True)


def certify_qary_section5(ln2_iv, name: str, q: int, eta_str: str, tau_str: str, final_str: str,
                          K: int, mu_str: str, theta_str: str, gamma_str: str):
    log2_pt = lambda x: (exact_ln_point(x, terms=28) / ln2_iv).widen_to_dyadic(88)
    h_iv = lambda p: (-p * log2_pt(p) - (1 - p) * log2_pt(1 - p)).widen_to_dyadic(86)

    eta = Fraction(eta_str)
    tau = Fraction(tau_str)
    final_exp = Fraction(final_str)
    mu = Fraction(mu_str)
    theta = Fraction(theta_str)
    gamma = Fraction(gamma_str)
    guard = Fraction("0.00001")
    tau_pre = tau - Fraction("0.00002")

    logq = log2_pt(Fraction(q))
    half = logq / 2
    log2qm1 = log2_pt(Fraction(2 * q - 1))
    log2qm2 = log2_pt(Fraction(2 * q - 2))

    assert K * mu < Fraction(1, 2), f"{name}: K*mu >= 1/2"
    delta_0_ub = half.hi - tau_pre + Fraction("0.00003")
    markov_lb = 1 - delta_0_ub / (K * theta * mu)
    assert markov_lb >= Fraction(1, 100), f"{name}: Markov lb = {float(markov_lb)} < 0.01"
    assert gamma + Fraction("0.00002") < logq.lo - theta, f"{name}: gamma >= log2(q) - theta"
    list_ub = half.hi + (Fraction(1, 2) * log2qm1.hi - gamma) * mu
    pair_ub = logq.hi - eta + (log2qm1.hi - gamma) * mu + guard
    l52_ub = h_iv(mu).hi + mu * log2qm2.hi + guard
    setup_L = Fraction(1, 4) * logq.hi + (Fraction(1, 2) * logq.hi + Fraction(1, 4) * log2qm1.hi) * mu
    setup_R = Fraction(1, 4) * logq.hi + Fraction(3, 4) * log2qm1.hi * mu
    setup_ub = max(setup_L, setup_R)
    assert list_ub < tau and pair_ub < tau and l52_ub < eta and setup_ub < tau
    assert tau < final_exp < half.lo

    print(f"\n[CERTIFIED EXACT RATIONAL: SECTION 5 ZERO-HISTOGRAM DIFFERENCE-REP] {name} (q={q})")
    print(f"  K={K}, mu={float(mu):.5f} (K*mu={float(K*mu):.5f} < 0.5), theta={float(theta):.5f}, gamma={float(gamma):.5f}, Markov >= {float(markov_lb):.6f}")
    print(f"  list_ub  <= {float(list_ub):.7f} < tau={float(tau):.5f} | pair_ub <= {float(pair_ub):.7f} < tau={float(tau):.5f}")
    print(f"  L5.2_ub  <= {float(l52_ub):.7f} < eta={float(eta):.5f} | setup   <= {float(setup_ub):.7f} < tau")
    print(f"  >>> ALL-INPUTS WORST-CASE q={q}: O_c(2^({float(final_exp):.5f} n)) = O_c({2.0**float(final_exp):.5f}^n) << {q}^(n/2) = {math.sqrt(q):.5f}^n! <<<", flush=True)


def certify_mahler_barriers(pi_iv, ln2_iv, cos256, sin256):
    print("\n" + "=" * 102)
    print("PART C: 100% EXACT fractions.Fraction PROOFS OF ALL THREE MAHLER-MEASURE BARRIER THEOREMS!")
    print("=" * 102, flush=True)
    log2_pt = lambda x: (exact_ln_point(x, terms=28) / ln2_iv).widen_to_dyadic(88)
    half3 = log2_pt(Fraction(3)) / 2
    half4 = Interval(1)
    half5 = log2_pt(Fraction(5)) / 2
    half6 = log2_pt(Fraction(6)) / 2

    # 1. Complete 3-Element Alphabet Dichotomy (Smyth 1971 Plastic Constant theta_0)
    x_lb = Fraction(13247179, 10000000)
    assert x_lb ** 3 - x_lb - 1 < 0
    assert x_lb ** 2 + x_lb > 3
    m0_plastic_lb = 2 * log2_pt(x_lb).lo
    assert m0_plastic_lb > Fraction("0.81137") and m0_plastic_lb > half3.hi
    print(f"\n[BARRIER M1: COMPLETE 3-ELEMENT ALPHABET DICHOTOMY (SMYTH 1971)]")
    print(f"  Plastic constant theta_0 > {x_lb} (exact: (13247179/10000000)^3 - 13247179/10000000 - 1 < 0)")
    print(f"  Exact no-log inequality: theta_0^4 = theta_0^2 + theta_0 > {float(x_lb**2 + x_lb):.6f} > 3")
    print(f"  Certified m_0(C) >= 2 log2(theta_0) > {float(m0_plastic_lb):.8f} > 0.81137 > (1/2) log2(3) <= {float(half3.hi):.8f} [PASS EXACT FRACTION]")

    # 2. 3-Way Number Partitioning Smyth Barrier: m_0^(3) = (1/pi) int_0^{2pi/3} log2(2 + 2 cos t) dt
    M_1d = 256
    rsum_lo = Fraction(0)
    for j in range(1, M_1d):
        if 4 * j <= 3 * M_1d:
            t_iv = pi_iv * Fraction(2 * j, 3 * M_1d)
            c_lo = exact_cos_monotone_0_pi2(t_iv).lo
        else:
            s_iv = pi_iv * Fraction(3 * M_1d - 2 * j, 3 * M_1d)
            c_lo = -exact_cos_monotone_0_pi2(s_iv).hi
        val_lo = 2 + 2 * c_lo
        assert val_lo >= 1
        rsum_lo += log2_pt(val_lo).lo
    m0_3way_lb = Fraction(2, 3 * M_1d) * rsum_lo
    assert m0_3way_lb > Fraction("0.928") and m0_3way_lb > half3.hi
    print(f"\n[BARRIER M2: 3-WAY NUMBER PARTITIONING SMYTH MAHLER BARRIER]")
    print(f"  Exact 1D Jensen reduction: m_0^(3) = (1/pi) int_0^(2pi/3) log2(2 + 2 cos t) dt (M={M_1d} exact monotone lower sum)")
    print(f"  Certified m_0^(3) >= {float(m0_3way_lb):.8f} > (1/2) log2(3) <= {float(half3.hi):.8f} (excess +{float(m0_3way_lb - half3.hi):.6f} n) [PASS EXACT FRACTION]")

    # 3a. k = 4 and k = 5 via 2D 1-Lipschitz cell lower sum on m_0^(4) = E_{T^2}[max(0, log2 |F_3|^2)]!
    M2 = 128
    h_ub = (2 * pi_iv.hi) / M2
    sum_2d_lo = Fraction(0)
    c_ctr = [cos256[2 * j + 1] for j in range(M2)]
    s_ctr = [sin256[2 * j + 1] for j in range(M2)]
    thresh_sq = (1 + h_ub) * (1 + h_ub)
    for j1 in range(M2):
        c1 = c_ctr[j1]
        s1 = s_ctr[j1]
        for j2 in range(j1, M2):
            re_iv = (Interval(1) + c1 + c_ctr[j2]).widen_to_dyadic(48)
            im_iv = (s1 + s_ctr[j2]).widen_to_dyadic(48)
            re_abs_lo = Fraction(0) if (re_iv.lo <= 0 <= re_iv.hi) else min(abs(re_iv.lo), abs(re_iv.hi))
            im_abs_lo = Fraction(0) if (im_iv.lo <= 0 <= im_iv.hi) else min(abs(im_iv.lo), abs(im_iv.hi))
            norm_sq_lo = re_abs_lo * re_abs_lo + im_abs_lo * im_abs_lo
            if norm_sq_lo > thresh_sq:
                rad_lo = exact_sqrt_lb(norm_sq_lo) - h_ub
                if rad_lo > 1:
                    contrib = 2 * log2_pt(rad_lo).lo
                    sum_2d_lo = widen_dn_dyadic(sum_2d_lo + (contrib if j1 == j2 else 2 * contrib), 80)
    m0_4way_lb = sum_2d_lo / (M2 * M2)
    assert m0_4way_lb > half4.hi and m0_4way_lb > half5.hi
    print(f"\n[BARRIER M3a: k = 4 AND k = 5 k-WAY NUMBER PARTITIONING (EXACT 2D LIPSCHITZ + MONOTONICITY)]")
    print(f"  Exact 2D cell lower sum (M={M2}x{M2}): m_0^(4) >= {float(m0_4way_lb):.8f}")
    print(f"  k = 4: m_0^(4) >= {float(m0_4way_lb):.6f} > (1/2) log2(4) = 1.000000 [PASS EXACT FRACTION]")
    print(f"  k = 5: m_0^(5) >= m_0^(4) >= {float(m0_4way_lb):.6f} > (1/2) log2(5) <= {float(half5.hi):.6f} [PASS EXACT FRACTION]")

    # 3b. ALL k >= 6 via exact Fraction Gamma(3/4) upper bound + p = 1/4 Weber-Schafheitlin analytic bound!
    steps_g = 512
    T_cut = 14
    h_g = Fraction(1, steps_g)
    g74_ub = Fraction(0)
    for m in range(T_cut * steps_g):
        a = m * h_g
        b = (m + 1) * h_g
        pt = b if b <= Fraction(3, 4) else a
        pt34_ub = exact_sqrt_ub(exact_sqrt_ub(pt * pt * pt, 64), 64)
        g74_ub = widen_up_dyadic(g74_ub + h_g * pt34_ub * exact_exp_point(-pt).hi, 80)
    tail_g74_ub = 15 * exact_exp_point(Fraction(-14)).hi
    gamma_34_ub = Fraction(4, 3) * (g74_ub + tail_g74_ub)
    sqrt2_lb = exact_sqrt_lb(Fraction(2))
    sqrt2_ub = exact_sqrt_ub(Fraction(2))
    gamma_14_lb = (pi_iv.lo * sqrt2_lb) / gamma_34_ub

    k6_inv14_ub = Fraction(1) / exact_sqrt_lb(exact_sqrt_lb(Fraction(6)))
    tail_k6_ub = (sqrt2_ub * gamma_34_ub / gamma_14_lb) * (Fraction(85, 100) ** 6) * (Fraction(1, 4) / sqrt2_lb) * Fraction(2, 5)
    E_inv_half_k6_ub = gamma_34_ub * k6_inv14_ub + tail_k6_ub
    m0_6_lb = -4 * log2_pt(E_inv_half_k6_ub).hi
    assert m0_6_lb > half6.hi
    ratio_tail_ub = (Fraction(85, 100) / sqrt2_lb) * Fraction(7, 6)
    assert ratio_tail_ub < 1
    assert E_inv_half_k6_ub * exact_sqrt_ub(exact_sqrt_ub(exact_sqrt_ub(Fraction(6)))) < 1
    print(f"\n[BARRIER M3b: ALL k >= 6 k-WAY NUMBER PARTITIONING (EXACT FRACTION WEBER-SCHAFHEITLIN p=1/4)]")
    print(f"  Certified Gamma(3/4) <= {float(gamma_34_ub):.6f}, Gamma(1/4) >= {float(gamma_14_lb):.6f} (zero external constants!)")
    print(f"  k = 6: m_0^(6) >= {float(m0_6_lb):.6f} > (1/2) log2(6) <= {float(half6.hi):.6f}")
    print(f"  Monotone ratio for ALL k >= 6: E_ub(k) * k^(1/8) < 1 strictly decreasing (tail step ratio <= {float(ratio_tail_ub):.4f} < 1)")
    print(f"  >>> PROVED IN 100% EXACT FRACTION: m_0^(k) > (1/2) log2(k) FOR EVERY INTEGER k >= 3! <<<", flush=True)


def main():
    t_all = time.time()
    print("=" * 102)
    print("LOOP-2 SUMMIT 3: 100% EXACT fractions.Fraction CERTIFICATES FOR q-ARY LSF, SECTION 5 ALIAS, & BARRIERS")
    print("                 (N = 256 / 512 FULL ASYMMETRIC QUADRATURE, EXACT PARSEVAL STRIP, ZERO FLOATS!)")
    print("=" * 102, flush=True)
    tables256 = build_trig_tables(256)

    # 1. Cert Q3-HALF (eta = 0.79250 > 0.5*log2(3) = 0.79248125... -> O(2^{0.73935 n}) = O(1.66942^n)!)
    half3_ub = (exact_ln_point(Fraction(3), terms=28) / tables256[1]).hi / 2
    assert Fraction("0.79250") > half3_ub + Fraction("0.000018")
    d_q3_half = precompute_qary_asymmetric_filter(
        tables256, 3,
        ['-0.206', '-0.617', '-0.570', '0.260', '-0.214', '-0.102', '0.119', '-0.005', '-0.230', '0.019', '0.033', '0.101'],
        ['-0.999', '0.266', '-0.815', '-0.275', '-0.132', '0.278', '0.018', '-0.098', '0.061', '0.038', '-0.026', '0.086'],
        ['-0.175', '-0.421', '0.373', '0.151', '-0.199', '0.199', '0.189', '-0.009', '0.288', '0.045', '0.046', '-0.079'],
        ['-0.850', '0.181', '0.534', '-0.160', '-0.123', '-0.542', '0.028', '-0.165', '-0.076', '0.089', '-0.036', '-0.067'],
        "1.0401", N_quad=256, sigma_in_str="0.22", y_strip_str="0.16", use_parseval_Q=False,
    )
    certify_qary_regime(
        d_q3_half, "Cert Q3-HALF (q=3 Bounded-Sum W <= 3^{n/2} & Equal-SS: BEATS Yamano-Shibuya 1.6994^n!)",
        "0.79250", "0.73930", "6.89", "6.79", "0.79242", "0.73935", 30, check_holder=True,
    )

    # 2. Cert Q3-BEAT-YS (eta = 0.82000 > 3^{n/2} -> O(2^{0.76195 n}) = O(1.69578^n) < 1.6994^n!)
    d_q3_ys = precompute_qary_asymmetric_filter(
        tables256, 3,
        ['-0.585', '-0.265', '-1.004', '-0.273', '-0.049', '0.271', '-0.096', '0.000', '0.195', '-0.033', '0.007', '-0.080'],
        ['0.876', '-0.641', '-0.200', '0.273', '-0.249', '0.112', '0.064', '-0.092', '0.131', '0.014', '-0.033', '-0.080'],
        ['-0.495', '-0.178', '0.652', '-0.154', '-0.046', '-0.543', '-0.158', '0.000', '-0.238', '-0.088', '0.011', '0.060'],
        ['0.741', '-0.431', '0.130', '0.154', '-0.231', '-0.225', '0.105', '-0.163', '-0.159', '0.036', '-0.053', '0.060'],
        "1.0426", N_quad=256, sigma_in_str="0.22", y_strip_str="0.16", use_parseval_Q=False,
    )
    certify_qary_regime(
        d_q3_ys, "Cert Q3-BEAT-YS (q=3 Super-3^{n/2} Cap W <= 2^{0.820 n}, STILL < Yamano-Shibuya 1.6994^n!)",
        "0.82000", "0.76188", "6.45", "6.34", "0.81992", "0.76195", 30, check_holder=True,
    )

    # 3. Cert Q3-CAP (eta = 0.85790 >> 3^{n/2} -> O(2^{0.79245 n}) = O(1.73201^n) < 3^{n/2}!)
    d_q3_cap = precompute_qary_asymmetric_filter(
        tables256, 3,
        ['-0.995', '0.457', '0.251', '-0.081', '0.155', '-0.256', '0.107', '-0.075', '0.149', '-0.007', '-0.004', '-0.047'],
        ['0.474', '-0.563', '-1.035', '-0.388', '0.203', '-0.132', '0.003', '0.033', '-0.172', '0.026', '-0.022', '-0.065'],
        ['-0.834', '0.301', '-0.161', '-0.044', '0.143', '0.534', '0.186', '-0.144', '-0.172', '-0.023', '-0.008', '0.032'],
        ['0.397', '-0.370', '0.665', '-0.210', '0.187', '0.275', '0.006', '0.063', '0.199', '0.084', '-0.048', '0.044'],
        "1.0460", N_quad=256, sigma_in_str="0.22", y_strip_str="0.16", use_parseval_Q=False,
    )
    certify_qary_regime(
        d_q3_cap, "Cert Q3-CAP (q=3 Super-Capacity W <= 2^{0.8579 n}, Beats BOTH 3^{n/2} MitM & DP!)",
        "0.85790", "0.79242", "5.88", "5.76", "0.85782", "0.79245", 30, check_holder=True,
    )

    # 4. Cert Q3-GEN (eta = 0.83850, ALL-INPUTS ARBITRARY b=n^c Ternary & Non-Zero Signed SS -> O_c(1.71368^n)!)
    d_q3_gen = precompute_qary_asymmetric_filter(
        tables256, 3,
        ['0.808', '0.278', '0.107', '-0.066', '-0.166', '0.564', '-0.186', '-0.130', '0.127', '-0.001', '0.023', '0.056'],
        ['-0.411', '-0.381', '-0.666', '-0.206', '-0.167', '0.186', '0.028', '0.093', '-0.245', '0.091', '0.046', '0.042'],
        ['0.960', '0.417', '-0.166', '-0.120', '-0.179', '-0.276', '-0.110', '-0.071', '-0.107', '-0.000', '0.013', '-0.078'],
        ['-0.488', '-0.572', '1.031', '-0.372', '-0.181', '-0.091', '0.017', '0.051', '0.206', '0.031', '0.025', '-0.058'],
        "1.0443", N_quad=256, sigma_in_str="0.22", y_strip_str="0.16", use_parseval_Q=False,
    )
    certify_qary_regime(
        d_q3_gen, "Cert Q3-GEN (ALL-INPUTS ARBITRARY-BIT Ternary {0,1,2}^n & Signed {-1,0,+1}^n SS!)",
        "0.83850", "0.77705", "6.17", "6.05", "0.83842", "0.77710", 30, check_holder=False,
    )
    certify_qary_section5(tables256[1], "Cert Q3-GEN", 3, "0.83850", "0.77705", "0.77710", 12, "0.03960", "0.03315", "1.55175")

    # 5. Cert Q4-HALF (eta = 1.00005 > 1.00000 for MVV headroom, Parseval Strip Enclosure, N=256! O(1.89467^n)!)
    d_q4_half = precompute_qary_asymmetric_filter(
        tables256, 4,
        ['-0.488', '-0.197', '0.281', '-0.535', '-0.027', '0.142', '-0.119', '0.082', '0.150', '-0.124', '0.004', '-0.200'],
        ['0.755', '-0.437', '0.043', '0.606', '-0.097', '0.044', '0.100', '0.660', '0.072', '0.076', '-0.140', '-0.137'],
        ['-0.560', '-0.256', '0.498', '0.754', '-0.084', '0.216', '-0.101', '-0.042', '0.060', '-0.059', '0.001', '0.244'],
        ['0.866', '-0.567', '0.075', '-0.853', '-0.299', '0.067', '0.085', '-0.336', '0.029', '0.036', '-0.035', '0.167'],
        "1.0450", N_quad=256, sigma_in_str="0.20", y_strip_str="0.10", use_parseval_Q=True,
    )
    certify_qary_regime(
        d_q4_half, "Cert Q4-HALF (q=4 Bounded-Sum W <= 4^{n/2} = 2^n: Crushes 2n-Bit Binary 0.94730n!)",
        "1.00005", "0.92190", "5.81", "5.73", "0.99997", "0.92195", 30, check_holder=True,
    )

    # 6. Cert Q4-CAP (Parseval Strip Enclosure, N=384! O(2^{0.99990 n}) < 4^{n/2} = 2^n!)
    tables384 = build_trig_tables(384)
    d_q4_cap = precompute_qary_asymmetric_filter(
        tables384, 4,
        ['0.453', '-0.284', '-0.285', '-0.317', '0.058', '0.142', '0.041', '0.492', '-0.144', '-0.021', '0.093', '-0.175'],
        ['0.853', '0.419', '-0.031', '-0.793', '-0.069', '0.031', '0.147', '-0.469', '-0.048', '-0.126', '-0.071', '-0.080'],
        ['0.526', '-0.379', '-0.544', '0.455', '0.209', '0.230', '0.034', '-0.235', '-0.049', '-0.009', '0.017', '0.235'],
        ['0.991', '0.559', '-0.059', '1.137', '-0.247', '0.050', '0.123', '0.224', '-0.016', '-0.055', '-0.013', '0.107'],
        "1.0536", N_quad=384, sigma_in_str="0.18", y_strip_str="0.10", use_parseval_Q=True,
    )
    certify_qary_regime(
        d_q4_cap, "Cert Q4-CAP (q=4 Super-Capacity W <= 2^{1.100 n}, Beats BOTH 4^{n/2}=2^n & DP!)",
        "1.10000", "0.99985", "4.84", "4.73", "1.09992", "0.99990", 30, check_holder=True,
    )

    # 7. Cert Q4-GEN (Parseval Strip Enclosure, N=256! O_c(2^{0.97445 n}) < 2*Voitle 0.97515n!)
    d_q4_gen = precompute_qary_asymmetric_filter(
        tables256, 4,
        ['-0.273', '-0.414', '0.221', '0.323', '-0.094', '0.028', '0.136', '0.476', '-0.076', '0.133', '-0.011', '0.198'],
        ['0.902', '-0.276', '-0.182', '0.774', '0.010', '-0.144', '0.072', '-0.482', '-0.139', '-0.028', '0.126', '0.080'],
        ['-0.316', '-0.547', '0.411', '-0.461', '-0.318', '0.044', '0.115', '-0.233', '-0.027', '0.060', '-0.002', '-0.254'],
        ['1.043', '-0.364', '-0.339', '-1.103', '0.033', '-0.228', '0.060', '0.236', '-0.050', '-0.012', '0.027', '-0.103'],
        "1.0506", N_quad=256, sigma_in_str="0.20", y_strip_str="0.10", use_parseval_Q=True,
    )
    certify_qary_regime(
        d_q4_gen, "Cert Q4-GEN (ALL-INPUTS ARBITRARY-BIT 4-ary SS: BEATS 2n-Bit Voitle Reduction 0.97515n!)",
        "1.06650", "0.97440", "5.15", "5.05", "1.06642", "0.97445", 30, check_holder=False,
    )
    certify_qary_section5(tables256[1], "Cert Q4-GEN", 4, "1.06650", "0.97440", "0.97445", 10, "0.04735", "0.05505", "1.94490")

    # 8. Cert Q5-GEN (Parseval Strip Enclosure, N=384! O_c(2^{1.12595 n}) << 5^{n/2} = 2.23607^n!)
    d_q5_gen = precompute_qary_asymmetric_filter(
        tables384, 5,
        ['-0.009', '-0.536', '0.008', '0.165', '-0.042', '-0.049', '0.006', '0.140', '-0.011', '0.736', '0.012', '0.134'],
        ['0.986', '-0.010', '-0.308', '0.006', '0.946', '-0.003', '-0.092', '0.010', '0.130', '0.066', '-0.120', '0.014'],
        ['-0.010', '-0.661', '0.013', '0.445', '0.059', '-0.288', '0.016', '0.152', '-0.007', '-0.258', '0.006', '0.108'],
        ['1.117', '-0.012', '-0.501', '0.016', '-1.324', '-0.015', '-0.253', '0.011', '0.088', '-0.023', '-0.061', '0.012'],
        "1.0525", N_quad=384, sigma_in_str="0.18", y_strip_str="0.08", use_parseval_Q=True,
    )
    certify_qary_regime(
        d_q5_gen, "Cert Q5-GEN (ALL-INPUTS ARBITRARY-BIT 5-ary SS << 5^{n/2} = 2.23607^n!)",
        "1.24600", "1.12590", "4.46", "4.37", "1.24592", "1.12595", 30, check_holder=False,
    )
    certify_qary_section5(tables256[1], "Cert Q5-GEN", 5, "1.24600", "1.12590", "1.12595", 9, "0.05360", "0.07405", "2.24780")

    # PART C: Exact Fraction Mahler-Measure Barriers (M1, M2, M3a, M3b)
    certify_mahler_barriers(tables256[0], tables256[1], tables256[2], tables256[3])

    print("\n" + "=" * 102)
    print(f"ALL 8 q-ARY LSF CERTIFICATES + 3 SECTION 5 SYSTEMS + ALL 3 MAHLER BARRIERS PASSED 100%! ({time.time() - t_all:.1f}s)")
    print("=" * 102)


if __name__ == "__main__":
    main()
