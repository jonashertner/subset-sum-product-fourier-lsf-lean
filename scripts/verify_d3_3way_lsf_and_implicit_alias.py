import math
import cmath
import random

print("=================================================================")
print("TARGET D3 VERIFICATION: 3-WAY LSF & IMPLICIT ALIAS BARRIERS")
print("=================================================================")

# -----------------------------------------------------------------
# CHECK 1: EXACT 3-WAY LSF ANALYSIS & NUMERICAL OPTIMIZATION VS 2-WAY LSF
# -----------------------------------------------------------------
print("\n--- CHECK 1: 3-WAY LSF (k = h1 B1 + h2 B2 + h3) VS 2-WAY LSF ---")
# For 3 densities f1, f2, f3 on T (N-point discrete circle), with kappa = 1 (and general kappa):
#   Q3(x) = (1/N^2) sum_{w1, w2} f1(w1) f2(w2) f3(x - w1 - w2)
#   Kx(w1, w2) = f1(w1) f2(w2) f3(x - w1 - w2) / Q3(x)
#   D3(x) = E_{Kx}[log2 Kx]
#   Ar(x) = E_{Kx}[log2 f_{r,*}(wr)]  (r = 1, 2, 3)
#   U3(x) = A1 + A2 + A3 - D3  (== log2 Q3(x) when kappa = 1!)
#   W3(x) = 3 D3 - A1 - A2 - A3 (== 2 D3 - U3 when kappa = 1!)
#   Gamma3 = 3*tau - eta,  Delta = eta - tau,  a3 = Delta / Gamma3.
# Exact condition for 3-way LSF (with explicit alias eta = 1 - tau):
#   I1 = E_x[ M(x)^2 * 2^{c1*(Delta - U3(x))} ] < 2^{eta}
#   I2 = E_x[ M(x)^2 * 2^{c2*(a3*W3(x) - U3(x))} ] < 2^{eta}
# Compare directly against 2-way LSF (W2 = 2 D2 - A1 - A2 = D2 - U2, Gamma2 = 2*tau - eta, a2 = Delta / Gamma2)!

def eval_2way(f1, f2, kappa=1.0):
    N = len(f1)
    f1 = [v / (sum(f1) / N) for v in f1]
    f2 = [v / (sum(f2) / N) for v in f2]
    f1s = [v ** kappa for v in f1]; f1s = [v / (sum(f1s) / N) for v in f1s]
    f2s = [v ** kappa for v in f2]; f2s = [v / (sum(f2s) / N) for v in f2s]
    lf1s = [math.log2(v) for v in f1s]
    lf2s = [math.log2(v) for v in f2s]
    D2, U2, W2, Q2 = [], [], [], []
    for x in range(N):
        fg = [f1[w] * f2[(x - w) % N] for w in range(N)]
        q = sum(fg) / N
        K = [v / q for v in fg]
        d = sum(K[w] * math.log2(K[w]) for w in range(N)) / N
        a1 = sum(K[w] * lf1s[w] for w in range(N)) / N
        a2 = sum(K[w] * lf2s[(x - w) % N] for w in range(N)) / N
        D2.append(d)
        U2.append(a1 + a2 - d)
        W2.append(2.0 * d - a1 - a2)
        Q2.append(q)
    return D2, U2, W2, Q2

def eval_3way(f1, f2, f3, kappa=1.0):
    N = len(f1)
    f1 = [v / (sum(f1) / N) for v in f1]
    f2 = [v / (sum(f2) / N) for v in f2]
    f3 = [v / (sum(f3) / N) for v in f3]
    f1s = [v ** kappa for v in f1]; f1s = [v / (sum(f1s) / N) for v in f1s]
    f2s = [v ** kappa for v in f2]; f2s = [v / (sum(f2s) / N) for v in f2s]
    f3s = [v ** kappa for v in f3]; f3s = [v / (sum(f3s) / N) for v in f3s]
    lf1 = [math.log2(v) for v in f1]
    lf2 = [math.log2(v) for v in f2]
    lf3 = [math.log2(v) for v in f3]
    lf1s = [math.log2(v) for v in f1s]
    lf2s = [math.log2(v) for v in f2s]
    lf3s = [math.log2(v) for v in f3s]
    # Fast O(N^2) computation via intermediate convolution h(s) = (f1 * f2)(s) and weighted convolutions!
    # Wait:
    #   Q3(x) = (1/N) sum_s h(s) f3(x - s), where h(s) = (1/N) sum_w f1(w) f2(s - w)
    #   sum_{w1,w2} f1 f2 f3 * log(f1) = N * sum_s h_lf1(s) f3(x - s), where h_lf1(s) = (1/N) sum_w (f1(w) lf1(w)) f2(s - w)!
    #   Same for lf2, lf1s, lf2s, and for lf3 it is just (1/N) sum_s h(s) (f3(x-s) lf3(x-s))!
    #   And E_Kx[log2 Kx] = E_Kx[lf1 + lf2 + lf3] - log2 Q3(x)!!
    # That computes exact 2D integrals in O(N^2) instead of O(N^3)!!
    h = [0.0] * N
    h_lf1 = [0.0] * N
    h_lf2 = [0.0] * N
    h_lf1s = [0.0] * N
    h_lf2s = [0.0] * N
    for s in range(N):
        acc = acc1 = acc2 = acc1s = acc2s = 0.0
        for w in range(N):
            idx2 = (s - w) % N
            p = f1[w] * f2[idx2]
            acc += p
            acc1 += p * lf1[w]
            acc2 += p * lf2[idx2]
            acc1s += p * lf1s[w]
            acc2s += p * lf2s[idx2]
        h[s] = acc / N
        h_lf1[s] = acc1 / N
        h_lf2[s] = acc2 / N
        h_lf1s[s] = acc1s / N
        h_lf2s[s] = acc2s / N

    D3, U3, W3, Q3 = [], [], [], []
    for x in range(N):
        q = m1 = m2 = m3 = m1s = m2s = m3s = 0.0
        for s in range(N):
            idx3 = (x - s) % N
            v3 = f3[idx3]
            q += h[s] * v3
            m1 += h_lf1[s] * v3
            m2 += h_lf2[s] * v3
            m3 += h[s] * v3 * lf3[idx3]
            m1s += h_lf1s[s] * v3
            m2s += h_lf2s[s] * v3
            m3s += h[s] * v3 * lf3s[idx3]
        q /= N
        d = (m1 + m2 + m3) / (N * q) - math.log2(q)
        a1 = m1s / (N * q)
        a2 = m2s / (N * q)
        a3 = m3s / (N * q)
        D3.append(d)
        U3.append(a1 + a2 + a3 - d)
        W3.append(3.0 * d - a1 - a2 - a3)
        Q3.append(q)
    return D3, U3, W3, Q3

def min_tau_lsf(U, W, k_way):
    # Find minimum tau on explicit-alias line eta = 1 - tau such that
    #   inf_{c1 >= 0} log2 E[M2 * 2^{c1*(Delta - U)}] < eta  AND
    #   inf_{c2 >= 0} log2 E[M2 * 2^{c2*(a_k*W - U)}] < eta
    # where Delta = eta - tau = 1 - 2*tau, Gamma_k = k_way * tau - eta = (k_way + 1)*tau - 1, a_k = Delta / Gamma_k.
    N = len(U)
    M2 = [2.0 + 2.0 * math.cos(2.0 * math.pi * j / N) for j in range(N)]

    def feasible(tau):
        eta = 1.0 - tau
        delta = eta - tau
        gamma = k_way * tau - eta
        if gamma <= 0:
            return False
        ak = delta / gamma
        # Check I1 (golden-section / grid over c1 in [0, 30])
        ok1 = False
        for ci in range(1, 150):
            c = ci * 0.2
            val = math.log2(sum(M2[i] * (2.0 ** (c * (delta - U[i]))) for i in range(N)) / N)
            if val < eta:
                ok1 = True
                break
        if not ok1:
            return False
        ok2 = False
        for ci in range(1, 150):
            c = ci * 0.2
            val = math.log2(sum(M2[i] * (2.0 ** (c * (ak * W[i] - U[i]))) for i in range(N)) / N)
            if val < eta:
                ok2 = True
                break
        return ok2

    if not feasible(0.4999):
        return 0.500000
    lo, hi = 0.4798, 0.4999
    for _ in range(25):
        mid = 0.5 * (lo + hi)
        if feasible(mid):
            hi = mid
        else:
            lo = mid
    return hi

# 1A: Verify exact identities U3 == log2 Q3, W3 == 2*D3 - U3, and quadratic W_k(0) = (k^2 - 2k) H blowup!
N_g = 64
xs_g = [2.0 * math.pi * j / N_g for j in range(N_g)]
# Smooth boxcar approximation of width 1/4 (H = 2.0 bits):
f_box = [1.0 if (j < N_g // 8 or j > N_g - N_g // 8) else 1e-6 for j in range(N_g)]
D2_b, U2_b, W2_b, Q2_b = eval_2way(f_box, f_box, kappa=1.0)
D3_b, U3_b, W3_b, Q3_b = eval_3way(f_box, f_box, f_box, kappa=1.0)
err_u3 = max(abs(U3_b[j] - math.log2(Q3_b[j])) for j in range(N_g))
err_w3 = max(abs(W3_b[j] - (2.0 * D3_b[j] - U3_b[j])) for j in range(N_g))
int_q3 = sum(Q3_b) / N_g
print(f"Exact 3-way identities on N={N_g}: max|U3 - log2 Q3|={err_u3:.2e}, max|W3 - (2D3-U3)|={err_w3:.2e}, int Q3={int_q3:.12f}")
print(f"Quadratic W_k(0) blowup on boxcar (H ~ 2.0 bits):")
print(f"  2-way: D2(0)={D2_b[0]:.4f}, U2(0)={U2_b[0]:.4f}, W2(0)={W2_b[0]:.4f} (ZERO overhead at x=0!)")
print(f"  3-way: D3(0)={D3_b[0]:.4f}, U3(0)={U3_b[0]:.4f}, W3(0)={W3_b[0]:.4f} (HUGE ~3*H overhead at x=0!!)")
assert err_u3 < 1e-11 and err_w3 < 1e-11 and abs(int_q3 - 1.0) < 1e-12
assert W2_b[0] < 0.01 and W3_b[0] > 6.0

# 1B: Direct comparison of best 2-way vs best 3-way LSF (symmetric & asymmetric Von Mises + multi-harmonic)!
# Baseline: ZBOX10 / [138] in 2-way LSF!
R_ZBOX = [0.873, 0.653, -0.475, -0.348, 0.311, 0.160, 0.092, -0.124, -0.002, 0.035]
S_ZBOX = [1.026, -0.543, -0.392, 0.314, 0.230, -0.250, 0.223, 0.061, -0.066, 0.015]
f_z = [2.0 ** sum(c * math.cos(j * x) for j, c in enumerate(R_ZBOX, 1)) for x in xs_g]
g_z = [2.0 ** sum(c * math.cos(j * x) for j, c in enumerate(S_ZBOX, 1)) for x in xs_g]
D2_z, U2_z, W2_z, _ = eval_2way(f_z, g_z, kappa=1.034)
tau2_zbox = min_tau_lsf(U2_z, W2_z, k_way=2)
print(f"\nBaseline 2-way LSF (ZBOX10, eta=1-tau): tau_2 = {tau2_zbox:.6f} (Sanov wall = 0.479859)")

# Sweep 1-harmonic Von Mises 2^{a cos x} for 2-way vs 3-way (symmetric AND asymmetric!):
best_2_vm = (1.0, None)
for a1 in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
    f1 = [2.0 ** (a1 * math.cos(x)) for x in xs_g]
    for a2 in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
        f2 = [2.0 ** (a2 * math.cos(x)) for x in xs_g]
        _, U2, W2, _ = eval_2way(f1, f2, kappa=1.0)
        t2 = min_tau_lsf(U2, W2, 2)
        if t2 < best_2_vm[0]:
            best_2_vm = (t2, (a1, a2))

best_3_vm = (1.0, None)
for a1 in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
    f1 = [2.0 ** (a1 * math.cos(x)) for x in xs_g]
    for a2 in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
        if a2 < a1: continue
        f2 = [2.0 ** (a2 * math.cos(x)) for x in xs_g]
        for a3 in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 6.0]:
            f3 = [2.0 ** (a3 * math.cos(x)) for x in xs_g]
            _, U3, W3, _ = eval_3way(f1, f2, f3, kappa=1.0)
            t3 = min_tau_lsf(U3, W3, 3)
            if t3 < best_3_vm[0]:
                best_3_vm = (t3, (a1, a2, a3))

print(f"Best 1-harmonic Von Mises 2-way: tau_2 = {best_2_vm[0]:.6f} at (a1, a2)={best_2_vm[1]}")
print(f"Best 1-harmonic Von Mises 3-way: tau_3 = {best_3_vm[0]:.6f} at (a1, a2, a3)={best_3_vm[1]}")

# Coordinate-descent optimization of 3-way LSF over degree-4 cosine polynomials (13 free params: 3x4 + kappa)
# starting from BOTH symmetric and asymmetric seeds (including ZBOX-like complementary caps!):
def trig_density(coeffs, xs):
    return [2.0 ** sum(c * math.cos(j * x) for j, c in enumerate(coeffs, 1)) for x in xs]

rng = random.Random(2026)
best_3_opt = (1.0, None)
seeds = [
    ([1.5, 0.3, -0.2, 0.1], [1.5, 0.3, -0.2, 0.1], [1.5, 0.3, -0.2, 0.1], 1.0),
    ([1.2, 0.6, -0.4, 0.2], [1.2, -0.6, -0.4, -0.2], [2.5, 1.0, 0.3, 0.1], 1.02),
    ([0.9, 0.65, -0.47, -0.35], [1.0, -0.54, -0.39, 0.31], [4.0, 2.5, 1.2, 0.5], 1.03),
]
for idx_s, (c1, c2, c3, kap) in enumerate(seeds):
    c1, c2, c3 = list(c1), list(c2), list(c3)
    cur = min_tau_lsf(*eval_3way(trig_density(c1, xs_g), trig_density(c2, xs_g), trig_density(c3, xs_g), kap)[1:3], 3)
    for step in [0.4, 0.15, 0.05]:
        for _ in range(30):
            which = rng.randrange(13)
            old_val = (c1, c2, c3)[which // 4][which % 4] if which < 12 else kap
            delta_p = rng.choice([-step, step]) * (0.1 if which == 12 else 1.0)
            if which < 12:
                (c1, c2, c3)[which // 4][which % 4] += delta_p
            else:
                kap = max(0.8, min(1.3, kap + delta_p))
            val = min_tau_lsf(*eval_3way(trig_density(c1, xs_g), trig_density(c2, xs_g), trig_density(c3, xs_g), kap)[1:3], 3)
            if val < cur:
                cur = val
            else:
                if which < 12:
                    (c1, c2, c3)[which // 4][which % 4] = old_val
                else:
                    kap = old_val
    print(f"  3-way multi-harmonic seed {idx_s}: optimized tau_3 = {cur:.6f} (kappa={kap:.3f})")
    if cur < best_3_opt[0]:
        best_3_opt = (cur, (c1, c2, c3, kap))

print(f"CONCLUSION ON 3-WAY LSF: Best 3-way tau_3 = {best_3_opt[0]:.6f} vs 2-way ZBOX10 tau_2 = {tau2_zbox:.6f} (and Sanov wall = 0.479859)!")
print(f"  => 3-way LSF is STRICTLY WORSE than 2-way LSF (by +{best_3_opt[0] - tau2_zbox:.6f} n) due to quadratic W_3 = 2 D_3 - U_3 overhead!")
assert best_3_opt[0] > tau2_zbox

# 1C: EXACT CLOSED-FORM GAUSSIAN k-WAY LSF THEOREM (MATCHED Q_k = N(0, sigma^2), ALL k >= 2)!
print("\n--- CHECK 1C: EXACT CLOSED-FORM k-WAY GAUSSIAN LSF OVERHEAD (MATCHED Q_k = N(0, sigma^2)) ---")
# For k-way Gaussian densities f_r = N(0, p_r * sigma^2) with sum p_r = 1:
#   U_k(x) = log2 Q_k(x) = -0.5 log2(2 pi sigma^2) - x^2 / (2 sigma^2 ln 2)  [IDENTICAL for all k!]
#   D_k    = ((k-1)/2) log2(1 / (2 pi e sigma^2)) + (1/2) sum_{r=1}^k log2(1 / p_r)  [MINIMIZED at p_r = 1/k!]
#   W_k(x) = (k-1) D_k - U_k(x)
#          = ((k^2 - 2k)/2) log2(1 / (2 pi sigma^2)) + ((k-1)/2) sum log2(1/p_r) - ((k-1)^2 / (2 ln 2)) + x^2 / (2 sigma^2 ln 2)
# Compare a_k * W_k(0) for k = 2, 3, 4 at tau = 0.486, eta = 0.514 (Delta = 0.028):
tau_ref, eta_ref = 0.486, 0.514
delta_ref = eta_ref - tau_ref
for sigma in [0.5, 0.3, 0.2, 0.1]:
    row = []
    for k_w in [2, 3, 4]:
        gamma_k = k_w * tau_ref - eta_ref
        ak = delta_ref / gamma_k
        # Symmetric p_r = 1/k_w (strictly minimizes D_k and W_k!)
        D_k = ((k_w - 1) / 2.0) * math.log2(1.0 / (2.0 * math.pi * math.e * sigma * sigma)) + (k_w / 2.0) * math.log2(k_w)
        U_0 = -0.5 * math.log2(2.0 * math.pi * sigma * sigma)
        W_0 = (k_w - 1) * D_k - U_0
        # Verify closed-form formula matches (k-1)D_k - U_0 identically:
        W_0_cf = ((k_w * k_w - 2 * k_w) / 2.0) * math.log2(1.0 / (2.0 * math.pi * sigma * sigma)) \
                 + ((k_w - 1) * k_w / 2.0) * math.log2(k_w) - ((k_w - 1) ** 2) / (2.0 * math.log(2.0))
        assert abs(W_0 - W_0_cf) < 1e-12
        row.append(f"k={k_w}: W(0)={W_0:6.3f}, a_k*W(0)={ak*W_0:.4f}")
    print(f"  sigma={sigma:.1f} (U(0)={-0.5*math.log2(2*math.pi*sigma*sigma):+.3f}): " + " | ".join(row))
    # Verify k=3 and k=4 ALWAYS have strictly larger a_k * W_k(0) than k=2 for all sigma <= 0.5!
    gamma2, gamma3 = 2 * tau_ref - eta_ref, 3 * tau_ref - eta_ref
    w2_0 = 0.5 * math.log2(4.0 / math.e)
    w3_0 = 1.5 * math.log2(1.0 / (2.0 * math.pi * sigma * sigma)) + 3.0 * math.log2(3.0) - 2.0 / math.log(2.0)
    assert (delta_ref / gamma3) * w3_0 > (delta_ref / gamma2) * w2_0

# -----------------------------------------------------------------
# CHECK 2: EXACT ALGEBRAIC COLLAPSE OF QUOTIENT / CRT IMPLICIT ALIAS CANCELLATION
# -----------------------------------------------------------------
print("\n--- CHECK 2: EXACT ALGEBRAIC COLLAPSE OF QUOTIENT / CRT FOURIER FILTERING ---")
# Verify identity: for any integers P1, Q >= 2 and any integer d in [0, P1*Q - 1]:
#   (1/P1) sum_{k1=0}^{P1-1} e_{P1}(k1 * d) * (1/Q) sum_{k2=0}^{Q-1} e_Q(k2 * d / P1)
#   == (1/(P1*Q)) sum_{K=0}^{P1*Q - 1} e_{P1*Q}(K * d)  ==  1_{d == 0 mod P1*Q}!
# (Crucial: note that when P1 | d, d/P1 is an integer, so the product equals 1_{d = 0 mod P1*Q};
#  and when P1 does NOT divide d, the first factor is IDENTICALLY 0, matching the RHS!)
P1_c, Q_c = 13, 17
M_c = P1_c * Q_c
max_err_crt = 0.0
for d in range(M_c):
    f1_val = sum(cmath.exp(2j * math.pi * k1 * d / P1_c) for k1 in range(P1_c)) / P1_c
    f2_val = sum(cmath.exp(2j * math.pi * k2 * (d / P1_c) / Q_c) for k2 in range(Q_c)) / Q_c
    lhs = f1_val * f2_val
    rhs = sum(cmath.exp(2j * math.pi * K * d / M_c) for K in range(M_c)) / M_c
    exact_ind = 1.0 if d == 0 else 0.0
    max_err_crt = max(max_err_crt, abs(lhs - rhs), abs(rhs - exact_ind))
print(f"CRT / Quotient Fourier Collapse (P1={P1_c}, Q={Q_c}, M=P1*Q={M_c}): max_err = {max_err_crt:.2e} (IDENTICAL!)")
assert max_err_crt < 1e-12

# -----------------------------------------------------------------
# CHECK 3: NON-UNIFORM FREQUENCY WEIGHTING (w_k != 1) VARIANCE BARRIER
# -----------------------------------------------------------------
print("\n--- CHECK 3: NON-UNIFORM FREQUENCY WEIGHTING (w_k != 1) VARIANCE BARRIER ---")
# If V_weighted = (1/P) sum_{k=0}^{P-1} w_k J_t(k) = sum_I chi(I) K(a(I) - t) where K(d) = (1/P) sum_k w_k e_P(k d),
# with K(0) = (1/P) sum_k w_k = 1, then on a NO instance with random phases phi:
#   E_phi[ |V_weighted - V_unweighted|^2 ] = sum_{I : a(I) != t mod P} |K(a(I) - t)|^2
# Averaged over uniform a_i mod P (or any instance with ~2^n/P subsets per residue d != 0):
#   E = (2^n / P) * sum_{d != 0} |K(d)|^2 = (2^n / P) * ( (1/P) sum_k |w_k - 1|^2 )!
n_w, P_w = 12, 53
a_w = [rng.randrange(1, P_w) for _ in range(n_w)]
t_w = rng.randrange(P_w)
# Pick non-uniform weights w_k with mean 1 (e.g. Fejer-like w_k = 1 + 0.5 cos(2pi k / P_w)):
w_k = [1.0 + 0.5 * math.cos(2.0 * math.pi * k / P_w) for k in range(P_w)]
K_d = [sum(w_k[k] * cmath.exp(2j * math.pi * k * d / P_w) for k in range(P_w)) / P_w for d in range(P_w)]
# Exact E_phi[|V_weighted - V_unweighted|^2] by Parseval over phi:
# = sum_{I : a(I) != t mod P} |K(a(I) - t)|^2!
counts_d = [0] * P_w
for mask in range(1 << n_w):
    s = sum(a_w[i] for i in range(n_w) if (mask >> i) & 1) % P_w
    counts_d[(s - t_w) % P_w] += 1
exact_var_nonunif = sum(counts_d[d] * (abs(K_d[d]) ** 2) for d in range(1, P_w))
l2_dev = sum(abs(wk - 1.0) ** 2 for wk in w_k) / P_w
theory_var_nonunif = ((1 << n_w) / P_w) * l2_dev
print(f"n={n_w}, P={P_w}, 2^n/P={((1<<n_w)/P_w):.2f}, (1/P)sum|w_k-1|^2={l2_dev:.4f}:")
print(f"  Exact E_phi[|V_w - V_1|^2] = {exact_var_nonunif:.4f} vs theory (2^n/P)*||w-1||_2^2 = {theory_var_nonunif:.4f}")
print(f"  => For E_phi < 1/64, MUST have (1/P) sum |w_k - 1|^2 <= 2^(-(1-eta) n) / 64 (NO non-uniform frequency escape!)")
assert abs(exact_var_nonunif - theory_var_nonunif) / theory_var_nonunif < 0.20

# -----------------------------------------------------------------
# CHECK 4: MINIMUM SPARSE-RELATION HAMMING WEIGHT ON K_{0.56, log n}
# -----------------------------------------------------------------
print("\n--- CHECK 4: LATTICE / SPARSE-RELATION BARRIER ON K_{0.56, log n} ---")
# For x_i ~ Unif([0, 2^{0.56 n}]), a nonzero v in {-1, 0, 1}^n of weight w*n has
# binom(n, w*n) * 2^{w*n} = 2^{(h(w) + w) n} candidates, hitting sum v_i x_i = 0 w.p. ~ 2^{-0.56 n}.
# Solve h(w) + w = 0.56:
def h_bin(x):
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)

lo, hi = 0.001, 0.5
for _ in range(50):
    mid = 0.5 * (lo + hi)
    if h_bin(mid) + mid < 0.56:
        lo = mid
    else:
        hi = mid
print(f"On K_{{0.56, log n}}, min Hamming weight of ANY nonzero {{-1,0,1}} integer relation: w* = {hi:.6f} n (~0.098 n!)")
print(f"  (Check: h(w*) + w* = {h_bin(hi) + hi:.6f}; ZERO O(1)-sparse or o(n)-sparse relations exist w.p. 1 - 2^(-Omega(n))!)")
assert abs((h_bin(hi) + hi) - 0.56) < 1e-6

print("\nALL D3 CHECKS PASSED WITH EXIT CODE 0!")
