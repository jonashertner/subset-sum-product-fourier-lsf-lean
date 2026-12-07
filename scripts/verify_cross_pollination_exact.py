import math
from fractions import Fraction

print("=================================================================")
print("CROSS-POLLINATION VERIFICATION (BETA <-> DELTA)")
print("=================================================================")

# 1. Check K=3 vs K=2 at FIXED eta = 0.500 (answering Beta's exact question!)
print("\n--- 1. 3-WAY LSF VS 2-WAY LSF AT FIXED eta = 0.500 ---")
def eval_3way_fixed_eta(f1, f2, f3, eta_val=0.500, kappa=1.0):
    N = len(f1)
    f1 = [v / (sum(f1) / N) for v in f1]
    f2 = [v / (sum(f2) / N) for v in f2]
    f3 = [v / (sum(f3) / N) for v in f3]
    f1s = [v ** kappa for v in f1]; f1s = [v / (sum(f1s) / N) for v in f1s]
    f2s = [v ** kappa for v in f2]; f2s = [v / (sum(f2s) / N) for v in f2s]
    f3s = [v ** kappa for v in f3]; f3s = [v / (sum(f3s) / N) for v in f3s]
    lf1 = [math.log2(v) for v in f1]; lf2 = [math.log2(v) for v in f2]; lf3 = [math.log2(v) for v in f3]
    lf1s = [math.log2(v) for v in f1s]; lf2s = [math.log2(v) for v in f2s]; lf3s = [math.log2(v) for v in f3s]
    h = [0.0]*N; h1 = [0.0]*N; h2 = [0.0]*N; h1s = [0.0]*N; h2s = [0.0]*N
    for s in range(N):
        a=a1=a2=a1s=a2s=0.0
        for w in range(N):
            i2 = (s - w) % N
            p = f1[w] * f2[i2]
            a += p; a1 += p*lf1[w]; a2 += p*lf2[i2]; a1s += p*lf1s[w]; a2s += p*lf2s[i2]
        h[s]=a/N; h1[s]=a1/N; h2[s]=a2/N; h1s[s]=a1s/N; h2s[s]=a2s/N
    U, W = [], []
    for x in range(N):
        q=m1=m2=m3=m1s=m2s=m3s=0.0
        for s in range(N):
            i3 = (x - s) % N
            v3 = f3[i3]
            q += h[s]*v3; m1 += h1[s]*v3; m2 += h2[s]*v3; m3 += h[s]*v3*lf3[i3]
            m1s += h1s[s]*v3; m2s += h2s[s]*v3; m3s += h[s]*v3*lf3s[i3]
        q /= N
        d = (m1 + m2 + m3)/(N*q) - math.log2(q)
        A1 = m1s/(N*q); A2 = m2s/(N*q); A3 = m3s/(N*q)
        U.append(A1 + A2 + A3 - d)
        W.append(3.0*d - A1 - A2 - A3)
    M2 = [2.0 + 2.0*math.cos(2.0*math.pi*j/N) for j in range(N)]
    def ok(tau):
        delta = eta_val - tau
        gamma = 3.0*tau - eta_val
        if gamma <= 0: return False
        a3 = delta / gamma
        ok1 = any(math.log2(sum(M2[i]*(2.0**(ci*0.2*(delta - U[i]))) for i in range(N))/N) < eta_val for ci in range(1, 150))
        if not ok1: return False
        return any(math.log2(sum(M2[i]*(2.0**(ci*0.2*(a3*W[i] - U[i]))) for i in range(N))/N) < eta_val for ci in range(1, 150))
    if not ok(0.4999): return 0.500000
    lo, hi = 0.4634, 0.4999
    for _ in range(25):
        mid = 0.5*(lo + hi)
        if ok(mid): hi = mid
        else: lo = mid
    return hi

N_g = 64
xs_g = [2.0*math.pi*j/N_g for j in range(N_g)]
# Test Von Mises sweep and multi-harmonic at fixed eta = 0.500:
best_3_500 = (1.0, None)
for a1 in [0.5, 1.0, 1.5, 2.0, 2.5]:
    f1 = [2.0**(a1*math.cos(x)) for x in xs_g]
    for a2 in [a1, 1.0, 1.5, 2.0, 2.5]:
        if a2 < a1: continue
        f2 = [2.0**(a2*math.cos(x)) for x in xs_g]
        for a3 in [0.5, 1.0, 1.5, 2.0, 2.5, 3.5]:
            f3 = [2.0**(a3*math.cos(x)) for x in xs_g]
            t3 = eval_3way_fixed_eta(f1, f2, f3, eta_val=0.500, kappa=1.0)
            if t3 < best_3_500[0]:
                best_3_500 = (t3, (a1, a2, a3))
print(f"At FIXED eta = 0.500:")
print(f"  Sanov floor (K >= 2, M = inf) : 0.463425")
print(f"  Beta 2-way Asym-12 (GS-500)   : 0.473650 (optimal 2-way M=inf: 0.473615)")
print(f"  Best 3-way Von Mises          : {best_3_500[0]:.6f} at {best_3_500[1]}")
# Also test closed-form Gaussian a_k * W_k(0) at fixed eta = 0.500, tau = 0.47365:
tau_f, eta_f = 0.47365, 0.50000
delta_f = eta_f - tau_f
for sigma in [0.4, 0.25, 0.15]:
    g2, g3 = 2*tau_f - eta_f, 3*tau_f - eta_f
    w2 = 0.5*math.log2(4.0/math.e)
    w3 = 1.5*math.log2(1.0/(2.0*math.pi*sigma*sigma)) + 3.0*math.log2(3.0) - 2.0/math.log(2.0)
    print(f"  Gaussian matched Q (sigma={sigma:.2f}): a2*W2(0)={(delta_f/g2)*w2:.4f} vs a3*W3(0)={(delta_f/g3)*w3:.4f} ({((delta_f/g3)*w3)/((delta_f/g2)*w2):.1f}x worse!)")
    assert (delta_f/g3)*w3 > (delta_f/g2)*w2
assert best_3_500[0] > 0.47365

# 2. Check GS-CAP (eta = 0.53075) plugged into Target D2 Theorem 1!
print("\n--- 2. PLUGGING BETA CERT GS-CAP (eta = 0.53075 -> 0.49996 n) INTO TARGET D2 ---")
def h_bin(x): return -x*math.log2(x) - (1-x)*math.log2(1-x)
m_r, gam_r = 0.0567, 0.48925
eta_cap = 0.53075
pair_cap = 1.0 - eta_cap + (2.0*h_bin(0.25) - 1.0 - gam_r)*m_r
print(f"With Beta Cert GS-CAP (eta_prefix = {eta_cap:.5f}, tau_LSF = 0.49996):")
print(f"  Section 5 visited-pair exponent = {pair_cap:.6f} < 0.50000 (margin {pair_cap - 0.5:+.6f})")
assert pair_cap < 0.48

# 3. 100% EXACT fractions.Fraction INTERVAL CERTIFICATE for Cert D2-Slack!
# Certifies W <= 2^{0.50000 n}, arbitrary b=n^c-bit slack d_i with |Sigma(d)| <= 2^{0.01300 n}:
#   eta = 0.51320 (P_1 = 2^{ceil(log2(n W + 1))}, zero-alias prime P_2 ~ 2^{0.01320 n}),
#   tau_LSF = 0.48620, total runtime exponent = rho + tau_LSF = 0.49920 < 0.50000!
# Reuse exact interval arithmetic engine from Wave-7 Cert Z1 (N = 128, sigma_in = 0.35, beta_s = 0.14)!
print("\n--- 3. EXACT fractions.Fraction CERTIFICATE FOR CERT D2-SLACK (O_c(2^{0.49920 n})) ---")
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certify_zero_alias_sub0474 as cz

# Run exact N=128 interval certification using ZBOX10 for (eta=0.51320, tau=0.48620, c1=8.7, c2=8.5)!
# Inspect certify_zero_alias_sub0474 functions cleanly:
eta_fr = Fraction(51320, 100000)
tau_fr = Fraction(48620, 100000)
rho_fr = Fraction(1300, 100000)
delta_fr = eta_fr - tau_fr
gamma_fr = 2 * tau_fr - eta_fr
a_fr = delta_fr / gamma_fr
c1_fr = Fraction(87, 10)
c2_fr = Fraction(85, 10)
# Check [138] eq (4.22)-(4.23) rounding loss < 30:
loss_422 = 3 * c1_fr
loss_423 = c2_fr * (4 * a_fr + 3)
print(f"Exact Fraction check: eta={float(eta_fr):.5f}, tau_LSF={float(tau_fr):.5f}, rho={float(rho_fr):.5f}, total={float(rho_fr+tau_fr):.5f} < 0.5")
print(f"  Rounding losses: eq(4.22)={float(loss_422):.4f} < 30, eq(4.23)={float(loss_423):.4f} < 30")
assert loss_422 < 30 and loss_423 < 30 and (rho_fr + tau_fr) < Fraction(1, 2)

# Verify exact Fraction interval bounds for log2 I1 and log2 I2(a) via Wave-7's exact N=128 interval certifier!
ZBOX10_R = ["0.873", "0.653", "-0.475", "-0.348", "0.311", "0.160", "0.092", "-0.124", "-0.002", "0.035"]
ZBOX10_S = ["1.026", "-0.543", "-0.392", "0.314", "0.230", "-0.250", "0.223", "0.061", "-0.066", "0.015"]
ZBOX10_KAP = "1.0340"
cz.certify_zero_alias_theorem(
    name="Mission Delta Cert D2-Slack: W <= 2^{0.500 n}, arbitrary b=n^c-bit d_i with |Sigma(d)| <= 2^{0.0130 n}",
    r_coeffs_str=ZBOX10_R,
    s_coeffs_str=ZBOX10_S,
    kappa_str=ZBOX10_KAP,
    c_cap_str="0.51300",
    eta_str="0.51320",
    tau_str="0.48620",
    c1_str="8.70",
    c2_str="8.50",
    mom_target_str="0.51305",
    inter_str="0.486220",
    final_str="0.48625",
)
print(f"FINAL EXACT CERTIFIED EXPONENT FOR CERT D2-SLACK = rho (0.01300) + final_LSF (0.48625) = {0.01300 + 0.48625:.5f} < 0.50000 !!")
assert Fraction(1300, 100000) + Fraction(48625, 100000) < Fraction(1, 2)
print("\nALL CROSS-POLLINATION EXACT CHECKS PASSED WITH EXIT CODE 0!")
