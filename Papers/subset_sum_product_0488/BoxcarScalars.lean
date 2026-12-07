module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.subset_sum_product_0488.BoxcarTables

/-!
# Boxcar-10 Scalar Dyad Certificate & Sanov Witness Tables

Pure-integer 36-bit dyadic scalar certificate summaries for:
1. Boxcar-10 Appendix A.3-A.4 & Proposition 3.1 (Cert B `0.48885 n` and Cert A `0.48956 n`);
2. Section 5 binary-entropy exponent inequalities (Cert B `beta = 14/37`, Cert A `beta = 1/2`);
3. 160-bin graded step-function Sanov witness certifying the `tau >= 0.4798` explicit-alias wall.

Every single numerical fact is verified in the Lean kernel by `decide` (ZERO `native_decide`,
ZERO `sorry`, ZERO non-standard axioms).
-/

@[expose] public section

namespace Papers.subset_sum_product_0488

/-- Symmetric trapezoid average over `0..48` using `symWgt`. -/
def avgSymFn (f : ℕ → Dyad) : Dyad :=
  dDivNat (Fin.foldl 49 (fun acc i => dAdd acc (dScaleInt (symWgt i.1) (f i.1))) dZero) NQUAD

/-- Dyadic interval enclosing the 96-node trapezoid sum for `boxcarF`. -/
def dZfHat : Dyad := avgSymFn fNodeFn
/-- Dyadic interval enclosing the 96-node trapezoid sum for `boxcarG`. -/
def dZgHat : Dyad := avgSymFn gNodeFn
/-- Dyadic interval enclosing the 96-node trapezoid sum for `boxcarFk`. -/
def dZfkHat : Dyad := avgSymFn fkNodeFn
/-- Dyadic interval enclosing the 96-node trapezoid sum for `boxcarGk`. -/
def dZgkHat : Dyad := avgSymFn gkNodeFn
/-- Dyadic interval enclosing the 96-node trapezoid sum for inner-strip `boxcarF2b`. -/
def dT2rb : Dyad := avgSymFn f2bNodeFn
/-- Dyadic interval enclosing the 96-node trapezoid sum for inner-strip `boxcarG2b`. -/
def dT2sb : Dyad := avgSymFn g2bNodeFn

/-- Dyadic interval enclosing `log_2(Z_f_hat)`. -/
def dLogZfVal : Dyad := ⟨19422533303, 19422533501⟩
/-- Dyadic interval enclosing `log_2(Z_g_hat)`. -/
def dLogZgVal : Dyad := ⟨19569758032, 19569758230⟩
/-- Dyadic interval enclosing `log_2(Z_{f,kappa}_hat)`. -/
def dLogZfkVal : Dyad := ⟨20681431388, 20681431589⟩
/-- Dyadic interval enclosing `log_2(Z_{g,kappa}_hat)`. -/
def dLogZgkVal : Dyad := ⟨20814373854, 20814374055⟩
/-- Dyadic interval enclosing the discrete tilting constant `hHatR`. -/
def dHHatVal : Dyad := ⟨1177775591, 1177776404⟩

theorem dLogZ_vals_eq :
    dLogZfVal = dLog2 dZfHat ∧ dLogZgVal = dLog2 dZgHat ∧
    dLogZfkVal = dLog2 dZfkHat ∧ dLogZgkVal = dLog2 dZgkHat ∧
    dHHatVal = dSub (dAdd dLogZfkVal dLogZgkVal) (dMul dKappa (dAdd dLogZfVal dLogZgVal)) ∧
    0 < dZfHat.lo ∧ 0 < dZgHat.lo ∧ 0 < dZfkHat.lo ∧ 0 < dZgkHat.lo := by
  decide +kernel


/-- Lookup table for dyadic intervals enclosing `log_2(pHatR j)`. -/
def logPConvFn : ℕ → Dyad
  | 0 => ⟨51034712937, 51034713316⟩
  | 1 => ⟨51004489650, 51004490032⟩
  | 2 => ⟨50920549480, 50920549863⟩
  | 3 => ⟨50800126389, 50800126769⟩
  | 4 => ⟨50663521532, 50663521914⟩
  | 5 => ⟨50525812954, 50525813334⟩
  | 6 => ⟨50391770516, 50391770899⟩
  | 7 => ⟨50256289423, 50256289802⟩
  | 8 => ⟨50109534839, 50109535221⟩
  | 9 => ⟨49943312846, 49943313228⟩
  | 10 => ⟨49754677108, 49754677490⟩
  | 11 => ⟨49544805565, 49544805947⟩
  | 12 => ⟨49314396001, 49314396380⟩
  | 13 => ⟨49059115026, 49059115405⟩
  | 14 => ⟨48768544317, 48768544698⟩
  | 15 => ⟨48429765453, 48429765835⟩
  | 16 => ⟨48033770545, 48033770927⟩
  | 17 => ⟨47581095280, 47581095658⟩
  | 18 => ⟨47083370693, 47083371071⟩
  | 19 => ⟨46559558709, 46559559090⟩
  | 20 => ⟨46028320969, 46028321350⟩
  | 21 => ⟨45499945382, 45499945766⟩
  | 22 => ⟨44971562470, 44971562848⟩
  | 23 => ⟨44427830292, 44427830670⟩
  | 24 => ⟨43846600670, 43846601050⟩
  | 25 => ⟨43206707593, 43206707973⟩
  | 26 => ⟨42494237308, 42494237687⟩
  | 27 => ⟨41704826476, 41704826859⟩
  | 28 => ⟨40841899559, 40841899938⟩
  | 29 => ⟨39912822904, 39912823261⟩
  | 30 => ⟨38925468975, 38925469335⟩
  | 31 => ⟨37886420686, 37886421043⟩
  | 32 => ⟨36799984179, 36799984541⟩
  | 33 => ⟨35665895859, 35665896214⟩
  | 34 => ⟨34474193812, 34474194167⟩
  | 35 => ⟨33198003515, 33198003873⟩
  | 36 => ⟨31787580279, 31787580636⟩
  | 37 => ⟨30170139093, 30170139453⟩
  | 38 => ⟨28258855829, 28258856188⟩
  | 39 => ⟨25971404586, 25971404941⟩
  | 40 => ⟨23254963523, 23254963881⟩
  | 41 => ⟨20112163332, 20112163685⟩
  | 42 => ⟨16621513393, 16621513748⟩
  | 43 => ⟨12946254612, 12946254966⟩
  | 44 => ⟨9327137827, 9327138183⟩
  | 45 => ⟨6057401850, 6057402205⟩
  | 46 => ⟨3442262098, 3442262455⟩
  | 47 => ⟨1749822419, 1749822773⟩
  | 48 => ⟨1163874959, 1163875316⟩
  | _ => dZero

/-- Boolean check verifying the `logPConvFn` dyadic table. -/
abbrev checkLogP (j : ℕ) : Prop :=
  logPConvFn j = dLog2 (pConvFn j) ∧ 0 < (pConvFn j).lo

private theorem logP_ok_0 : ∀ k : Fin 5, checkLogP k.1 := by decide +kernel
private theorem logP_ok_1 : ∀ k : Fin 5, checkLogP (5 + k.1) := by decide +kernel
private theorem logP_ok_2 : ∀ k : Fin 5, checkLogP (10 + k.1) := by decide +kernel
private theorem logP_ok_3 : ∀ k : Fin 5, checkLogP (15 + k.1) := by decide +kernel
private theorem logP_ok_4 : ∀ k : Fin 5, checkLogP (20 + k.1) := by decide +kernel
private theorem logP_ok_5 : ∀ k : Fin 5, checkLogP (25 + k.1) := by decide +kernel
private theorem logP_ok_6 : ∀ k : Fin 5, checkLogP (30 + k.1) := by decide +kernel
private theorem logP_ok_7 : ∀ k : Fin 5, checkLogP (35 + k.1) := by decide +kernel
private theorem logP_ok_8 : ∀ k : Fin 5, checkLogP (40 + k.1) := by decide +kernel
private theorem logP_ok_9 : ∀ k : Fin 4, checkLogP (45 + k.1) := by decide +kernel

theorem logPConvFn_eq : ∀ j : Fin 49, checkLogP j.1 := by
  intro ⟨j, hj⟩
  by_cases h0 : j < 5
  · exact logP_ok_0 ⟨j, h0⟩
  · by_cases h1 : j < 10
    · simpa [show 5 + (j - 5) = j by omega] using logP_ok_1 ⟨j - 5, by omega⟩
    · by_cases h2 : j < 15
      · simpa [show 10 + (j - 10) = j by omega] using logP_ok_2 ⟨j - 10, by omega⟩
      · by_cases h3 : j < 20
        · simpa [show 15 + (j - 15) = j by omega] using logP_ok_3 ⟨j - 15, by omega⟩
        · by_cases h4 : j < 25
          · simpa [show 20 + (j - 20) = j by omega] using logP_ok_4 ⟨j - 20, by omega⟩
          · by_cases h5 : j < 30
            · simpa [show 25 + (j - 25) = j by omega] using logP_ok_5 ⟨j - 25, by omega⟩
            · by_cases h6 : j < 35
              · simpa [show 30 + (j - 30) = j by omega] using logP_ok_6 ⟨j - 30, by omega⟩
              · by_cases h7 : j < 40
                · simpa [show 35 + (j - 35) = j by omega] using logP_ok_7 ⟨j - 35, by omega⟩
                · by_cases h8 : j < 45
                  · simpa [show 40 + (j - 40) = j by omega] using logP_ok_8 ⟨j - 40, by omega⟩
                  · simpa [show 45 + (j - 45) = j by omega] using logP_ok_9 ⟨j - 45, by omega⟩

/-- Computable dyadic interval for `uHatR j`. -/
def uHatComp (j : ℕ) : Dyad :=
  let lj := dSub (logPConvFn j) (dAdd dLogZfVal dLogZgVal)
  let bj := dSub (dDiv (yConvFn j) (pConvFn j)) (dAdd dLogZfVal dLogZgVal)
  dSub (dAdd lj (dMul (dSub dKappa dOne) bj)) dHHatVal

/-- Computable dyadic interval for `vHatR j`. -/
def vHatComp (j : ℕ) : Dyad :=
  let lj := dSub (logPConvFn j) (dAdd dLogZfVal dLogZgVal)
  let bj := dSub (dDiv (yConvFn j) (pConvFn j)) (dAdd dLogZfVal dLogZgVal)
  dAdd (dSub (dMul (dSub (dOfInt 2) dKappa) bj) (dScaleInt 2 lj)) dHHatVal

/-- Lookup table for dyadic intervals enclosing `uHatR j`. -/
def uHatFn : ℕ → Dyad
  | 0 => ⟨12588753412, 12588755038⟩
  | 1 => ⟨12557027342, 12557028971⟩
  | 2 => ⟨12469192845, 12469194475⟩
  | 3 => ⟨12343993042, 12343994669⟩
  | 4 => ⟨12203302578, 12203304207⟩
  | 5 => ⟨12062941799, 12062943426⟩
  | 6 => ⟨11927126220, 11927127850⟩
  | 7 => ⟨11789147524, 11789149150⟩
  | 8 => ⟨11637359233, 11637360862⟩
  | 9 => ⟨11462506922, 11462508551⟩
  | 10 => ⟨11261863620, 11261865249⟩
  | 11 => ⟨11037918743, 11037920372⟩
  | 12 => ⟨10793010310, 10793011936⟩
  | 13 => ⟨10523895928, 10523897554⟩
  | 14 => ⟨10220193085, 10220194713⟩
  | 15 => ⟨9868059314, 9868060942⟩
  | 16 => ⟨9457173652, 9457175280⟩
  | 17 => ⟨8987055091, 8987056715⟩
  | 18 => ⟨8469044244, 8469045868⟩
  | 19 => ⟨7922521774, 7922523401⟩
  | 20 => ⟨7366870701, 7366872328⟩
  | 21 => ⟨6812862628, 6812864258⟩
  | 22 => ⟨6257514485, 6257516108⟩
  | 23 => ⟨5684798336, 5684799959⟩
  | 24 => ⟨5071692739, 5071694364⟩
  | 25 => ⟨4396474546, 4396476170⟩
  | 26 => ⟨3645295740, 3645297364⟩
  | 27 => ⟨2814399769, 2814401396⟩
  | 28 => ⟨1907942981, 1907944604⟩
  | 29 => ⟨933666592, 933668193⟩
  | 30 => ⟨-100783328, -100781725⟩
  | 31 => ⟨-1189529136, -1189527536⟩
  | 32 => ⟨-2329106105, -2329104500⟩
  | 33 => ⟨-3520523207, -3520521610⟩
  | 34 => ⟨-4774558446, -4774556850⟩
  | 35 => ⟨-6119569176, -6119567577⟩
  | 36 => ⟨-7608185003, -7608183406⟩
  | 37 => ⟨-9317878687, -9317877087⟩
  | 38 => ⟨-11341626582, -11341624984⟩
  | 39 => ⟨-13768169930, -13768168337⟩
  | 40 => ⟨-16655149943, -16655148347⟩
  | 41 => ⟨-20001075307, -20001073718⟩
  | 42 => ⟨-23723106052, -23723104463⟩
  | 43 => ⟨-27647213492, -27647211905⟩
  | 44 => ⟨-31515647612, -31515646024⟩
  | 45 => ⟨-35013679954, -35013678369⟩
  | 46 => ⟨-37813204838, -37813203252⟩
  | 47 => ⟨-39625729732, -39625728150⟩
  | 48 => ⟨-40253381051, -40253379467⟩
  | _ => dZero

/-- Lookup table for dyadic intervals enclosing `vHatR j`. -/
def vHatFn : ℕ → Dyad
  | 0 => ⟨26077899798, 26077903199⟩
  | 1 => ⟨26095649652, 26095653059⟩
  | 2 => ⟨26152885282, 26152888692⟩
  | 3 => ⟨26258016651, 26258020051⟩
  | 4 => ⟨26415147058, 26415150460⟩
  | 5 => ⟨26615210514, 26615213910⟩
  | 6 => ⟨26832917324, 26832920726⟩
  | 7 => ⟨27032918192, 27032921584⟩
  | 8 => ⟨27183410867, 27183414263⟩
  | 9 => ⟨27270652297, 27270655691⟩
  | 10 => ⟨27306767674, 27306771065⟩
  | 11 => ⟨27326662515, 27326665906⟩
  | 12 => ⟨27375543201, 27375546584⟩
  | 13 => ⟨27493073641, 27493077020⟩
  | 14 => ⟨27701107960, 27701111342⟩
  | 15 => ⟨27999229200, 27999232582⟩
  | 16 => ⟨28368146411, 28368149791⟩
  | 17 => ⟨28777902130, 28777905497⟩
  | 18 => ⟨29196982856, 29196986222⟩
  | 19 => ⟨29599361849, 29599365214⟩
  | 20 => ⟨29968211445, 29968214806⟩
  | 21 => ⟨30296698458, 30296701820⟩
  | 22 => ⟨30587334491, 30587337833⟩
  | 23 => ⟨30851313083, 30851316422⟩
  | 24 => ⟨31108119619, 31108122956⟩
  | 25 => ⟨31384256879, 31384260210⟩
  | 26 => ⟨31709420081, 31709423405⟩
  | 27 => ⟨32109575707, 32109579033⟩
  | 28 => ⟨32598669113, 32598672423⟩
  | 29 => ⟨33172618260, 33172621518⟩
  | 30 => ⟨33809245895, 33809249149⟩
  | 31 => ⟨34475348263, 34475351502⟩
  | 32 => ⟨35138406963, 35138410201⟩
  | 33 => ⟨35777771741, 35777774951⟩
  | 34 => ⟨36390179849, 36390183046⟩
  | 35 => ⟨36987250508, 36987253698⟩
  | 36 => ⟨37586507465, 37586510641⟩
  | 37 => ⟨38200333572, 38200336739⟩
  | 38 => ⟨38827581473, 38827584620⟩
  | 39 => ⟨39450631793, 39450634910⟩
  | 40 => ⟨40038201414, 40038204510⟩
  | 41 => ⟨40552657170, 40552660221⟩
  | 42 => ⟨40960020020, 40960023037⟩
  | 43 => ⟨41240308054, 41240311025⟩
  | 44 => ⟨41394996159, 41394999089⟩
  | 45 => ⟨41448165509, 41448168393⟩
  | 46 => ⟨41439738038, 41439740887⟩
  | 47 => ⟨41412784535, 41412787348⟩
  | 48 => ⟨41399799205, 41399802009⟩
  | _ => dZero

/-- Boolean check verifying the `uHatFn` and `vHatFn` dyadic tables. -/
abbrev checkUV (j : ℕ) : Prop :=
  uHatFn j = uHatComp j ∧ vHatFn j = vHatComp j ∧ 0 < (pConvFn j).lo

private theorem uv_ok_0 : ∀ k : Fin 10, checkUV k.1 := by decide +kernel
private theorem uv_ok_1 : ∀ k : Fin 10, checkUV (10 + k.1) := by decide +kernel
private theorem uv_ok_2 : ∀ k : Fin 10, checkUV (20 + k.1) := by decide +kernel
private theorem uv_ok_3 : ∀ k : Fin 10, checkUV (30 + k.1) := by decide +kernel
private theorem uv_ok_4 : ∀ k : Fin 9,  checkUV (40 + k.1) := by decide +kernel

theorem uv_ok_all : ∀ j : Fin 49, checkUV j.1 := by
  intro ⟨j, hj⟩
  by_cases h0 : j < 10
  · exact uv_ok_0 ⟨j, h0⟩
  · by_cases h1 : j < 20
    · simpa [show 10 + (j - 10) = j by omega] using uv_ok_1 ⟨j - 10, by omega⟩
    · by_cases h2 : j < 30
      · simpa [show 20 + (j - 20) = j by omega] using uv_ok_2 ⟨j - 20, by omega⟩
      · by_cases h3 : j < 40
        · simpa [show 30 + (j - 30) = j by omega] using uv_ok_3 ⟨j - 30, by omega⟩
        · simpa [show 40 + (j - 40) = j by omega] using uv_ok_4 ⟨j - 40, by omega⟩

/-! ### Inner Quadrature & Outer Strip Scalar Bounds (Appendix A.3-A.4) -/

/-- Inner-strip upper bound on `|R(z)|`. -/
def dRIn : Dyad :=
  dDivNat (Fin.foldl 10 (fun acc j =>
    dAdd acc (dScaleInt |boxcarRCoeff j.1| (coshJsFn j.1))) dZero) 1000
/-- Inner-strip upper bound on `|S(z)|`. -/
def dSIn : Dyad :=
  dDivNat (Fin.foldl 10 (fun acc j =>
    dAdd acc (dScaleInt |boxcarSCoeff j.1| (coshJsFn j.1))) dZero) 1000
/-- Inner-strip upper bound on `2 * |R_beta(z)|`. -/
def dR2bIn : Dyad :=
  dDivNat (Fin.foldl 10 (fun acc j =>
    dAdd acc (dScaleInt (2 * |boxcarRCoeff j.1|) (dMul (coshJbFn j.1) (coshJsFn j.1)))) dZero) 1000
/-- Inner-strip upper bound on `2 * |S_beta(z)|`. -/
def dS2bIn : Dyad :=
  dDivNat (Fin.foldl 10 (fun acc j =>
    dAdd acc (dScaleInt (2 * |boxcarSCoeff j.1|) (dMul (coshJbFn j.1) (coshJsFn j.1)))) dZero) 1000
/-- Outer-strip upper bound on `|R(z)|`. -/
def dRB : Dyad :=
  dDivNat (Fin.foldl 10 (fun acc j =>
    dAdd acc (dScaleInt |boxcarRCoeff j.1| (coshJbFn j.1))) dZero) 1000
/-- Outer-strip upper bound on `|S(z)|`. -/
def dSB : Dyad :=
  dDivNat (Fin.foldl 10 (fun acc j =>
    dAdd acc (dScaleInt |boxcarSCoeff j.1| (coshJbFn j.1))) dZero) 1000

/-- Inner-strip analytic trapezoid denominator `exp(NQUAD * beta_in) - 1`. -/
def dDenomIn : Dyad := dSub (dExp 8 (dOfRat (NQUAD * 35) 100)) dOne
/-- Inner-strip upper bound on `max(|R|, |S|)`. -/
def dRSMax : ℤ := max dRIn.hi dSIn.hi
/-- Inner-strip upper bound on `max(2*|R_beta|, 2*|S_beta|)`. -/
def dR2S2Max : ℤ := max dR2bIn.hi dS2bIn.hi
/-- Inner-strip envelope bound for `Z_f`, `Z_g`, `Z_{f,kappa}`, `Z_{g,kappa}`. -/
def dBZ : Dyad := dPow2 7 (dMul dKappa ⟨dRSMax, dRSMax⟩)
/-- Inner-strip envelope bound for convolution `P`. -/
def dBP : Dyad := dPow2 8 (dAdd dRIn dSIn)
/-- Inner-strip envelope bound for weighted convolution `Y`. -/
def dBY : Dyad := dMul (dAdd dRIn dSIn) dBP
/-- Inner-strip envelope bound for `boxcarF2b` and `boxcarG2b`. -/
def dB2b : Dyad := dPow2 8 ⟨dR2S2Max, dR2S2Max⟩

/-- Trapezoid error bound for normalization constants. -/
def dErrZ : Dyad := dDiv (dScaleInt 2 dBZ) dDenomIn
/-- Trapezoid error bound for convolution `P`. -/
def dErrP : Dyad := dDiv (dScaleInt 2 dBP) dDenomIn
/-- Trapezoid error bound for weighted convolution `Y`. -/
def dErrY : Dyad := dDiv (dScaleInt 2 dBY) dDenomIn
/-- Trapezoid error bound for `boxcarF2b` and `boxcarG2b`. -/
def dErr2b : Dyad := dDiv (dScaleInt 2 dB2b) dDenomIn

/-- Verified dyadic lower bound on `min_j pHatR j`. -/
def pMinLo : ℤ := Fin.foldl 49 (fun acc j => min acc (pConvFn j.1).lo) (pConvFn 0).lo
/-- Verified dyadic upper bound on `max_j |yHatR j|`. -/
def yAbsMax : ℤ := Fin.foldl 49 (fun acc j => max acc (dAbsHi (yConvFn j.1))) 0

/-- Verified positive lower bound on continuous `boxcarZf`. -/
def zfTrueLo : ℤ := dZfHat.lo - dErrZ.hi
/-- Verified positive lower bound on continuous `boxcarZg`. -/
def zgTrueLo : ℤ := dZgHat.lo - dErrZ.hi
/-- Verified positive lower bound on continuous `boxcarZfk`. -/
def zfkTrueLo : ℤ := dZfkHat.lo - dErrZ.hi
/-- Verified positive lower bound on continuous `boxcarZgk`. -/
def zgkTrueLo : ℤ := dZgkHat.lo - dErrZ.hi
/-- Verified positive lower bound on continuous `boxcarP`. -/
def pTrueLo : ℤ := pMinLo - dErrP.hi

/-- Error bound on `|log_2(boxcarZf) - log_2(Z_f_hat)|`. -/
def dELogZf : Dyad := dDiv ⟨0, dErrZ.hi⟩ (dMul ⟨zfTrueLo, zfTrueLo⟩ dLn2)
/-- Error bound on `|log_2(boxcarZg) - log_2(Z_g_hat)|`. -/
def dELogZg : Dyad := dDiv ⟨0, dErrZ.hi⟩ (dMul ⟨zgTrueLo, zgTrueLo⟩ dLn2)
/-- Error bound on `|log_2(boxcarZfk) - log_2(Z_{f,kappa}_hat)|`. -/
def dELogZfk : Dyad := dDiv ⟨0, dErrZ.hi⟩ (dMul ⟨zfkTrueLo, zfkTrueLo⟩ dLn2)
/-- Error bound on `|log_2(boxcarZgk) - log_2(Z_{g,kappa}_hat)|`. -/
def dELogZgk : Dyad := dDiv ⟨0, dErrZ.hi⟩ (dMul ⟨zgkTrueLo, zgkTrueLo⟩ dLn2)
/-- Error bound on `|log_2(boxcarP) - log_2(pHatR)|`. -/
def dELogP : Dyad := dDiv ⟨0, dErrP.hi⟩ (dMul ⟨pTrueLo, pTrueLo⟩ dLn2)

/-- Error bound on `|boxcarL - lHatR|`. -/
def dEL : Dyad := dAdd dELogP (dAdd dELogZf dELogZg)
/-- Error bound on `|boxcarY / boxcarP - yHatR / pHatR|`. -/
def dEYP : Dyad :=
  dAdd (dDiv ⟨0, dErrY.hi⟩ ⟨pTrueLo, pTrueLo⟩)
       (dDiv (dMul ⟨0, yAbsMax⟩ ⟨0, dErrP.hi⟩) (dMul ⟨pTrueLo, pTrueLo⟩ ⟨pMinLo, pMinLo⟩))
/-- Error bound on `|boxcarB - bHatR|`. -/
def dEB : Dyad := dAdd dEYP (dAdd dELogZf dELogZg)
/-- Error bound on `|boxcarH - hHatR|`. -/
def dEH : Dyad := dAdd (dAdd dELogZfk dELogZgk) (dMul dKappa (dAdd dELogZf dELogZg))

/-- Upper bound on `L^2` norm squared of normalized `boxcarf` on outer strip. -/
def dNf2Ub : Dyad :=
  dDiv (dAdd ⟨dT2rb.hi, dT2rb.hi⟩ ⟨0, dErr2b.hi⟩) (dMul ⟨zfTrueLo, zfTrueLo⟩ ⟨zfTrueLo, zfTrueLo⟩)
/-- Upper bound on `L^2` norm squared of normalized `boxcarg` on outer strip. -/
def dNg2Ub : Dyad :=
  dDiv (dAdd ⟨dT2sb.hi, dT2sb.hi⟩ ⟨0, dErr2b.hi⟩) (dMul ⟨zgTrueLo, zgTrueLo⟩ ⟨zgTrueLo, zgTrueLo⟩)
/-- Dyadic lower bound on `boxcarZf * boxcarZg`. -/
def dQProd : Dyad := dMul (dSub ⟨dNf2Ub.hi, dNf2Ub.hi⟩ dOne) (dSub ⟨dNg2Ub.hi, dNg2Ub.hi⟩ dOne)
/-- Outer-strip Cauchy-Schwarz perturbation bound on `boxcarQC`. -/
def qErrS : ℤ := 29548040149
/-- Positive lower bound on `|boxcarQC(z)|` across the outer strip. -/
def qLoStrip : ℤ := DSCALE - qErrS
/-- Upper bound on `-Re(boxcarLC(z))` across the outer strip. -/
def dNegReLUb : Dyad := dNeg (dLog2 ⟨qLoStrip, qLoStrip⟩)
/-- Upper bound on `sqrt(Nf2 * Ng2)` on the outer strip. -/
def nfngS : ℤ := 98277529865
/-- Outer-strip upper bound on `|boxcarQC * boxcarBC|`. -/
def dQBUb : Dyad :=
  dMul ⟨nfngS, nfngS⟩ (dAdd (dAdd dRB dSB)
    ⟨dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal + dELogZg.hi),
     dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal + dELogZg.hi)⟩)
/-- Outer-strip upper bound on `|boxcarBC(z)|`. -/
def dBStripUb : Dyad := dDiv dQBUb ⟨qLoStrip, qLoStrip⟩
/-- Upper bound on `|boxcarH|`. -/
def hTrueUb : ℤ := dHHatVal.hi + dEH.hi
/-- Outer-strip upper bound on `|2 + 2 * cos z|`. -/
def dM2StripUb : Dyad := dAdd (dOfInt 2) (dScaleInt 2 (dCosh 3 (dOfRat 28 100)))
/-- Outer-strip analytic trapezoid denominator `exp(NQUAD * beta_out) - 1`. -/
def dDenomOut : Dyad := dSub (dExp 7 (dOfRat (NQUAD * 28) 100)) dOne

theorem boxcar_strip_dyad_checks :
    0 < dDenomIn.lo ∧ 0 < dDenomOut.lo ∧
    0 < zfTrueLo ∧ 0 < zgTrueLo ∧ 0 < zfkTrueLo ∧ 0 < zgkTrueLo ∧ 0 < pTrueLo ∧
    0 < pMinLo ∧ 0 < qLoStrip ∧ 0 ≤ qErrS ∧ 0 ≤ nfngS ∧
    dQProd.hi * DSCALE ≤ qErrS * qErrS ∧
    (dMul ⟨dNf2Ub.hi, dNf2Ub.hi⟩ ⟨dNg2Ub.hi, dNg2Ub.hi⟩).hi * DSCALE ≤ nfngS * nfngS ∧
    qErrS * 100 ≤ 43 * DSCALE ∧
    |(dOfRat (NQUAD * 35) 100).lo| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dOfRat (NQUAD * 35) 100).hi| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dOfRat (NQUAD * 28) 100).lo| * 4 ≤ (2 ^ 7 : ℤ) * DSCALE ∧
    |(dOfRat (NQUAD * 28) 100).hi| * 4 ≤ (2 ^ 7 : ℤ) * DSCALE ∧
    |(dOfRat 28 100).lo| * 4 ≤ (2 ^ 3 : ℤ) * DSCALE ∧
    |(dOfRat 28 100).hi| * 4 ≤ (2 ^ 3 : ℤ) * DSCALE ∧
    |(dMul (dMul dKappa ⟨dRSMax, dRSMax⟩) dLn2).lo| * 4 ≤ (2 ^ 7 : ℤ) * DSCALE ∧
    |(dMul (dMul dKappa ⟨dRSMax, dRSMax⟩) dLn2).hi| * 4 ≤ (2 ^ 7 : ℤ) * DSCALE ∧
    |(dMul (dAdd dRIn dSIn) dLn2).lo| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dMul (dAdd dRIn dSIn) dLn2).hi| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dMul ⟨dR2S2Max, dR2S2Max⟩ dLn2).lo| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dMul ⟨dR2S2Max, dR2S2Max⟩ dLn2).hi| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    0 < (dMul ⟨zfTrueLo, zfTrueLo⟩ dLn2).lo ∧
    0 < (dMul ⟨zgTrueLo, zgTrueLo⟩ dLn2).lo ∧
    0 < (dMul ⟨zfkTrueLo, zfkTrueLo⟩ dLn2).lo ∧
    0 < (dMul ⟨zgkTrueLo, zgkTrueLo⟩ dLn2).lo ∧
    0 < (dMul ⟨pTrueLo, pTrueLo⟩ dLn2).lo ∧
    0 < (dMul ⟨pTrueLo, pTrueLo⟩ ⟨pMinLo, pMinLo⟩).lo ∧
    0 < (dMul ⟨zfTrueLo, zfTrueLo⟩ ⟨zfTrueLo, zfTrueLo⟩).lo ∧
    0 < (dMul ⟨zgTrueLo, zgTrueLo⟩ ⟨zgTrueLo, zgTrueLo⟩).lo ∧
    (∀ j : Fin 49, pMinLo ≤ (pConvFn j.1).lo ∧ dAbsHi (yConvFn j.1) ≤ yAbsMax) := by
  decide +kernel

/-! ### Outer Quadrature Moments for Cert B (`0.48885 n`) and Cert A (`0.48956 n`) -/

/-- Outer 96-node trapezoid sum helper for first moment. -/
def dOuterSumX (c1D deltaD : Dyad) : Dyad :=
  dDivNat (Fin.foldl 48 (fun acc j =>
    let m2 := dAdd (dOfInt 2) (dScaleInt 2 (cosNodeFn j.1))
    let term := dMul m2 (dPow2 6 (dMul c1D (dSub deltaD (uHatFn j.1))))
    dAdd acc (dScaleInt (symWgt j.1) term)) dZero) NQUAD

/-- Outer 96-node trapezoid sum helper for second moment. -/
def dOuterSumXp (c2D aD : Dyad) : Dyad :=
  dDivNat (Fin.foldl 48 (fun acc j =>
    let m2 := dAdd (dOfInt 2) (dScaleInt 2 (cosNodeFn j.1))
    let term := dMul m2 (dPow2 6 (dMul c2D (dSub (dMul aD (vHatFn j.1)) (uHatFn j.1))))
    dAdd acc (dScaleInt (symWgt j.1) term)) dZero) NQUAD

/-- Cert B (`tau = 48883/100000`, `eta = 51759/100000`, `c1 = 834/100`, `c2 = 814/100`):
`Delta = 2876/100000`, `Gamma = 46007/100000`, `a = 2876/46007`. -/
def dDeltaB : Dyad := dOfRat 719 25000
/-- Cert B slope `a_B = 2876 / 46007` as a dyadic interval. -/
def dAB : Dyad := dOfRat 2876 46007
/-- Cert B first moment exponent `c_1 = 834 / 100` as a dyadic interval. -/
def dC1B : Dyad := dOfRat 834 100
/-- Cert B second moment exponent `c_2 = 814 / 100` as a dyadic interval. -/
def dC2B : Dyad := dOfRat 814 100
/-- Cert B coefficient on `boxcarB` in the second moment exponent. -/
def dCoeffBB : Dyad := dOfRat 606989 23003500
/-- Cert B perturbation bound on `boxcarU`. -/
def dEUB : Dyad := dAdd (dAdd dEL (dMul (dSub dKappa dOne) dEB)) dEH
/-- Cert B perturbation bound on `a_B * boxcarV - boxcarU`. -/
def dEAVUB : Dyad :=
  dAdd (dAdd (dMul (dAdd dOne (dScaleInt 2 dAB)) dEL) (dMul dCoeffBB dEB))
       (dMul (dAdd dOne dAB) dEH)
/-- Cert B multiplicative error factor on the first moment integrand. -/
def dFac1B : Dyad := dPow2 2 (dMul dC1B dEUB)
/-- Cert B multiplicative error factor on the second moment integrand. -/
def dFac2B : Dyad := dPow2 2 (dMul dC2B dEAVUB)
/-- Cert B outer-strip exponent upper bound for the first moment. -/
def dExp1StripB : Dyad :=
  dMul dC1B (dAdd (dAdd dDeltaB dNegReLUb)
    (dAdd (dMul (dSub dKappa dOne) dBStripUb) ⟨hTrueUb, hTrueUb⟩))
/-- Cert B outer-strip exponent upper bound for the second moment. -/
def dExp2StripB : Dyad :=
  dMul dC2B (dAdd (dAdd (dMul (dAdd dOne (dScaleInt 2 dAB)) dNegReLUb) (dMul dCoeffBB dBStripUb))
    (dMul (dAdd dOne dAB) ⟨hTrueUb, hTrueUb⟩))
/-- Cert B maximum outer-strip exponent across both moments. -/
def maxExpStripB : ℤ := max dExp1StripB.hi dExp2StripB.hi
/-- Cert B outer trapezoid quadrature error bound. -/
def dOuterErrB : Dyad :=
  dDiv (dScaleInt 2 (dMul dM2StripUb (dPow2 8 ⟨maxExpStripB, maxExpStripB⟩))) dDenomOut
/-- Cert B dyadic target upper bound `2^(51753 / 100000)`. -/
def dTargetB : Dyad := dPow2 3 (dOfRat 51748 100000)

theorem certB_outer_quad_ok :
    (dAdd (dMul (dOuterSumX dC1B dDeltaB) dFac1B) ⟨0, dOuterErrB.hi⟩).hi < dTargetB.lo ∧
    (dAdd (dMul (dOuterSumXp dC2B dAB) dFac2B) ⟨0, dOuterErrB.hi⟩).hi < dTargetB.lo ∧
    |(dMul (dMul dC1B dEUB) dLn2).lo| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE ∧
    |(dMul (dMul dC1B dEUB) dLn2).hi| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE ∧
    |(dMul (dMul dC2B dEAVUB) dLn2).lo| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE ∧
    |(dMul (dMul dC2B dEAVUB) dLn2).hi| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE ∧
    |(dMul ⟨maxExpStripB, maxExpStripB⟩ dLn2).lo| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dMul ⟨maxExpStripB, maxExpStripB⟩ dLn2).hi| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dMul (dOfRat 51748 100000) dLn2).lo| * 4 ≤ (2 ^ 3 : ℤ) * DSCALE ∧
    |(dMul (dOfRat 51748 100000) dLn2).hi| * 4 ≤ (2 ^ 3 : ℤ) * DSCALE ∧
    (∀ j : Fin 48,
      |(dMul (dMul dC1B (dSub dDeltaB (uHatFn j.1))) dLn2).lo| * 4 ≤ (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul dC1B (dSub dDeltaB (uHatFn j.1))) dLn2).hi| * 4 ≤ (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul dC2B (dSub (dMul dAB (vHatFn j.1)) (uHatFn j.1))) dLn2).lo| * 4 ≤
        (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul dC2B (dSub (dMul dAB (vHatFn j.1)) (uHatFn j.1))) dLn2).hi| * 4 ≤
        (2 ^ 6 : ℤ) * DSCALE) := by
  decide +kernel


/-- Cert A (`tau = 48954/100000`, `eta = 51840/100000`, `c1 = 833/100`, `c2 = 814/100`):
`Delta = 2886/100000`, `Gamma = 46068/100000`, `a = 481/7678`. -/
def dDeltaA : Dyad := dOfRat 1443 50000
/-- Cert A slope `a_A = 481 / 7678` as a dyadic interval. -/
def dAA : Dyad := dOfRat 481 7678
/-- Cert A first moment exponent `c_1 = 833 / 100` as a dyadic interval. -/
def dC1A : Dyad := dOfRat 833 100
/-- Cert A second moment exponent `c_2 = 814 / 100` as a dyadic interval. -/
def dC2A : Dyad := dOfRat 814 100
/-- Cert A coefficient on `boxcarB` in the second moment exponent. -/
def dCoeffBA : Dyad := dOfRat 101797 3839000
/-- Cert A perturbation bound on `boxcarU`. -/
def dEUA : Dyad := dAdd (dAdd dEL (dMul (dSub dKappa dOne) dEB)) dEH
/-- Cert A perturbation bound on `a_A * boxcarV - boxcarU`. -/
def dEAVUA : Dyad :=
  dAdd (dAdd (dMul (dAdd dOne (dScaleInt 2 dAA)) dEL) (dMul dCoeffBA dEB))
       (dMul (dAdd dOne dAA) dEH)
/-- Cert A multiplicative error factor on the first moment integrand. -/
def dFac1A : Dyad := dPow2 2 (dMul dC1A dEUA)
/-- Cert A multiplicative error factor on the second moment integrand. -/
def dFac2A : Dyad := dPow2 2 (dMul dC2A dEAVUA)
/-- Cert A outer-strip exponent upper bound for the first moment. -/
def dExp1StripA : Dyad :=
  dMul dC1A (dAdd (dAdd dDeltaA dNegReLUb)
    (dAdd (dMul (dSub dKappa dOne) dBStripUb) ⟨hTrueUb, hTrueUb⟩))
/-- Cert A outer-strip exponent upper bound for the second moment. -/
def dExp2StripA : Dyad :=
  dMul dC2A (dAdd (dAdd (dMul (dAdd dOne (dScaleInt 2 dAA)) dNegReLUb) (dMul dCoeffBA dBStripUb))
    (dMul (dAdd dOne dAA) ⟨hTrueUb, hTrueUb⟩))
/-- Cert A maximum outer-strip exponent across both moments. -/
def maxExpStripA : ℤ := max dExp1StripA.hi dExp2StripA.hi
/-- Cert A outer trapezoid quadrature error bound. -/
def dOuterErrA : Dyad :=
  dDiv (dScaleInt 2 (dMul dM2StripUb (dPow2 8 ⟨maxExpStripA, maxExpStripA⟩))) dDenomOut
/-- Cert A dyadic target upper bound `2^(51833 / 100000)`. -/
def dTargetA : Dyad := dPow2 3 (dOfRat 51828 100000)

theorem certA_outer_quad_ok :
    (dAdd (dMul (dOuterSumX dC1A dDeltaA) dFac1A) ⟨0, dOuterErrA.hi⟩).hi < dTargetA.lo ∧
    (dAdd (dMul (dOuterSumXp dC2A dAA) dFac2A) ⟨0, dOuterErrA.hi⟩).hi < dTargetA.lo ∧
    |(dMul (dMul dC1A dEUA) dLn2).lo| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE ∧
    |(dMul (dMul dC1A dEUA) dLn2).hi| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE ∧
    |(dMul (dMul dC2A dEAVUA) dLn2).lo| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE ∧
    |(dMul (dMul dC2A dEAVUA) dLn2).hi| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE ∧
    |(dMul ⟨maxExpStripA, maxExpStripA⟩ dLn2).lo| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dMul ⟨maxExpStripA, maxExpStripA⟩ dLn2).hi| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE ∧
    |(dMul (dOfRat 51828 100000) dLn2).lo| * 4 ≤ (2 ^ 3 : ℤ) * DSCALE ∧
    |(dMul (dOfRat 51828 100000) dLn2).hi| * 4 ≤ (2 ^ 3 : ℤ) * DSCALE ∧
    (∀ j : Fin 48,
      |(dMul (dMul dC1A (dSub dDeltaA (uHatFn j.1))) dLn2).lo| * 4 ≤ (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul dC1A (dSub dDeltaA (uHatFn j.1))) dLn2).hi| * 4 ≤ (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul dC2A (dSub (dMul dAA (vHatFn j.1)) (uHatFn j.1))) dLn2).lo| * 4 ≤
        (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul dC2A (dSub (dMul dAA (vHatFn j.1)) (uHatFn j.1))) dLn2).hi| * 4 ≤
        (2 ^ 6 : ℤ) * DSCALE) := by
  decide +kernel

/-! ### Binary Entropy Dyad Checks for Cert B (`0.48885 n`) and Cert A (`0.48956 n`) -/

/-- Dyadic interval enclosing binary entropy `H_2(p / q)`. -/
def dBinEntRat (p : ℤ) (q : ℕ) : Dyad :=
  let dp := dOfRat p q
  let dq := dOfRat ((q : ℤ) - p) q
  dNeg (dAdd (dMul dp (dLog2 dp)) (dMul dq (dLog2 dq)))

theorem certB_entropy_dyad_ok :
    0 < (dOfRat 14 37).lo ∧ 0 < (dOfRat 23 37).lo ∧
    0 < (dOfRat 7 37).lo ∧ 0 < (dOfRat 30 37).lo ∧
    0 < (dOfRat 123228 3700000).lo ∧ 0 < (dOfRat 3576772 3700000).lo ∧
    (dSub dOne (dBinEntRat 14 37)).hi < (dOfRat 43112 1000000).lo ∧
    (dAdd (dOfRat 1 2) (dMul (dAdd (dSub (dSub (dBinEntRat 7 37) (dOfRat 1 2))
      (dOfRat 36985 100000)) (dOfRat 43112 1000000)) (dOfRat 8802 100000))).hi <
      (dOfRat 48883 100000).lo ∧
    (dAdd (dSub (dAdd dOne (dMul (dAdd (dSub (dSub (dScaleInt 2 (dBinEntRat 7 37)) dOne)
      (dOfRat 36985 100000)) (dOfRat 43112 1000000)) (dOfRat 8802 100000)))
      (dOfRat 51759 100000)) (dOfRat 1 100000)).hi < (dOfRat 48883 100000).lo ∧
    (dAdd (dAdd (dBinEntRat 123228 3700000) (dOfRat 123228 3700000)) (dOfRat 1 100000)).hi <
      (dOfRat 51759 100000).lo := by
  decide +kernel

theorem certA_entropy_dyad_ok :
    0 < (dOfRat 1 4).lo ∧ 0 < (dOfRat 3 4).lo ∧
    0 < (dOfRat 5908 200000).lo ∧ 0 < (dOfRat 194092 200000).lo ∧
    0 < (dOfRat 5908 100000).lo ∧ 0 < (dOfRat 94092 100000).lo ∧
    (dAdd (dOfRat 1 2) (dMul (dSub (dSub (dBinEntRat 1 4) (dOfRat 1 2))
      (dOfRat 48884 100000)) (dOfRat 5908 100000))).hi < (dOfRat 48954 100000).lo ∧
    (dAdd (dSub (dAdd dOne (dMul (dSub (dSub (dScaleInt 2 (dBinEntRat 1 4)) dOne)
      (dOfRat 48884 100000)) (dOfRat 5908 100000))) (dOfRat 51840 100000)) (dOfRat 1 100000)).hi <
      (dOfRat 48954 100000).lo ∧
    (dAdd (dAdd (dBinEntRat 5908 100000) (dOfRat 5908 100000)) (dOfRat 1 100000)).hi <
      (dOfRat 51840 100000).lo := by
  decide +kernel

/-! ### Sanov 160-Bin Step-Function Witness (`tau >= 0.4798` Wall under `eta >= 1 - tau`) -/

/-- Common denominator `10000` for the 160-bin Sanov step witness. -/
abbrev sanovDen : ℕ := 16384
/-- Number of graded bins (`160`) in the Sanov step witness. -/
abbrev sanovBins : ℕ := 160
/-- Total unnormalized mass of the 160-bin Sanov step witness. -/
abbrev sanovMtot : ℕ := 1000000000

/-- Cubic Taylor dyadic enclosure for `sin(x)` on `[0, pi / 2]`. -/
def dSinPoly3 (t : Dyad) : Dyad :=
  let t2 := dMul t t
  let s1 := dSub dOne (dDivNat t2 42)
  let s2 := dSub dOne (dDivNat (dMul t2 s1) 20)
  let s3 := dSub dOne (dDivNat (dMul t2 s2) 6)
  dMul t s3

/-- Rational bin-endpoint numerators for the 160-bin Sanov witness. -/
def sanovQNum : ℕ → ℕ
  | 0 => 0
  | 1 => 256
  | 2 => 512
  | 3 => 768
  | 4 => 1024
  | 5 => 1280
  | 6 => 1536
  | 7 => 1792
  | 8 => 2048
  | 9 => 2304
  | 10 => 2560
  | 11 => 2816
  | 12 => 3072
  | 13 => 3328
  | 14 => 3584
  | 15 => 3840
  | 16 => 4096
  | 17 => 4352
  | 18 => 4608
  | 19 => 4864
  | 20 => 5120
  | 21 => 5376
  | 22 => 5632
  | 23 => 5888
  | 24 => 6144
  | 25 => 6400
  | 26 => 6656
  | 27 => 6912
  | 28 => 7168
  | 29 => 7424
  | 30 => 7680
  | 31 => 7936
  | 32 => 8192
  | 33 => 8320
  | 34 => 8448
  | 35 => 8576
  | 36 => 8704
  | 37 => 8832
  | 38 => 8960
  | 39 => 9088
  | 40 => 9216
  | 41 => 9344
  | 42 => 9472
  | 43 => 9600
  | 44 => 9728
  | 45 => 9856
  | 46 => 9984
  | 47 => 10112
  | 48 => 10240
  | 49 => 10368
  | 50 => 10496
  | 51 => 10624
  | 52 => 10752
  | 53 => 10880
  | 54 => 11008
  | 55 => 11136
  | 56 => 11264
  | 57 => 11392
  | 58 => 11520
  | 59 => 11648
  | 60 => 11776
  | 61 => 11904
  | 62 => 12032
  | 63 => 12160
  | 64 => 12288
  | 65 => 12352
  | 66 => 12416
  | 67 => 12480
  | 68 => 12544
  | 69 => 12608
  | 70 => 12672
  | 71 => 12736
  | 72 => 12800
  | 73 => 12864
  | 74 => 12928
  | 75 => 12992
  | 76 => 13056
  | 77 => 13120
  | 78 => 13184
  | 79 => 13248
  | 80 => 13312
  | 81 => 13376
  | 82 => 13440
  | 83 => 13504
  | 84 => 13568
  | 85 => 13632
  | 86 => 13696
  | 87 => 13760
  | 88 => 13824
  | 89 => 13888
  | 90 => 13952
  | 91 => 14016
  | 92 => 14080
  | 93 => 14144
  | 94 => 14208
  | 95 => 14272
  | 96 => 14336
  | 97 => 14400
  | 98 => 14464
  | 99 => 14528
  | 100 => 14592
  | 101 => 14656
  | 102 => 14720
  | 103 => 14784
  | 104 => 14848
  | 105 => 14912
  | 106 => 14976
  | 107 => 15040
  | 108 => 15104
  | 109 => 15168
  | 110 => 15232
  | 111 => 15296
  | 112 => 15360
  | 113 => 15392
  | 114 => 15424
  | 115 => 15456
  | 116 => 15488
  | 117 => 15520
  | 118 => 15552
  | 119 => 15584
  | 120 => 15616
  | 121 => 15648
  | 122 => 15680
  | 123 => 15712
  | 124 => 15744
  | 125 => 15776
  | 126 => 15808
  | 127 => 15840
  | 128 => 15872
  | 129 => 15904
  | 130 => 15936
  | 131 => 15968
  | 132 => 16000
  | 133 => 16032
  | 134 => 16064
  | 135 => 16096
  | 136 => 16128
  | 137 => 16144
  | 138 => 16160
  | 139 => 16176
  | 140 => 16192
  | 141 => 16208
  | 142 => 16224
  | 143 => 16240
  | 144 => 16256
  | 145 => 16272
  | 146 => 16288
  | 147 => 16304
  | 148 => 16320
  | 149 => 16328
  | 150 => 16336
  | 151 => 16344
  | 152 => 16352
  | 153 => 16360
  | 154 => 16368
  | 155 => 16372
  | 156 => 16376
  | 157 => 16378
  | 158 => 16380
  | 159 => 16381
  | 160 => 16382
  | 161 => 16384
  | _ => 0

/-- Integer bin-mass table for the 160-bin Sanov step witness. -/
def sanovMass : ℕ → ℕ
  | 0 => 18851302
  | 1 => 18847663
  | 2 => 18840383
  | 3 => 18829459
  | 4 => 18814883
  | 5 => 18796645
  | 6 => 18774734
  | 7 => 18749136
  | 8 => 18719834
  | 9 => 18686810
  | 10 => 18650041
  | 11 => 18609503
  | 12 => 18565168
  | 13 => 18517005
  | 14 => 18464981
  | 15 => 18409059
  | 16 => 18349197
  | 17 => 18285352
  | 18 => 18217474
  | 19 => 18145511
  | 20 => 18069404
  | 21 => 17989091
  | 22 => 17904505
  | 23 => 17815570
  | 24 => 17722207
  | 25 => 17624328
  | 26 => 17521839
  | 27 => 17414636
  | 28 => 17302607
  | 29 => 17185630
  | 30 => 17063572
  | 31 => 16936285
  | 32 => 8418955
  | 33 => 8385105
  | 34 => 8350555
  | 35 => 8315292
  | 36 => 8279304
  | 37 => 8242578
  | 38 => 8205100
  | 39 => 8166855
  | 40 => 8127829
  | 41 => 8088004
  | 42 => 8047364
  | 43 => 8005892
  | 44 => 7963568
  | 45 => 7920372
  | 46 => 7876284
  | 47 => 7831281
  | 48 => 7785340
  | 49 => 7738436
  | 50 => 7690542
  | 51 => 7641631
  | 52 => 7591672
  | 53 => 7540634
  | 54 => 7488483
  | 55 => 7435183
  | 56 => 7380694
  | 57 => 7324977
  | 58 => 7267985
  | 59 => 7209672
  | 60 => 7149987
  | 61 => 7088873
  | 62 => 7026272
  | 63 => 6962118
  | 64 => 3456579
  | 65 => 3439928
  | 66 => 3423063
  | 67 => 3405977
  | 68 => 3388667
  | 69 => 3371125
  | 70 => 3353346
  | 71 => 3335324
  | 72 => 3317052
  | 73 => 3298523
  | 74 => 3279731
  | 75 => 3260667
  | 76 => 3241324
  | 77 => 3221693
  | 78 => 3201766
  | 79 => 3181533
  | 80 => 3160984
  | 81 => 3140108
  | 82 => 3118896
  | 83 => 3097335
  | 84 => 3075412
  | 85 => 3053115
  | 86 => 3030429
  | 87 => 3007340
  | 88 => 2983832
  | 89 => 2959887
  | 90 => 2935487
  | 91 => 2910613
  | 92 => 2885244
  | 93 => 2859357
  | 94 => 2832927
  | 95 => 2805928
  | 96 => 2778332
  | 97 => 2750107
  | 98 => 2721219
  | 99 => 2691632
  | 100 => 2661304
  | 101 => 2630192
  | 102 => 2598245
  | 103 => 2565409
  | 104 => 2531624
  | 105 => 2496822
  | 106 => 2460927
  | 107 => 2423853
  | 108 => 2385505
  | 109 => 2345770
  | 110 => 2304522
  | 111 => 2261614
  | 112 => 1114256
  | 113 => 1102833
  | 114 => 1091150
  | 115 => 1079191
  | 116 => 1066941
  | 117 => 1054382
  | 118 => 1041493
  | 119 => 1028253
  | 120 => 1014638
  | 121 => 1000621
  | 122 => 986170
  | 123 => 971252
  | 124 => 955828
  | 125 => 939853
  | 126 => 923276
  | 127 => 906039
  | 128 => 888073
  | 129 => 869296
  | 130 => 849613
  | 131 => 828906
  | 132 => 807033
  | 133 => 783818
  | 134 => 759036
  | 135 => 732397
  | 136 => 355663
  | 137 => 348139
  | 138 => 340252
  | 139 => 331956
  | 140 => 323194
  | 141 => 313894
  | 142 => 303968
  | 143 => 293297
  | 144 => 281728
  | 145 => 269043
  | 146 => 254929
  | 147 => 238902
  | 148 => 112819
  | 149 => 107739
  | 150 => 102087
  | 151 => 95669
  | 152 => 88154
  | 153 => 78892
  | 154 => 35301
  | 155 => 31592
  | 156 => 14136
  | 157 => 12651
  | 158 => 5661
  | 159 => 5066
  | _ => 0

/-- Lookup table for dyadic intervals enclosing `log_2(2 + 2 cos x_k)`. -/
def sanovLog2M2Fn : ℕ → Dyad
  | 0 => ⟨137438953472, 137438953472⟩
  | 1 => ⟨137379225426, 137379225514⟩
  | 2 => ⟨137199969488, 137199969576⟩
  | 3 => ⟨136900969216, 136900969304⟩
  | 4 => ⟨136481862802, 136481862892⟩
  | 5 => ⟨135942141308, 135942141398⟩
  | 6 => ⟨135281146090, 135281146180⟩
  | 7 => ⟨134498065672, 134498065756⟩
  | 8 => ⟨133591931596, 133591931692⟩
  | 9 => ⟨132561613688, 132561613780⟩
  | 10 => ⟨131405814218, 131405814310⟩
  | 11 => ⟨130123061290, 130123061380⟩
  | 12 => ⟨128711701094, 128711701186⟩
  | 13 => ⟨127169889078, 127169889170⟩
  | 14 => ⟨125495579966, 125495580052⟩
  | 15 => ⟨123686516368, 123686516462⟩
  | 16 => ⟨121740215938, 121740216036⟩
  | 17 => ⟨119653956920, 119653957020⟩
  | 18 => ⟨117424761840, 117424761936⟩
  | 19 => ⟨115049379188, 115049379290⟩
  | 20 => ⟨112524262714, 112524262810⟩
  | 21 => ⟨109845548242, 109845548344⟩
  | 22 => ⟨107009027446, 107009027550⟩
  | 23 => ⟨104010118234, 104010118340⟩
  | 24 => ⟨100843831406, 100843831512⟩
  | 25 => ⟨97504732760, 97504732866⟩
  | 26 => ⟨93986900148, 93986900256⟩
  | 27 => ⟨90283874688, 90283874804⟩
  | 28 => ⟨86388605008, 86388605124⟩
  | 29 => ⟨82293383566, 82293383690⟩
  | 30 => ⟨77989773616, 77989773780⟩
  | 31 => ⟨73468524930, 73468525094⟩
  | 32 => ⟨68719476656, 68719476828⟩
  | 33 => ⟨66255999224, 66255999368⟩
  | 34 => ⟨63731377134, 63731377278⟩
  | 35 => ⟨61143943604, 61143943754⟩
  | 36 => ⟨58492037626, 58492037776⟩
  | 37 => ⟨55773911182, 55773911328⟩
  | 38 => ⟨52987723414, 52987723572⟩
  | 39 => ⟨50131534188, 50131534348⟩
  | 40 => ⟨47203297200, 47203297362⟩
  | 41 => ⟨44200852394, 44200852550⟩
  | 42 => ⟨41121917668, 41121917826⟩
  | 43 => ⟨37964079862, 37964080020⟩
  | 44 => ⟨34724784838, 34724784992⟩
  | 45 => ⟨31401326628, 31401326788⟩
  | 46 => ⟨27990835478, 27990835640⟩
  | 47 => ⟨24490264696, 24490264858⟩
  | 48 => ⟨20896376094, 20896376256⟩
  | 49 => ⟨17205724042, 17205724212⟩
  | 50 => ⟨13414637620, 13414637786⟩
  | 51 => ⟨9519200910, 9519201082⟩
  | 52 => ⟨5515231072, 5515231240⟩
  | 53 => ⟨1398253868, 1398254044⟩
  | 54 => ⟨-2836523752, -2836523582⟩
  | 55 => ⟨-7194244060, -7194243886⟩
  | 56 => ⟨-11680433330, -11680433156⟩
  | 57 => ⟨-16301040356, -16301040180⟩
  | 58 => ⟨-21062480404, -21062480226⟩
  | 59 => ⟨-25971684878, -25971684706⟩
  | 60 => ⟨-31036157758, -31036157576⟩
  | 61 => ⟨-36264040132, -36264039956⟩
  | 62 => ⟨-41664183920, -41664183730⟩
  | 63 => ⟨-47246236732, -47246236540⟩
  | 64 => ⟨-53020739690, -53020739502⟩
  | 65 => ⟨-55983725968, -55983725778⟩
  | 66 => ⟨-58999240930, -58999240698⟩
  | 67 => ⟨-62068907084, -62068906844⟩
  | 68 => ⟨-65194427546, -65194427294⟩
  | 69 => ⟨-68377591496, -68377591254⟩
  | 70 => ⟨-71620279998, -71620279750⟩
  | 71 => ⟨-74924472488, -74924472250⟩
  | 72 => ⟨-78292253672, -78292253420⟩
  | 73 => ⟨-81725821050, -81725820810⟩
  | 74 => ⟨-85227493354, -85227493102⟩
  | 75 => ⟨-88799719464, -88799719222⟩
  | 76 => ⟨-92445088384, -92445088134⟩
  | 77 => ⟨-96166340096, -96166339838⟩
  | 78 => ⟨-99966377562, -99966377316⟩
  | 79 => ⟨-103848279882, -103848279624⟩
  | 80 => ⟨-107815316768, -107815316520⟩
  | 81 => ⟨-111870964636, -111870964386⟩
  | 82 => ⟨-116018924384, -116018924132⟩
  | 83 => ⟨-120263141160, -120263140884⟩
  | 84 => ⟨-124607826216, -124607825956⟩
  | 85 => ⟨-129057481496, -129057481236⟩
  | 86 => ⟨-133616926932, -133616926658⟩
  | 87 => ⟨-138291331162, -138291330898⟩
  | 88 => ⟨-143086245762, -143086245484⟩
  | 89 => ⟨-148007644334, -148007644066⟩
  | 90 => ⟨-153061966230, -153061965950⟩
  | 91 => ⟨-158256166150, -158256165878⟩
  | 92 => ⟨-163597770756, -163597770466⟩
  | 93 => ⟨-169094943032, -169094942752⟩
  | 94 => ⟨-174756556252, -174756555970⟩
  | 95 => ⟨-180592278578, -180592278288⟩
  | 96 => ⟨-186612671086, -186612670800⟩
  | 97 => ⟨-192829301182, -192829300890⟩
  | 98 => ⟨-199254874608, -199254874240⟩
  | 99 => ⟨-205903389754, -205903389396⟩
  | 100 => ⟨-212790319340, -212790318978⟩
  | 101 => ⟨-219932824896, -219932824544⟩
  | 102 => ⟨-227350011764, -227350011416⟩
  | 103 => ⟨-235063234246, -235063233872⟩
  | 104 => ⟨-243096462946, -243096462588⟩
  | 105 => ⟨-251476730514, -251476730148⟩
  | 106 => ⟨-260234676334, -260234675966⟩
  | 107 => ⟨-269405218026, -269405217652⟩
  | 108 => ⟨-279028387164, -279028386790⟩
  | 109 => ⟨-289150379132, -289150378752⟩
  | 110 => ⟨-299824887432, -299824887044⟩
  | 111 => ⟨-311114819638, -311114819212⟩
  | 112 => ⟨-323094534012, -323094533604⟩
  | 113 => ⟨-329370136698, -329370136266⟩
  | 114 => ⟨-335852799406, -335852798916⟩
  | 115 => ⟨-342556521604, -342556521148⟩
  | 116 => ⟨-349496777100, -349496776634⟩
  | 117 => ⟨-356690728364, -356690727898⟩
  | 118 => ⟨-364157481820, -364157481350⟩
  | 119 => ⟨-371918392610, -371918392092⟩
  | 120 => ⟨-379997432296, -379997431810⟩
  | 121 => ⟨-388421634378, -388421633888⟩
  | 122 => ⟨-397221639076, -397221638578⟩
  | 123 => ⟨-406432364802, -406432364296⟩
  | 124 => ⟨-416093843884, -416093843374⟩
  | 125 => ⟨-426252272434, -426252271916⟩
  | 126 => ⟨-436961344662, -436961344134⟩
  | 127 => ⟨-448283968754, -448283968210⟩
  | 128 => ⟨-460294503616, -460294503064⟩
  | 129 => ⟨-473081718708, -473081718038⟩
  | 130 => ⟨-486752775844, -486752775222⟩
  | 131 => ⟨-501438690160, -501438689528⟩
  | 132 => ⟨-517301981008, -517301980358⟩
  | 133 => ⟨-534547659324, -534547658646⟩
  | 134 => ⟨-553439467248, -553439466552⟩
  | 135 => ⟨-574324702956, -574324702236⟩
  | 136 => ⟨-597673729200, -597673728438⟩
  | 137 => ⟨-610468177676, -610468176728⟩
  | 138 => ⟨-624146001352, -624146000378⟩
  | 139 => ⟨-638838215310, -638838214446⟩
  | 140 => ⟨-654707339200, -654707338308⟩
  | 141 => ⟨-671958383736, -671958382798⟩
  | 142 => ⟨-690855091098, -690855090130⟩
  | 143 => ⟨-711744759562, -711744758546⟩
  | 144 => ⟨-735097751960, -735097750880⟩
  | 145 => ⟨-761573523600, -761573522398⟩
  | 146 => ⟨-792137894160, -792137892856⟩
  | 147 => ⟨-828288212306, -828288210864⟩
  | 148 => ⟨-872532972838, -872532971202⟩
  | 149 => ⟨-899009619604, -899009617772⟩
  | 150 => ⟨-929574748484, -929574746470⟩
  | 151 => ⟨-965725708048, -965725705774⟩
  | 152 => ⟨-1009970993380, -1009970990716⟩
  | 153 => ⟨-1067013177824, -1067013174470⟩
  | 154 => ⟨-1147409714600, -1147409709962⟩
  | 155 => ⟨-1204452002184, -1204451996232⟩
  | 156 => ⟨-1284848613564, -1284848605076⟩
  | 157 => ⟨-1341890928110, -1341890917056⟩
  | 158 => ⟨-1422287552030, -1422287535940⟩
  | 159 => ⟨-1479329881626, -1479329860454⟩
  | 160 => ⟨-1559726520596, -1559726489370⟩
  | _ => dZero

/-- Computable dyadic interval for `log_2(2 + 2 cos x_k)`. -/
def sanovLog2M2Comp (j : ℕ) : Dyad :=
  let qn := sanovQNum j
  if qn == 0 then dOfInt 2
  else if 2 * qn ≤ sanovDen then
    dAdd (dOfInt 2) (dScaleInt 2
      (dLog2 (dCosQuarter (dDivNat (dMul (dOfRat (qn : ℤ) sanovDen) dPi) 2))))
  else
    let un := sanovDen - qn
    dAdd (dOfInt 2) (dScaleInt 2
      (dLog2 (dSinPoly3 (dDivNat (dMul (dOfRat (un : ℤ) sanovDen) dPi) 2))))

/-- Boolean check verifying `sanovLog2M2Fn` at grid index `k`. -/
abbrev checkSanovPt (j : ℕ) : Prop :=
  sanovLog2M2Fn j = sanovLog2M2Comp j ∧
  sanovQNum j < sanovDen ∧
  (if 2 * sanovQNum j ≤ sanovDen then
    let ang := dDivNat (dMul (dOfRat (sanovQNum j : ℤ) sanovDen) dPi) 2
    0 ≤ ang.lo ∧ ang.hi ≤ 2 * DSCALE ∧ 0 < (dCosQuarter ang).lo
   else
    let t := dDivNat (dMul (dOfRat ((sanovDen - sanovQNum j) : ℤ) sanovDen) dPi) 2
    0 < (dSinPoly3 t).lo)

private theorem sanovPt_ok_0 : ∀ k : Fin 40, checkSanovPt k.1 := by decide +kernel
private theorem sanovPt_ok_1 : ∀ k : Fin 40, checkSanovPt (40 + k.1) := by decide +kernel
private theorem sanovPt_ok_2 : ∀ k : Fin 40, checkSanovPt (80 + k.1) := by decide +kernel
private theorem sanovPt_ok_3 : ∀ k : Fin 41, checkSanovPt (120 + k.1) := by decide +kernel

theorem sanovPt_ok_all : ∀ j : Fin 161, checkSanovPt j.1 := by
  intro ⟨j, hj⟩
  by_cases h0 : j < 40
  · exact sanovPt_ok_0 ⟨j, h0⟩
  · by_cases h1 : j < 80
    · simpa [show 40 + (j - 40) = j by omega] using sanovPt_ok_1 ⟨j - 40, by omega⟩
    · by_cases h2 : j < 120
      · simpa [show 80 + (j - 80) = j by omega] using sanovPt_ok_2 ⟨j - 80, by omega⟩
      · simpa [show 120 + (j - 120) = j by omega] using sanovPt_ok_3 ⟨j - 120, by omega⟩

/-- Dyadic interval for bin-`k` KL divergence contribution. -/
def sanovBinKL (j : ℕ) : Dyad :=
  let len := sanovQNum (j + 1) - sanovQNum j
  let wj := dOfRat ((sanovMass j * sanovDen : ℕ) : ℤ) (sanovMtot * len)
  dMul (dOfRat (sanovMass j : ℤ) sanovMtot) (dLog2 wj)

/-- Dyadic interval for bin-`k` trapezoid lower bound on `E[log_2 M^2]`. -/
def sanovBinELb (j : ℕ) : Dyad :=
  let avg := dDivNat (dAdd (sanovLog2M2Fn j) (sanovLog2M2Fn (j + 1))) 2
  dMul (dOfRat (sanovMass j : ℤ) sanovMtot) avg

/-- Total dyadic KL divergence enclosure for the 160-bin Sanov witness. -/
def sanovKL : Dyad := Fin.foldl sanovBins (fun acc j => dAdd acc (sanovBinKL j.1)) dZero
/-- Total dyadic lower bound on `E[log_2 M^2]` for the 160-bin Sanov witness. -/
def sanovELb : Dyad := Fin.foldl sanovBins (fun acc j => dAdd acc (sanovBinELb j.1)) dZero

theorem sanov_witness_dyad_ok :
    (Fin.foldl sanovBins (fun acc j => acc + sanovMass j.1) 0 = sanovMtot) ∧
    (∀ j : Fin sanovBins, 0 < sanovMass j.1 ∧ sanovQNum j.1 < sanovQNum (j.1 + 1) ∧
      0 < (dOfRat ((sanovMass j.1 * sanovDen : ℕ) : ℤ)
        (sanovMtot * (sanovQNum (j.1 + 1) - sanovQNum j.1))).lo) ∧
    sanovKL.hi * 10000 ≤ 404 * DSCALE ∧
    5202 * DSCALE < (dSub sanovELb sanovKL).lo * 10000 := by
  decide +kernel

end Papers.subset_sum_product_0488
