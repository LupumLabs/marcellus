import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Max.Hypotheses.NonSos.ChoiAndPullbackObstructions
import Max.Hypotheses.NonSos.NewtonPolytopeHalving
import Max.Hypotheses.NonSos.BadLocusSevenPoint
import Max.Hypotheses.NonSos.HomogeneousParts

/-!
# Gap-Free All-Degree Bad-Locus Multiplier Obstructions for `J`

Mechanizes the complete, gap-free non-existence theorems for SOS multipliers of
the 7-variable degree-20 strictly positive benchmark
`J(s, z, r, v) = ∏_{i < 5} C_4(z - s a_i) + r^2 + (r v - 1)^2`:
1. `mul_jFMv_sos_implies_eval_nonpos`: local `t^4` jet obstruction forcing
   `q(1, a_i, r_0, v_0) ≤ 0` whenever `q * F ∈ Σ`.
2. `J_no_radial_power_sos`: NO radial power `(1 + ‖x‖^2)^N * J` is SOS for any `N`.
3. `J_no_quadratic_multiplier`: NO nonzero polynomial `h` of degree `≤ 2`
   (homogeneous or inhomogeneous, including `h = r^2`) makes `h * J` SOS of any degree.
-/

namespace Max.Hypotheses.NonSos.BadLocusMultiplierObstruction

open scoped BigOperators Matrix
open Max.Hypotheses.NonSos.NewtonPolytopeHalving
open Max.Hypotheses.NonSos.ChoiAndPullbackObstructions
open Max.Hypotheses.NonSos.HomogeneousParts
open Max.Hypotheses.NonSos.BadLocusSevenPoint

set_option autoImplicit false

/-- **Local Bad-Locus Jet Obstruction for `q * F ∈ Σ`:**
If `q * jFMv = mvSos ps` in `MvPolynomial (Fin 7) ℝ`, then `q(1, a_i, r_0, v_0) ≤ 0`
for every `i : Fin 5` and every `r_0, v_0 ∈ ℝ` (if strictly positive, the `t^4` jet
at `(1, a_i + t u, r_0, v_0)` produces an SOS representation of `choi4Mv`, contradicting
`ChoiAndPullbackObstructions.choi4_not_sos`). -/
theorem mul_jFMv_sos_implies_eval_nonpos
    (q : MvPolynomial (Fin 7) ℝ) (ps : List (MvPolynomial (Fin 7) ℝ))
    (hsos : mvSos ps = q * jFMv)
    (i0 : Fin 5) (r0 v0 : ℝ) :
    MvPolynomial.eval ![1, jPoint i0 0, jPoint i0 1, jPoint i0 2, jPoint i0 3, r0, v0] q ≤ 0 := by
  by_contra hgt
  push Not at hgt
  let cR : ℝ →+* Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C.comp MvPolynomial.C
  let t : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.X
  let u0 : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C (MvPolynomial.X 0)
  let u1 : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C (MvPolynomial.X 1)
  let u2 : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C (MvPolynomial.X 2)
  let u3 : Polynomial (MvPolynomial (Fin 4) ℝ) := Polynomial.C (MvPolynomial.X 3)
  let vals : Fin 7 → Polynomial (MvPolynomial (Fin 4) ℝ) :=
    ![cR 1, cR (jPoint i0 0) + u0 * t, cR (jPoint i0 1) + u1 * t,
      cR (jPoint i0 2) + u2 * t, cR (jPoint i0 3) + u3 * t, cR r0, cR v0]
  let jet : MvPolynomial (Fin 7) ℝ →+* Polynomial (MvPolynomial (Fin 4) ℝ) :=
    MvPolynomial.eval₂Hom cR vals
  have hjet_c0 : ∀ f : MvPolynomial (Fin 7) ℝ,
      (jet f).coeff 0 = MvPolynomial.C
        (MvPolynomial.eval ![1, jPoint i0 0, jPoint i0 1, jPoint i0 2, jPoint i0 3, r0, v0] f) := by
    intro f
    let ev0 : Polynomial (MvPolynomial (Fin 4) ℝ) →+* MvPolynomial (Fin 4) ℝ :=
      Polynomial.evalRingHom 0
    have hcomp : ev0.comp jet = MvPolynomial.C.comp
        (MvPolynomial.eval ![1, jPoint i0 0, jPoint i0 1, jPoint i0 2, jPoint i0 3, r0, v0]) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ev0, jet, cR]
      · intro k
        fin_cases k <;> simp [ev0, jet, vals, cR, t]
    have h := RingHom.congr_fun hcomp f
    simp only [RingHom.comp_apply, ev0, Polynomial.coe_evalRingHom] at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    exact h
  let fac : Fin 5 → MvPolynomial (Fin 7) ℝ := fun i =>
    let x0 := MvPolynomial.X 1 - MvPolynomial.C (jPoint i 0) * MvPolynomial.X 0
    let x1 := MvPolynomial.X 2 - MvPolynomial.C (jPoint i 1) * MvPolynomial.X 0
    let x2 := MvPolynomial.X 3 - MvPolynomial.C (jPoint i 2) * MvPolynomial.X 0
    let x3 := MvPolynomial.X 4 - MvPolynomial.C (jPoint i 3) * MvPolynomial.X 0
    x0 ^ 2 * x1 ^ 2 + x1 ^ 2 * x2 ^ 2 + x0 ^ 2 * x2 ^ 2 + x3 ^ 4 - 4 * x0 * x1 * x2 * x3
  have hF_split : jFMv = fac i0 * ∏ j ∈ Finset.univ.erase i0, fac j := by
    unfold jFMv
    exact (Finset.mul_prod_erase Finset.univ fac (Finset.mem_univ i0)).symm
  have hjet_i0 : jet (fac i0) = Polynomial.C choi4Mv * t ^ 4 := by
    dsimp only [fac]
    have hj1 : jet (MvPolynomial.X 1 - MvPolynomial.C (jPoint i0 0) * MvPolynomial.X 0) = u0 * t := by
      simp [jet, vals, cR]
    have hj2 : jet (MvPolynomial.X 2 - MvPolynomial.C (jPoint i0 1) * MvPolynomial.X 0) = u1 * t := by
      simp [jet, vals, cR]
    have hj3 : jet (MvPolynomial.X 3 - MvPolynomial.C (jPoint i0 2) * MvPolynomial.X 0) = u2 * t := by
      simp [jet, vals, cR]
    have hj4 : jet (MvPolynomial.X 4 - MvPolynomial.C (jPoint i0 3) * MvPolynomial.X 0) = u3 * t := by
      simp [jet, vals, cR]
    have hchoi : Polynomial.C choi4Mv =
        u0 ^ 2 * u1 ^ 2 + u1 ^ 2 * u2 ^ 2 + u0 ^ 2 * u2 ^ 2 + u3 ^ 4 - 4 * u0 * u1 * u2 * u3 := by
      have h1 : choi4Mv = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
          MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 +
          MvPolynomial.X 3 ^ 4 -
          4 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
        apply MvPolynomial.ext
        intro α
        have hXpow : ∀ (a b c d : ℕ),
            (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℝ) ^ a *
            MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d =
            MvPolynomial.monomial (exp4 a b c d) 1 := by
          intro a b c d
          simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
          congr 1
          congr 1
          apply exp4_ext <;> simp
        have h01 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℝ) ^ 2 * MvPolynomial.X 1 ^ 2 =
            MvPolynomial.monomial (exp4 2 2 0 0) 1 := by
          simpa using hXpow 2 2 0 0
        have h12 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℝ) ^ 2 * MvPolynomial.X 2 ^ 2 =
            MvPolynomial.monomial (exp4 0 2 2 0) 1 := by
          simpa using hXpow 0 2 2 0
        have h02 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℝ) ^ 2 * MvPolynomial.X 2 ^ 2 =
            MvPolynomial.monomial (exp4 2 0 2 0) 1 := by
          simpa using hXpow 2 0 2 0
        have h34 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ) ^ 4 =
            MvPolynomial.monomial (exp4 0 0 0 4) 1 := by
          simpa using hXpow 0 0 0 4
        have h1111 : (4 : MvPolynomial (Fin 4) ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 *
            MvPolynomial.X 2 * MvPolynomial.X 3 =
            MvPolynomial.monomial (exp4 1 1 1 1) 4 := by
          have hm : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℝ) * MvPolynomial.X 1 *
              MvPolynomial.X 2 * MvPolynomial.X 3 = MvPolynomial.monomial (exp4 1 1 1 1) 1 := by
            simpa using hXpow 1 1 1 1
          calc
            (4 : MvPolynomial (Fin 4) ℝ) * MvPolynomial.X 0 * MvPolynomial.X 1 *
                MvPolynomial.X 2 * MvPolynomial.X 3
                = MvPolynomial.C 4 * (MvPolynomial.X 0 * MvPolynomial.X 1 *
                    MvPolynomial.X 2 * MvPolynomial.X 3) := by
                    rw [map_ofNat]; ring
            _ = MvPolynomial.C 4 * MvPolynomial.monomial (exp4 1 1 1 1) 1 := by rw [hm]
            _ = MvPolynomial.monomial (exp4 1 1 1 1) 4 := by
                  rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [h01, h12, h02, h34, h1111]
        unfold choi4Mv
        simp only [sub_eq_add_neg, MvPolynomial.coeff_add, MvPolynomial.coeff_neg,
          MvPolynomial.coeff_monomial]
        by_cases h1 : exp4 1 1 1 1 = α <;> simp [h1]
      rw [h1]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, u0, u1, u2, u3]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hj1, hj2, hj3, hj4]
    rw [hchoi]
    ring
  let gRem : MvPolynomial (Fin 7) ℝ := q * ∏ j ∈ Finset.univ.erase i0, fac j
  have hjet_rhs : jet (q * jFMv) = jet gRem * (Polynomial.C choi4Mv * t ^ 4) := by
    have hmul : q * jFMv = gRem * fac i0 := by
      dsimp only [gRem]
      rw [hF_split]
      ring
    rw [hmul, map_mul, hjet_i0]
  have hgRem_c0 : (jet gRem).coeff 0 = MvPolynomial.C (
      MvPolynomial.eval ![1, jPoint i0 0, jPoint i0 1, jPoint i0 2, jPoint i0 3, r0, v0] gRem) :=
    hjet_c0 gRem
  have hc_pos : 0 < MvPolynomial.eval
      ![1, jPoint i0 0, jPoint i0 1, jPoint i0 2, jPoint i0 3, r0, v0] gRem := by
    dsimp only [gRem]
    rw [map_mul, map_prod]
    refine mul_pos hgt (Finset.prod_pos fun j hj => ?_)
    have hne : i0 ≠ j := (Finset.mem_erase.mp hj).1.symm
    dsimp only [fac]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
    exact j_cross_factor_pos i0 j hne
  have hjet_sos : jet (mvSos ps) = ((ps.map jet).map (fun r => r ^ 2)).sum := by
    clear hsos hjet_rhs
    induction ps with
    | nil => simp [mvSos]
    | cons p ps ih =>
        have hcons : mvSos (p :: ps) = p ^ 2 + mvSos ps := by simp [mvSos]
        rw [hcons, map_add, map_pow, ih]
        simp
  let qs := ps.map jet
  have hqs_eq : (qs.map (fun r => r ^ 2)).sum =
      jet gRem * (Polynomial.C choi4Mv * t ^ 4) := by
    rw [← hjet_sos, hsos, hjet_rhs]
  have hcoeff_lt4 : ∀ k < 4, (jet gRem * (Polynomial.C choi4Mv * t ^ 4)).coeff k = 0 := by
    intro k hk
    rw [← mul_assoc, Polynomial.coeff_mul_X_pow']
    simp [show ¬ 4 ≤ k by omega]
  have hc0_all : ∀ r ∈ qs, r.coeff 0 = 0 := by
    have h0 := congrArg (fun P => P.coeff 0) hqs_eq
    rw [poly_mvSos_coeff_zero, hcoeff_lt4 0 (by norm_num)] at h0
    have hall := (mvSos_eq_zero_iff _).mp h0
    intro r hr
    exact hall (r.coeff 0) (List.mem_map_of_mem hr)
  have hc1_all : ∀ r ∈ qs, r.coeff 1 = 0 := by
    have h2 := congrArg (fun P => P.coeff 2) hqs_eq
    rw [poly_mvSos_coeff_two_of_c0_zero qs hc0_all, hcoeff_lt4 2 (by norm_num)] at h2
    have hall := (mvSos_eq_zero_iff _).mp h2
    intro r hr
    exact hall (r.coeff 1) (List.mem_map_of_mem hr)
  have h4 := congrArg (fun P => P.coeff 4) hqs_eq
  rw [poly_mvSos_coeff_four_of_c01_zero qs hc0_all hc1_all] at h4
  have hrhs4 : (jet gRem * (Polynomial.C choi4Mv * t ^ 4)).coeff 4 =
      MvPolynomial.C (MvPolynomial.eval
        ![1, jPoint i0 0, jPoint i0 1, jPoint i0 2, jPoint i0 3, r0, v0] gRem) * choi4Mv := by
    rw [← mul_assoc]
    have h := Polynomial.coeff_mul_X_pow (jet gRem * Polynomial.C choi4Mv) 4 0
    simp only [zero_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, hgRem_c0] at h
    exact h
  rw [hrhs4] at h4
  set cval : ℝ := MvPolynomial.eval
    ![1, jPoint i0 0, jPoint i0 1, jPoint i0 2, jPoint i0 3, r0, v0] gRem
  set invs : ℝ := (Real.sqrt cval)⁻¹
  have hinv_sq : invs ^ 2 * cval = 1 := by
    dsimp only [invs]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hc_pos), inv_mul_cancel₀ (ne_of_gt hc_pos)]
  have hscale_sos : ∀ ls : List (MvPolynomial (Fin 4) ℝ),
      mvSos (ls.map (fun p => MvPolynomial.C invs * p)) =
        MvPolynomial.C (invs ^ 2) * mvSos ls := by
    intro ls
    induction ls with
    | nil => simp [mvSos]
    | cons p ls ih =>
        have h1 : mvSos (MvPolynomial.C invs * p :: ls.map (fun q => MvPolynomial.C invs * q)) =
            (MvPolynomial.C invs * p) ^ 2 + mvSos (ls.map (fun q => MvPolynomial.C invs * q)) := by
          simp [mvSos]
        have h2 : mvSos (p :: ls) = p ^ 2 + mvSos ls := by simp [mvSos]
        rw [List.map_cons, h1, h2, ih, mul_pow, ← map_pow]
        ring
  have hchoi_sos :
      mvSos ((qs.map (fun r => r.coeff 2)).map (fun p => MvPolynomial.C invs * p)) = choi4Mv := by
    rw [hscale_sos, h4, ← mul_assoc, ← map_mul, hinv_sq, map_one, one_mul]
  exact choi4_not_sos _ hchoi_sos

/-- **All-Degree Radial-Multiplier Impossibility for `J`:**
For EVERY `N : ℕ`, `(1 + s^2 + z_0^2 + z_1^2 + z_2^2 + z_3^2 + r^2 + v^2)^N * J`
is NOT a sum of squares of any finite list of real 7-variable polynomials of any degree. -/
theorem J_no_radial_power_sos (N : ℕ) (ps : List (MvPolynomial (Fin 7) ℝ)) :
    mvSos ps ≠
      (1 + ∑ k : Fin 7, (MvPolynomial.X k : MvPolynomial (Fin 7) ℝ) ^ 2) ^ N * jPolyMv := by
  intro heq
  let rad : MvPolynomial (Fin 7) ℝ := ∑ k : Fin 7, MvPolynomial.X k ^ 2
  let mult : MvPolynomial (Fin 7) ℝ := (1 + rad) ^ N
  have hrad_deg : ∀ α ∈ rad.support, totalDeg α = 2 := by
    intro α hα
    have hmem : ∃ k : Fin 7, α ∈ ((MvPolynomial.X k : MvPolynomial (Fin 7) ℝ) ^ 2).support := by
      by_contra hnone
      push Not at hnone
      have hc : MvPolynomial.coeff α rad = 0 := by
        dsimp only [rad]
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun k _ => MvPolynomial.notMem_support_iff.mp (hnone k)
      exact MvPolynomial.mem_support_iff.mp hα hc
    rcases hmem with ⟨k, hk⟩
    have h2 : ((MvPolynomial.X k : MvPolynomial (Fin 7) ℝ) ^ 2).support = {Finsupp.single k 2} := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial]
      simp
    rw [h2, Finset.mem_singleton] at hk
    subst hk
    unfold totalDeg
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [Finsupp.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ k))
  have hmult_le : ∀ α ∈ mult.support, totalDeg α ≤ 2 * N := by
    have h1r : ∀ α ∈ (1 + rad).support, totalDeg α ≤ 2 :=
      support_add_totalDeg_le
        (fun α h => by have := support_C_totalDeg_eq_zero (n := 7) 1 α (by simpa using h); omega)
        (fun α h => le_of_eq (hrad_deg α h))
    simpa [mul_comm] using support_pow_totalDeg_le h1r N
  have hmult_top : homogPart (2 * N) mult = rad ^ N := by
    dsimp only [mult]
    clear heq hmult_le
    induction N with
    | zero =>
        apply MvPolynomial.ext
        intro α
        rw [pow_zero, pow_zero, mul_zero, coeff_homogPart]
        by_cases h0 : totalDeg α = 0
        · rw [if_pos h0]
        · rw [if_neg h0]
          symm
          by_contra hne
          exact h0 (support_C_totalDeg_eq_zero 1 α (by simpa using MvPolynomial.mem_support_iff.mpr hne))
    | succ m ih =>
        rw [pow_succ, pow_succ, show 2 * (m + 1) = m * 2 + 2 by omega]
        have h1r : ∀ α ∈ (1 + rad).support, totalDeg α ≤ 2 :=
          support_add_totalDeg_le
            (fun α h => by have := support_C_totalDeg_eq_zero (n := 7) 1 α (by simpa using h); omega)
            (fun α h => le_of_eq (hrad_deg α h))
        rw [homogPart_mul_top (support_pow_totalDeg_le h1r m) h1r, show m * 2 = 2 * m by omega, ih]
        congr 1
        have h10 : homogPart 2 (1 : MvPolynomial (Fin 7) ℝ) = 0 :=
          homogPart_eq_zero_of_lt (fun α h => by
            have := support_C_totalDeg_eq_zero (n := 7) 1 α (by simpa using h); omega)
        rw [homogPart_add, h10, zero_add]
        apply MvPolynomial.ext
        intro α
        rw [coeff_homogPart]
        by_cases h2 : totalDeg α = 2
        · rw [if_pos h2]
        · rw [if_neg h2]
          symm
          by_contra hne
          exact h2 (hrad_deg α (MvPolynomial.mem_support_iff.mpr hne))
  have hj_le : ∀ α ∈ jPolyMv.support, totalDeg α ≤ 20 :=
    support_add_totalDeg_le (fun α h => le_of_eq (jFMv_totalDeg_eq_20 α h))
      (fun α h => le_trans (jGMv_totalDeg_le_4 α h) (by norm_num))
  have hps_bound : ∀ p ∈ ps, ∀ α ∈ p.support, totalDeg α ≤ N + 10 := by
    have hhalf := newton_polytope_sos_half (ps := ps) (fun _ => (1 : ℤ)) (2 * N + 20 : ℤ) fun β hβ => by
      rw [heq] at hβ
      have hdeg := support_mul_totalDeg_le hmult_le hj_le β hβ
      have hew : expWeight (fun _ : Fin 7 => (1 : ℤ)) β = (totalDeg β : ℤ) := by
        simp [expWeight, totalDeg]
      rw [hew]
      omega
    intro p hp α hα
    have h := hhalf p hp α hα
    have hew : expWeight (fun _ : Fin 7 => (1 : ℤ)) α = (totalDeg α : ℤ) := by
      simp [expWeight, totalDeg]
    rw [hew] at h
    omega
  have htop_sos : mvSos (ps.map (homogPart (N + 10))) = rad ^ N * jFMv := by
    rw [← homogPart_mvSos_top (N + 10) ps hps_bound, heq]
    rw [show 2 * (N + 10) = 2 * N + 20 by omega, homogPart_mul_top hmult_le hj_le, hmult_top]
    congr 1
    unfold jPolyMv
    have hG0 : homogPart 20 jGMv = 0 := homogPart_eq_zero_of_lt (fun α h => by
      have := jGMv_totalDeg_le_4 α h; omega)
    rw [homogPart_add, hG0, add_zero]
    apply MvPolynomial.ext
    intro α
    rw [coeff_homogPart]
    by_cases h20 : totalDeg α = 20
    · rw [if_pos h20]
    · rw [if_neg h20]
      symm
      by_contra hne
      exact h20 (jFMv_totalDeg_eq_20 α (MvPolynomial.mem_support_iff.mpr hne))
  have hnonpos := mul_jFMv_sos_implies_eval_nonpos (rad ^ N) (ps.map (homogPart (N + 10)))
    htop_sos 0 0 0
  have heval_one : MvPolynomial.eval
      ![1, jPoint 0 0, jPoint 0 1, jPoint 0 2, jPoint 0 3, 0, 0] (rad ^ N) = 1 := by
    dsimp only [rad, jPoint]
    rw [map_pow, map_sum, Fin.sum_univ_seven]
    simp
  linarith

/-- Symmetric `7 × 7` Gram matrix associated with a homogeneous degree-2 polynomial
`q ∈ MvPolynomial (Fin 7) ℝ`: `Q_{ii} = coeff (2 e_i) q` and
`Q_{ij} = (1 / 2) * coeff (e_i + e_j) q` for `i ≠ j`. -/
noncomputable def quadGram7 (q : MvPolynomial (Fin 7) ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    if i = j then MvPolynomial.coeff (Finsupp.single i 2) q
    else (1 / 2 : ℝ) * MvPolynomial.coeff (Finsupp.single i 1 + Finsupp.single j 1) q

private lemma quadGram7_symm (q : MvPolynomial (Fin 7) ℝ) :
    (quadGram7 q).transpose = quadGram7 q := by
  ext i j
  simp only [Matrix.transpose_apply, quadGram7, Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), add_comm]

private lemma quadGram7_eval (q : MvPolynomial (Fin 7) ℝ)
    (hq : ∀ α ∈ q.support, totalDeg α = 2) (v : Fin 7 → ℝ) :
    MvPolynomial.eval v q = ∑ i : Fin 7, ∑ j : Fin 7, v i * quadGram7 q i j * v j := by
  let q' : MvPolynomial (Fin 7) ℝ :=
    ∑ i : Fin 7, ∑ j : Fin 7,
      MvPolynomial.C (quadGram7 q i j) * MvPolynomial.X i * MvPolynomial.X j
  have hqq' : q = q' := by
    apply MvPolynomial.ext
    intro α
    have hcoeff_q' : MvPolynomial.coeff α q' =
        ∑ i : Fin 7, ∑ j : Fin 7,
          if Finsupp.single i 1 + Finsupp.single j 1 = α then quadGram7 q i j else 0 := by
      dsimp only [q']
      simp_rw [MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hterm : MvPolynomial.C (quadGram7 q i j) *
          (MvPolynomial.X i : MvPolynomial (Fin 7) ℝ) * MvPolynomial.X j =
          MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) (quadGram7 q i j) := by
        rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hterm, MvPolynomial.coeff_monomial]
    rw [hcoeff_q']
    by_cases hd : totalDeg α = 2
    · have hex : ∃ i : Fin 7, α i ≥ 1 := by
        by_contra h0
        push Not at h0
        have : totalDeg α = 0 := Finset.sum_eq_zero fun i _ => by have := h0 i; omega
        omega
      rcases hex with ⟨i, hi⟩
      by_cases hi2 : α i = 2
      · have hα_eq : α = Finsupp.single i 2 := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [hi2]
          · simp only [Finsupp.single_eq_of_ne hk]
            have hle : α i + α k ≤ totalDeg α := by
              unfold totalDeg
              have hsub : ({i, k} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset (f := fun m : Fin 7 => α m) hsub
              rw [Finset.sum_pair (Ne.symm hk)] at hsum
              exact hsum
            omega
        subst hα_eq
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · have h11 : Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 := by
              ext k; by_cases hk : k = i <;> simp [hk]
            rw [if_pos h11]
            simp [quadGram7]
          · intro j _ hji
            refine if_neg fun h => hji ?_
            have := congrFun (congrArg DFunLike.coe h) j
            simp [Finsupp.single_eq_of_ne hji] at this
          · intro h; exact False.elim (h (Finset.mem_univ i))
        · intro k _ hki
          refine Finset.sum_eq_zero fun j _ => if_neg fun h => hki ?_
          have := congrFun (congrArg DFunLike.coe h) k
          simp [Finsupp.single_eq_of_ne hki] at this
        · intro h; exact False.elim (h (Finset.mem_univ i))
      · have hi1 : α i = 1 := by
          have : α i ≤ totalDeg α := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hex2 : ∃ j : Fin 7, j ≠ i ∧ α j ≥ 1 := by
          by_contra hnone
          push Not at hnone
          have hsum : totalDeg α = α i := by
            unfold totalDeg
            rw [Finset.sum_eq_single i]
            · intro k _ hki; have := hnone k hki; omega
            · intro h; exact False.elim (h (Finset.mem_univ i))
          omega
        rcases hex2 with ⟨j, hji, hj⟩
        have hj1 : α j = 1 := by
          have hle : α i + α j ≤ totalDeg α := by
            unfold totalDeg
            have hsub : ({i, j} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset (f := fun m : Fin 7 => α m) hsub
            rw [Finset.sum_pair (Ne.symm hji)] at hsum
            exact hsum
          omega
        have hα_eq : α = Finsupp.single i 1 + Finsupp.single j 1 := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hi1, Finsupp.single_eq_of_ne (Ne.symm hji)]
          · by_cases hkj : k = j
            · subst hkj; simp [hj1, Finsupp.single_eq_of_ne hji]
            · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hki,
                Finsupp.single_eq_of_ne hkj, add_zero]
              have hle : α i + α j + α k ≤ totalDeg α := by
                unfold totalDeg
                have hsub : ({i, j, k} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
                have hsum := Finset.sum_le_sum_of_subset (f := fun m : Fin 7 => α m) hsub
                rw [Finset.sum_insert (by simp [Ne.symm hji, Ne.symm hki]),
                  Finset.sum_pair (Ne.symm hkj)] at hsum
                omega
              omega
        subst hα_eq
        have hsum_ij :
            (∑ a : Fin 7, ∑ b : Fin 7,
              if Finsupp.single a 1 + Finsupp.single b 1 =
                Finsupp.single i 1 + Finsupp.single j 1
              then quadGram7 q a b else 0) =
            quadGram7 q i j + quadGram7 q j i := by
          have hsplit_a : ∀ a : Fin 7,
              (∑ b : Fin 7,
                if Finsupp.single a 1 + Finsupp.single b 1 =
                  Finsupp.single i 1 + Finsupp.single j 1
                then quadGram7 q a b else 0) =
              if a = i then quadGram7 q i j else if a = j then quadGram7 q j i else 0 := by
            intro a
            by_cases hai : a = i
            · subst hai
              rw [if_pos rfl, Finset.sum_eq_single j]
              · rw [if_pos rfl]
              · intro b _ hbj
                refine if_neg fun h => hbj ?_
                have := congrFun (congrArg DFunLike.coe h) b
                simp [Finsupp.single_eq_of_ne hbj] at this
              · intro h; exact False.elim (h (Finset.mem_univ j))
            · rw [if_neg hai]
              by_cases haj : a = j
              · subst haj
                rw [if_pos rfl, Finset.sum_eq_single i]
                · rw [if_pos (add_comm _ _)]
                · intro b _ hbi
                  refine if_neg fun h => hbi ?_
                  have := congrFun (congrArg DFunLike.coe h) b
                  simp [Finsupp.single_eq_of_ne hbi] at this
                · intro h; exact False.elim (h (Finset.mem_univ i))
              · rw [if_neg haj]
                refine Finset.sum_eq_zero fun b _ => if_neg fun h => ?_
                have := congrFun (congrArg DFunLike.coe h) a
                simp [Finsupp.single_eq_of_ne hai, Finsupp.single_eq_of_ne haj] at this
          simp_rw [hsplit_a]
          rw [Finset.sum_eq_add i j (Ne.symm hji)]
          · simp [hji]
          · rintro c _ ⟨hci, hcj⟩; simp [hci, hcj]
          · intro h; exact False.elim (h (Finset.mem_univ i))
          · intro h; exact False.elim (h (Finset.mem_univ j))
        rw [hsum_ij]
        simp only [quadGram7, Matrix.of_apply, if_neg (Ne.symm hji), if_neg hji]
        rw [add_comm (Finsupp.single j 1)]
        ring
    · have hc0 : MvPolynomial.coeff α q = 0 := by
        by_contra hne
        exact hd (hq α (MvPolynomial.mem_support_iff.mpr hne))
      rw [hc0]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg fun h => hd ?_
      rw [← h, totalDeg_add]
      have h1 : ∀ k : Fin 7, totalDeg (Finsupp.single k 1) = 1 := fun k => by
        unfold totalDeg
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hne; simp [Finsupp.single_eq_of_ne hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ k))
      rw [h1 i, h1 j]
  have hev : MvPolynomial.eval v q = MvPolynomial.eval v q' := congrArg (MvPolynomial.eval v) hqq'
  rw [hev]
  dsimp only [q']
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma poly_deg_le2_decomp (h : MvPolynomial (Fin 7) ℝ)
    (hdeg : ∀ α ∈ h.support, totalDeg α ≤ 2) :
    h = homogPart 2 h + homogPart 1 h + homogPart 0 h := by
  apply MvPolynomial.ext
  intro α
  simp only [MvPolynomial.coeff_add, coeff_homogPart]
  by_cases hα : α ∈ h.support
  · have hle := hdeg α hα
    have h012 : totalDeg α = 0 ∨ totalDeg α = 1 ∨ totalDeg α = 2 := by omega
    rcases h012 with hd | hd | hd <;> simp [hd]
  · rw [MvPolynomial.notMem_support_iff.mp hα]
    split_ifs <;> ring

/-- **Complete Gap-Free All-Degree Bad-Locus Quadratic-Multiplier Obstruction:**
No nonzero polynomial `h ∈ ℝ[s, z_0, z_1, z_2, z_3, r, v]` of total degree `≤ 2`
(homogeneous or inhomogeneous, explicitly killing `h = r^2` and all mixed/affine
quadratics) makes `h * J` a sum of squares of any degree. -/
theorem J_no_quadratic_multiplier
    (h : MvPolynomial (Fin 7) ℝ) (hne : h ≠ 0)
    (hdeg : ∀ α ∈ h.support, totalDeg α ≤ 2)
    (ps : List (MvPolynomial (Fin 7) ℝ)) :
    mvSos ps ≠ h * jPolyMv := by
  intro heq
  have hh_nonneg : ∀ v : Fin 7 → ℝ, 0 ≤ MvPolynomial.eval v h := by
    intro v
    have hsos_nonneg : 0 ≤ MvPolynomial.eval v (mvSos ps) := by
      clear heq
      induction ps with
      | nil => simp [mvSos]
      | cons p ps ih =>
          have hcons : mvSos (p :: ps) = p ^ 2 + mvSos ps := by simp [mvSos]
          rw [hcons, map_add, map_pow]
          exact add_nonneg (sq_nonneg _) ih
    rw [heq, map_mul] at hsos_nonneg
    exact nonneg_of_mul_nonneg_left hsos_nonneg (jPolyMv_eval_pos v)
  let q := homogPart 2 h
  let l := homogPart 1 h
  let c := homogPart 0 h
  have hdecomp : h = q + l + c := poly_deg_le2_decomp h hdeg
  have hq_nonneg : ∀ v : Fin 7 → ℝ, 0 ≤ MvPolynomial.eval v q := by
    intro v
    by_contra hlt
    push Not at hlt
    set qv := MvPolynomial.eval v q
    set lv := MvPolynomial.eval v l
    set cv := MvPolynomial.eval v c
    set t : ℝ := 1 + (|lv| + |cv|) / (-qv)
    have hneg_qv : 0 < -qv := by linarith
    have ht1 : 1 ≤ t := by
      dsimp only [t]
      have : 0 ≤ (|lv| + |cv|) / (-qv) := div_nonneg (by positivity) (le_of_lt hneg_qv)
      linarith
    have hev : MvPolynomial.eval (fun k => t * v k) h = t ^ 2 * qv + t * lv + cv := by
      rw [hdecomp, map_add, map_add,
        eval_homog_scale 2 q (fun α hα => homogPart_support_deg 2 h hα),
        eval_homog_scale 1 l (fun α hα => homogPart_support_deg 1 h hα),
        eval_homog_scale 0 c (fun α hα => homogPart_support_deg 0 h hα)]
      simp [qv, lv, cv]
    have hge := hh_nonneg (fun k => t * v k)
    rw [hev] at hge
    have ht_mul : t * (-qv) = -qv + |lv| + |cv| := by
      have hqv_ne : qv ≠ 0 := by linarith
      dsimp only [t]
      field_simp [hqv_ne]
      ring
    have h1 : t * lv ≤ t * |lv| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
    have h2 : cv ≤ t * |cv| := by
      calc cv ≤ |cv| := le_abs_self _
        _ = 1 * |cv| := (one_mul _).symm
        _ ≤ t * |cv| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
    nlinarith
  have hj_le : ∀ α ∈ jPolyMv.support, totalDeg α ≤ 20 :=
    support_add_totalDeg_le (fun α h => le_of_eq (jFMv_totalDeg_eq_20 α h))
      (fun α h => le_trans (jGMv_totalDeg_le_4 α h) (by norm_num))
  have hj_top : homogPart 20 jPolyMv = jFMv := by
    unfold jPolyMv
    have hG0 : homogPart 20 jGMv = 0 := homogPart_eq_zero_of_lt (fun α h => by
      have := jGMv_totalDeg_le_4 α h; omega)
    rw [homogPart_add, hG0, add_zero]
    apply MvPolynomial.ext
    intro α
    rw [coeff_homogPart]
    by_cases h20 : totalDeg α = 20
    · rw [if_pos h20]
    · rw [if_neg h20]
      symm
      by_contra hne20
      exact h20 (jFMv_totalDeg_eq_20 α (MvPolynomial.mem_support_iff.mpr hne20))
  by_cases hq0 : q = 0
  · have hl0 : ∀ v : Fin 7 → ℝ, MvPolynomial.eval v l = 0 := by
      intro v
      by_contra hlv_ne
      set lv := MvPolynomial.eval v l
      set cv := MvPolynomial.eval v c
      set t : ℝ := -(cv + 1) / lv
      have hev : MvPolynomial.eval (fun k => t * v k) h = t * lv + cv := by
        rw [hdecomp, hq0, zero_add, map_add,
          eval_homog_scale 1 l (fun α hα => homogPart_support_deg 1 h hα),
          eval_homog_scale 0 c (fun α hα => homogPart_support_deg 0 h hα)]
        simp [lv, cv]
      have hge := hh_nonneg (fun k => t * v k)
      rw [hev] at hge
      have htl : t * lv = -(cv + 1) := div_mul_cancel₀ _ hlv_ne
      linarith
    have hl_eq0 : l = 0 := by
      apply MvPolynomial.ext
      intro α
      rw [MvPolynomial.coeff_zero]
      by_cases hd : totalDeg α = 1
      · have hex : ∃ k : Fin 7, α = Finsupp.single k 1 := by
          have hex1 : ∃ k : Fin 7, α k ≥ 1 := by
            by_contra hnone
            push Not at hnone
            have : totalDeg α = 0 := Finset.sum_eq_zero fun k _ => by have := hnone k; omega
            omega
          rcases hex1 with ⟨k, hk⟩
          refine ⟨k, Finsupp.ext fun m => ?_⟩
          by_cases hmk : m = k
          · subst hmk
            have hle : α m ≤ totalDeg α :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
            simp; omega
          · simp only [Finsupp.single_eq_of_ne hmk]
            have hle : α k + α m ≤ totalDeg α := by
              unfold totalDeg
              have hsub : ({k, m} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset (f := fun r : Fin 7 => α r) hsub
              rw [Finset.sum_pair (Ne.symm hmk)] at hsum
              exact hsum
            omega
        rcases hex with ⟨k, rfl⟩
        have hev_ek := hl0 (fun m => if m = k then 1 else 0)
        rw [MvPolynomial.eval_eq'] at hev_ek
        have hsum_single :
            ∑ β ∈ l.support, MvPolynomial.coeff β l *
              ∏ m : Fin 7, (if m = k then (1 : ℝ) else 0) ^ β m =
            MvPolynomial.coeff (Finsupp.single k 1) l := by
          by_cases hmem : Finsupp.single k 1 ∈ l.support
          · rw [Finset.sum_eq_single (Finsupp.single k 1)]
            · have : ∏ m : Fin 7, (if m = k then (1 : ℝ) else 0) ^ (Finsupp.single k 1 m) = 1 := by
                refine Finset.prod_eq_one fun m _ => ?_
                by_cases hm : m = k <;> simp [hm]
              rw [this, mul_one]
            · intro β hβ hneβ
              have hdβ : totalDeg β = 1 := homogPart_support_deg 1 h hβ
              have hne_k : ∃ m : Fin 7, m ≠ k ∧ β m ≥ 1 := by
                by_contra hnone
                push Not at hnone
                apply hneβ
                ext m
                by_cases hm : m = k
                · subst hm
                  have hsum : totalDeg β = β m := by
                    unfold totalDeg
                    rw [Finset.sum_eq_single m]
                    · intro r _ hrm; have := hnone r hrm; omega
                    · intro h; exact False.elim (h (Finset.mem_univ m))
                  simp; omega
                · simp [Finsupp.single_eq_of_ne hm]; have := hnone m hm; omega
              rcases hne_k with ⟨m, hmk, hm1⟩
              have hzero : ∏ r : Fin 7, (if r = k then (1 : ℝ) else 0) ^ β r = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hmk, zero_pow (by omega : β m ≠ 0)])
              rw [hzero, mul_zero]
            · intro h; exact False.elim (h hmem)
          · rw [MvPolynomial.notMem_support_iff.mp hmem]
            refine Finset.sum_eq_zero fun β hβ => ?_
            have hneβ : β ≠ Finsupp.single k 1 := fun he => hmem (he ▸ hβ)
            have hdβ : totalDeg β = 1 := homogPart_support_deg 1 h hβ
            have hne_k : ∃ m : Fin 7, m ≠ k ∧ β m ≥ 1 := by
              by_contra hnone
              push Not at hnone
              apply hneβ
              ext m
              by_cases hm : m = k
              · subst hm
                have hsum : totalDeg β = β m := by
                  unfold totalDeg
                  rw [Finset.sum_eq_single m]
                  · intro r _ hrm; have := hnone r hrm; omega
                  · intro h; exact False.elim (h (Finset.mem_univ m))
                simp; omega
              · simp [Finsupp.single_eq_of_ne hm]; have := hnone m hm; omega
            rcases hne_k with ⟨m, hmk, hm1⟩
            have hzero : ∏ r : Fin 7, (if r = k then (1 : ℝ) else 0) ^ β r = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hmk, zero_pow (by omega : β m ≠ 0)])
            rw [hzero, mul_zero]
        linarith
      · by_contra hne0
        exact hd (homogPart_support_deg 1 h (MvPolynomial.mem_support_iff.mpr hne0))
    have hh_eq_c : h = c := by rw [hdecomp, hq0, hl_eq0, zero_add, zero_add]
    have hc_le : ∀ α ∈ h.support, totalDeg α ≤ 0 := fun α hα => by
      rw [hh_eq_c] at hα
      exact le_of_eq (homogPart_support_deg 0 h hα)
    have hps_bound : ∀ p ∈ ps, ∀ α ∈ p.support, totalDeg α ≤ 10 := by
      have hhalf := newton_polytope_sos_half (ps := ps) (fun _ => (1 : ℤ)) 20 fun β hβ => by
        rw [heq] at hβ
        have hdeg := support_mul_totalDeg_le hc_le hj_le β hβ
        have hew : expWeight (fun _ : Fin 7 => (1 : ℤ)) β = (totalDeg β : ℤ) := by
          simp [expWeight, totalDeg]
        rw [hew]; omega
      intro p hp α hα
      have h1 := hhalf p hp α hα
      have hew : expWeight (fun _ : Fin 7 => (1 : ℤ)) α = (totalDeg α : ℤ) := by
        simp [expWeight, totalDeg]
      rw [hew] at h1; omega
    have htop_sos : mvSos (ps.map (homogPart 10)) = c * jFMv := by
      rw [← homogPart_mvSos_top 10 ps hps_bound, heq,
        show (2 * 10 : ℕ) = 0 + 20 by norm_num, homogPart_mul_top hc_le hj_le, hj_top]
    have hnonpos := mul_jFMv_sos_implies_eval_nonpos c (ps.map (homogPart 10)) htop_sos 0 0 0
    have hc_eq_C : c = MvPolynomial.C (MvPolynomial.coeff 0 c) := by
      apply MvPolynomial.ext
      intro α
      rw [MvPolynomial.coeff_C]
      by_cases h0 : α = 0
      · subst h0; simp
      · rw [if_neg (Ne.symm h0)]
        by_contra hne0
        have hd0 := homogPart_support_deg 0 h (MvPolynomial.mem_support_iff.mpr hne0)
        apply h0
        ext k
        have hle : α k ≤ totalDeg α :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        simp; omega
    have hc0_ne : MvPolynomial.coeff 0 c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc_eq_C
      exact hne (hh_eq_c.trans hc_eq_C)
    have hc0_nonneg : 0 ≤ MvPolynomial.coeff 0 c := by
      have h0 := hh_nonneg 0
      rw [hh_eq_c, hc_eq_C, MvPolynomial.eval_C] at h0
      exact h0
    rw [hc_eq_C, MvPolynomial.eval_C] at hnonpos
    exact hc0_ne (le_antisymm hnonpos hc0_nonneg)
  · have hps_bound : ∀ p ∈ ps, ∀ α ∈ p.support, totalDeg α ≤ 11 := by
      have hhalf := newton_polytope_sos_half (ps := ps) (fun _ => (1 : ℤ)) 22 fun β hβ => by
        rw [heq] at hβ
        have hdeg' := support_mul_totalDeg_le hdeg hj_le β hβ
        have hew : expWeight (fun _ : Fin 7 => (1 : ℤ)) β = (totalDeg β : ℤ) := by
          simp [expWeight, totalDeg]
        rw [hew]; omega
      intro p hp α hα
      have h1 := hhalf p hp α hα
      have hew : expWeight (fun _ : Fin 7 => (1 : ℤ)) α = (totalDeg α : ℤ) := by
        simp [expWeight, totalDeg]
      rw [hew] at h1; omega
    have htop_sos : mvSos (ps.map (homogPart 11)) = q * jFMv := by
      rw [← homogPart_mvSos_top 11 ps hps_bound, heq,
        show (2 * 11 : ℕ) = 2 + 20 by norm_num, homogPart_mul_top hdeg hj_le, hj_top]
    have hq_zero_at : ∀ (i0 : Fin 5) (r0 v0 : ℝ),
        MvPolynomial.eval ![1, jPoint i0 0, jPoint i0 1, jPoint i0 2, jPoint i0 3, r0, v0] q = 0 :=
      fun i0 r0 v0 => le_antisymm
        (mul_jFMv_sos_implies_eval_nonpos q (ps.map (homogPart 11)) htop_sos i0 r0 v0)
        (hq_nonneg _)
    have hQ_zero : quadGram7 q = 0 := by
      refine psd_quad_zero_on_seven_points (quadGram7 q) (quadGram7_symm q)
        (fun v => by
          rw [← quadGram7_eval q (fun α hα => homogPart_support_deg 2 h hα) v]
          exact hq_nonneg v)
        (fun r => by
          rw [← quadGram7_eval q (fun α hα => homogPart_support_deg 2 h hα)]
          fin_cases r
          · have hpt : sevenPointMatrixK ℝ 0 = ![1, jPoint 0 0, jPoint 0 1, jPoint 0 2, jPoint 0 3, 0, 0] := by
              ext k; fin_cases k <;> simp [sevenPointMatrixK, sevenPointMatrix, jPoint]
            exact congrArg (fun v => MvPolynomial.eval v q) hpt |>.trans (hq_zero_at 0 0 0)
          · have hpt : sevenPointMatrixK ℝ 1 = ![1, jPoint 1 0, jPoint 1 1, jPoint 1 2, jPoint 1 3, 0, 0] := by
              ext k; fin_cases k <;> simp [sevenPointMatrixK, sevenPointMatrix, jPoint]
            exact congrArg (fun v => MvPolynomial.eval v q) hpt |>.trans (hq_zero_at 1 0 0)
          · have hpt : sevenPointMatrixK ℝ 2 = ![1, jPoint 2 0, jPoint 2 1, jPoint 2 2, jPoint 2 3, 0, 0] := by
              ext k; fin_cases k <;> simp [sevenPointMatrixK, sevenPointMatrix, jPoint] <;> norm_num
            exact congrArg (fun v => MvPolynomial.eval v q) hpt |>.trans (hq_zero_at 2 0 0)
          · have hpt : sevenPointMatrixK ℝ 3 = ![1, jPoint 3 0, jPoint 3 1, jPoint 3 2, jPoint 3 3, 0, 0] := by
              ext k; fin_cases k <;> simp [sevenPointMatrixK, sevenPointMatrix, jPoint] <;> norm_num
            exact congrArg (fun v => MvPolynomial.eval v q) hpt |>.trans (hq_zero_at 3 0 0)
          · have hpt : sevenPointMatrixK ℝ 4 = ![1, jPoint 4 0, jPoint 4 1, jPoint 4 2, jPoint 4 3, 0, 0] := by
              ext k; fin_cases k <;> simp [sevenPointMatrixK, sevenPointMatrix, jPoint] <;> norm_num
            exact congrArg (fun v => MvPolynomial.eval v q) hpt |>.trans (hq_zero_at 4 0 0)
          · have hpt : sevenPointMatrixK ℝ 5 = ![1, jPoint 0 0, jPoint 0 1, jPoint 0 2, jPoint 0 3, 1, 0] := by
              ext k; fin_cases k <;> simp [sevenPointMatrixK, sevenPointMatrix, jPoint]
            exact congrArg (fun v => MvPolynomial.eval v q) hpt |>.trans (hq_zero_at 0 1 0)
          · have hpt : sevenPointMatrixK ℝ 6 = ![1, jPoint 0 0, jPoint 0 1, jPoint 0 2, jPoint 0 3, 0, 1] := by
              ext k; fin_cases k <;> simp [sevenPointMatrixK, sevenPointMatrix, jPoint]
            exact congrArg (fun v => MvPolynomial.eval v q) hpt |>.trans (hq_zero_at 0 0 1))
    apply hq0
    apply MvPolynomial.ext
    intro α
    rw [MvPolynomial.coeff_zero]
    by_cases hα : α ∈ q.support
    · have hd2 : totalDeg α = 2 := homogPart_support_deg 2 h hα
      have hex : ∃ i : Fin 7, α i ≥ 1 := by
        by_contra hnone; push Not at hnone
        have : totalDeg α = 0 := Finset.sum_eq_zero fun k _ => by have := hnone k; omega
        omega
      rcases hex with ⟨i, hi⟩
      by_cases hi2 : α i = 2
      · have hα_eq : α = Finsupp.single i 2 := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [hi2]
          · simp only [Finsupp.single_eq_of_ne hk]
            have hle : α i + α k ≤ totalDeg α := by
              unfold totalDeg
              have hsub : ({i, k} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset (f := fun m : Fin 7 => α m) hsub
              rw [Finset.sum_pair (Ne.symm hk)] at hsum
              exact hsum
            omega
        subst hα_eq
        have := congrFun (congrFun hQ_zero i) i
        simpa [quadGram7] using this
      · have hi1 : α i = 1 := by
          have : α i ≤ totalDeg α :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hex2 : ∃ j : Fin 7, j ≠ i ∧ α j ≥ 1 := by
          by_contra hnone; push Not at hnone
          have hsum : totalDeg α = α i := by
            unfold totalDeg
            rw [Finset.sum_eq_single i]
            · intro k _ hki; have := hnone k hki; omega
            · intro h; exact False.elim (h (Finset.mem_univ i))
          omega
        rcases hex2 with ⟨j, hji, hj⟩
        have hj1 : α j = 1 := by
          have hle : α i + α j ≤ totalDeg α := by
            unfold totalDeg
            have hsub : ({i, j} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset (f := fun m : Fin 7 => α m) hsub
            rw [Finset.sum_pair (Ne.symm hji)] at hsum
            exact hsum
          omega
        have hα_eq : α = Finsupp.single i 1 + Finsupp.single j 1 := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hi1, Finsupp.single_eq_of_ne (Ne.symm hji)]
          · by_cases hkj : k = j
            · subst hkj; simp [hj1, Finsupp.single_eq_of_ne hji]
            · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hki,
                Finsupp.single_eq_of_ne hkj, add_zero]
              have hle : α i + α j + α k ≤ totalDeg α := by
                unfold totalDeg
                have hsub : ({i, j, k} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
                have hsum := Finset.sum_le_sum_of_subset (f := fun m : Fin 7 => α m) hsub
                rw [Finset.sum_insert (by simp [Ne.symm hji, Ne.symm hki]),
                  Finset.sum_pair (Ne.symm hkj)] at hsum
                omega
              omega
        subst hα_eq
        have := congrFun (congrFun hQ_zero i) j
        simp only [quadGram7, Matrix.of_apply, if_neg (Ne.symm hji), Matrix.zero_apply] at this
        linarith
    · exact MvPolynomial.notMem_support_iff.mp hα

end Max.Hypotheses.NonSos.BadLocusMultiplierObstruction
