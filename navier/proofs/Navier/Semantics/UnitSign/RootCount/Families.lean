import Navier.Semantics.UnitSign.RootCount.Count
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-! Explicit families against the tangent-disc counts (J7, J8).

* J7, the count is not bounded in the degree at height one (`charge_card_unbounded`). For
  `m ≥ 110 K^2` the polynomial `1 + X^m - X^(2m)`, coefficients in `{-1, 0, 1}`, positive on
  `[0, 1]`, has at least `K` charged roots: `z_j = r e^(i θ_j)`, `r = |ψ|^(1/m)`,
  `θ_j = π (2j + 1)/m`, `j < K`, with `z_j^m = ψ = (1 - √5)/2` a root of `1 + y - y^2`. They
  lie in `T` because `r ≤ 1 - log φ / (2m) < 1 - θ_j^2/2 ≤ cos θ_j`. Rate `√(d/220) - 1`
  (`charge_card_unbounded_sqrt`), against the upper bound `5 d^(2/3)`; Erdős-Turán is not used.
* J8, sharpness of J1 (`tangent_weighted_sharp`): `(3X^2 - 3X + 1)^k` has all `2k` roots at
  `1/2 ± i/(2√3)` in `T`, so the left side of J1 is `k`, while its height is at most `12^k`:
  the left side is at least `log H / log 12`.
* J8, depth at bounded real distance (`dip_deep_root`): for `k ≥ 2` the landed dip
  `X^(2k) + (3X - 1)^2` (height 9) has a charged root within `(2/3) 3^(-k)` of `1/3`, so
  `Im z < 3^(-d/2)` with `1 - Re z > 1/2`. At height one (`well_deep_root`), for `k ≥ 18`,
  `1 - X - X^2 + X^4 - X^5 + X^7 + X^8 + X^(2k) = (1 - X + X^2)(1 - X^2 - X^3)^2 + X^(2k)` has a
  charged root with `Im z < (4/5)^k` and `1 - Re z > 1/10`; the proof finds it within `α^k` of
  the zero `α ∈ [2/3, 4/5]` of `1 - x^2 - x^3`. J1 and J5
  allow this: they bound how many roots sit far from `1` or deep inside the unit disc, never how
  close a root sits to the real axis. -/

namespace Navier.Semantics.UnitSign

open Polynomial ComplexConjugate Real
open RootCount

set_option autoImplicit false

noncomputable section

namespace RootCount

/-! J7: the golden family. -/

/-- `1 + X^m - X^(2m)`. -/
abbrev golden (m : ℕ) : ℤ[X] := 1 + X ^ m - X ^ (2 * m)

theorem golden_coeff (m i : ℕ) : |(golden m).coeff i| ≤ 1 := by
  simp only [golden, coeff_add, coeff_sub, coeff_one, coeff_X_pow]
  split_ifs <;> simp_all

theorem golden_natDegree {m : ℕ} (hm : 1 ≤ m) : (golden m).natDegree = 2 * m := by
  have h1 : (1 + X ^ m : ℤ[X]).natDegree < (X ^ (2 * m) : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (1 + X ^ m : ℤ[X]).natDegree ≤ m := by
          refine (natDegree_add_le _ _).trans ?_
          simp
      _ < 2 * m := by omega
  rw [golden, sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt (by rwa [natDegree_neg]),
    natDegree_neg, natDegree_X_pow]

theorem golden_pos (m : ℕ) : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (golden m) := by
  intro u hu
  simp only [golden, map_add, map_sub, map_one, map_pow, aeval_X]
  have h1 : u ^ m ≤ 1 := pow_le_one₀ hu.1 hu.2
  have h0 : 0 ≤ u ^ m := pow_nonneg hu.1 m
  rw [pow_mul', sq]
  nlinarith

theorem golden_map (m : ℕ) :
    ((golden m).map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) = 1 + X ^ m - X ^ (2 * m) := by
  simp [golden]

/-- `log φ ∈ [3/8, 1]`. -/
theorem log_goldenRatio_mem : 3 / 8 ≤ Real.log goldenRatio ∧ Real.log goldenRatio ≤ 1 := by
  have hφ0 := goldenRatio_pos
  have hφ2 := goldenRatio_lt_two
  have hφ : goldenRatio ≤ 13 / 8 := by
    rw [goldenRatio]
    have : √5 ≤ 9 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hφ0
    rw [inv_goldenRatio] at h
    have hψ : goldenConj = 1 - goldenRatio := one_sub_goldenConj.symm
    linarith
  · have h := Real.log_le_sub_one_of_pos hφ0
    linarith

/-- The modulus `r = exp(log|ψ| / m) = exp(-log φ / m)`. -/
def goldenRadius (m : ℕ) : ℝ := Real.exp (-Real.log goldenRatio / m)

/-- The angle `θ_j = π (2j + 1) / m`. -/
def goldenAngle (m j : ℕ) : ℝ := π * (2 * j + 1) / m

/-- The root `z_j = r e^(i θ_j)`. -/
def goldenRoot (m j : ℕ) : ℂ :=
  (goldenRadius m : ℂ) * Complex.exp ((goldenAngle m j : ℂ) * Complex.I)

theorem goldenRoot_pow {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : goldenRoot m j ^ m = goldenConj := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hr : goldenRadius m ^ m = -goldenConj := by
    rw [goldenRadius, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0, Real.exp_neg,
      Real.exp_log goldenRatio_pos, inv_goldenRatio]
  have he : Complex.exp ((goldenAngle m j : ℂ) * Complex.I) ^ m = -1 := by
    rw [← Complex.exp_nat_mul]
    have e : (m : ℂ) * ((goldenAngle m j : ℂ) * Complex.I) = ((2 * j + 1 : ℕ) : ℂ) *
        ((π : ℂ) * Complex.I) := by
      simp only [goldenAngle]
      push_cast
      field_simp
    rw [e, Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_succ, pow_mul]
    simp
  rw [goldenRoot, mul_pow, he, ← Complex.ofReal_pow, hr]
  push_cast
  ring

theorem goldenRoot_isRoot {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (((golden m).map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).IsRoot (goldenRoot m j) := by
  rw [golden_map, IsRoot, eval_sub, eval_add, eval_one, eval_pow, eval_pow, eval_X, pow_mul',
    goldenRoot_pow hm]
  have h := goldenConj_sq
  have h' : ((goldenConj : ℝ) : ℂ) ^ 2 = goldenConj + 1 := by exact_mod_cast h
  rw [h']
  ring

theorem goldenRoot_mem {K m j : ℕ} (hm : 110 * K ^ 2 ≤ m) (hj : j < K) :
    goldenRoot m j ∈ Charge.roots ((golden m).map (Int.castRingHom ℝ)) := by
  have hK : 1 ≤ K := by omega
  have hm1 : 1 ≤ m := by nlinarith
  have hmR : (110 : ℝ) * K ^ 2 ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by positivity
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hjK : (2 * j + 1 : ℝ) ≤ 2 * K := by
    have : j + 1 ≤ K := hj
    have : (j : ℝ) + 1 ≤ K := by exact_mod_cast this
    linarith
  set r := goldenRadius m with hr
  set θ := goldenAngle m j with hθ
  obtain ⟨hL1, hL2⟩ := log_goldenRatio_mem
  set L := Real.log goldenRatio with hLdef
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hr0 : 0 < r := Real.exp_pos _
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hθ0 : 0 < θ := by simp only [hθ, goldenAngle]; positivity
  have hθπ : θ < π := by
    simp only [hθ, goldenAngle]
    rw [div_lt_iff₀ hm0]
    have h2K : (2 * K : ℝ) < 110 * K ^ 2 := by nlinarith
    have : (2 * j + 1 : ℝ) < m := by linarith
    have := mul_lt_mul_of_pos_left this hpi0
    linarith
  -- `r ≤ 1 - L / (2m)`
  have hx : L / m ≤ 1 := by
    rw [div_le_one hm0]; linarith
  have hr1 : r ≤ 1 - L / (2 * m) := by
    have h1 : 1 + L / m ≤ Real.exp (L / m) := by linarith [Real.add_one_le_exp (L / m)]
    have h2 : r * Real.exp (L / m) = 1 := by
      rw [hr, goldenRadius, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    have hx0 : 0 ≤ L / m := by positivity
    have e : L / (2 * m) = L / m / 2 := by rw [div_div, mul_comm (m : ℝ) 2]
    rw [e]
    have h3 : r * (1 + L / m) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hr0.le
      linarith
    have h4 : 1 ≤ (1 - L / m / 2) * (1 + L / m) := by nlinarith
    exact le_of_mul_le_mul_right (h3.trans h4) (by linarith)
  -- `1 - L / (2m) < 1 - θ^2/2 ≤ cos θ`
  have hθ2 : θ ^ 2 < L / m := by
    simp only [hθ, goldenAngle]
    rw [div_pow, div_lt_div_iff₀ (by positivity) hm0]
    have h1 : (π * (2 * j + 1)) ^ 2 ≤ (3.15 * (2 * K)) ^ 2 := by
      gcongr
    have h2 : (3.15 * (2 * K : ℝ)) ^ 2 < 3 / 8 * (110 * K ^ 2) := by nlinarith
    have h3 : 3 / 8 * (110 * (K : ℝ) ^ 2) ≤ L * m := by nlinarith
    nlinarith
  have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
  have hrc : r < Real.cos θ := by
    have : L / (2 * m) > θ ^ 2 / 2 := by
      rw [show L / (2 * m) = L / m / 2 by rw [div_div, mul_comm (m : ℝ) 2]]
      linarith
    linarith
  -- membership
  have hnorm : ‖goldenRoot m j‖ = r := by
    rw [goldenRoot, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
  have hre : (goldenRoot m j).re = r * Real.cos θ := by
    rw [goldenRoot, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (goldenRoot m j).im = r * Real.sin θ := by
    rw [goldenRoot, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hroot := goldenRoot_isRoot hm1 j
  have hne : ((golden m).map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h
    rw [golden_map] at h
    have := congrArg (eval 1) h
    simp at this
  refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hroot), ?_, ?_⟩
  · rw [him]; exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  · rw [norm_sub_half_lt_iff, hnorm, hre, sq]
    exact mul_lt_mul_of_pos_left hrc hr0

theorem goldenRoot_injOn {K m : ℕ} (hm : 110 * K ^ 2 ≤ m) :
    Set.InjOn (goldenRoot m) (Finset.range K : Set ℕ) := by
  intro j hj k hk h
  have hj' : j < K := Finset.mem_range.mp hj
  have hk' : k < K := Finset.mem_range.mp hk
  have hm0 : (0 : ℝ) < m := by
    have : 1 ≤ m := by nlinarith
    exact_mod_cast this
  have hre : ∀ i, (goldenRoot m i).re = goldenRadius m * Real.cos (goldenAngle m i) := fun i => by
    rw [goldenRoot, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hr0 : 0 < goldenRadius m := Real.exp_pos _
  have hcos : Real.cos (goldenAngle m j) = Real.cos (goldenAngle m k) := by
    have := congrArg Complex.re h
    rw [hre, hre] at this
    exact mul_left_cancel₀ hr0.ne' this
  have hmK : ∀ i, i < K → goldenAngle m i ≤ π := fun i hi => by
    simp only [goldenAngle]
    rw [div_le_iff₀ hm0]
    have : (2 * i + 1 : ℝ) ≤ m := by
      have h1 : 2 * i + 1 ≤ m := by nlinarith
      exact_mod_cast h1
    nlinarith [Real.pi_pos]
  have hpos : ∀ i, 0 ≤ goldenAngle m i := fun i => by simp only [goldenAngle]; positivity
  have hmono : ∀ i i', i < i' → goldenAngle m i < goldenAngle m i' := fun i i' hii => by
    simp only [goldenAngle]
    have : (i : ℝ) < i' := by exact_mod_cast hii
    gcongr
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact absurd hcos (ne_of_gt (Real.cos_lt_cos_of_nonneg_of_le_pi (hpos j) (hmK k hk')
      (hmono j k hjk)))
  · exact hjk
  · exact absurd hcos (ne_of_lt (Real.cos_lt_cos_of_nonneg_of_le_pi (hpos k) (hmK j hj')
      (hmono k j hjk)))

end RootCount

/-- J7. For `m ≥ 110 K^2` the height-one polynomial `1 + X^m - X^(2m)` (positive on `[0, 1]`,
degree `2m`) has at least `K` charged roots. -/
theorem charge_card_unbounded {K m : ℕ} (hm : 110 * K ^ 2 ≤ m) :
    K ≤ (Charge.roots ((1 + X ^ m - X ^ (2 * m) : ℤ[X]).map (Int.castRingHom ℝ))).card := by
  have h := Finset.card_le_card_of_injOn (goldenRoot m) (s := Finset.range K)
    (fun j hj => goldenRoot_mem hm (Finset.mem_range.mp hj)) (goldenRoot_injOn hm)
  rwa [Finset.card_range] at h

/-- J7, rate: at least `⌊√(m / 110)⌋` charged roots, of order `√d` in the degree `d = 2m`. -/
theorem charge_card_unbounded_sqrt (m : ℕ) :
    Nat.sqrt (m / 110) ≤
      (Charge.roots ((1 + X ^ m - X ^ (2 * m) : ℤ[X]).map (Int.castRingHom ℝ))).card :=
  charge_card_unbounded (by
    have h1 := Nat.sqrt_le' (m / 110)
    have h2 := Nat.div_mul_le_self m 110
    nlinarith)

namespace RootCount

/-! J8: sharpness of J1. -/

/-- `3X^2 - 3X + 1`, positive on `ℝ`, roots `1/2 ± i/(2√3)`. -/
abbrev tangentPair : ℤ[X] := 3 * X ^ 2 - 3 * X + 1

/-- The upper root `1/2 + i √3/6`. -/
def tangentRoot : ℂ := ⟨1 / 2, √3 / 6⟩

theorem tangentPair_factor :
    tangentPair.map (Int.castRingHom ℂ) =
      C 3 * ((X - C tangentRoot) * (X - C (conj tangentRoot))) := by
  have hsum : tangentRoot + conj tangentRoot = 1 := by
    rw [Complex.add_conj]
    simp [tangentRoot]
  have hprod : tangentRoot * conj tangentRoot = 1 / 3 := by
    rw [Complex.mul_conj, tangentRoot, Complex.normSq_mk]
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have e : (1 / 2 : ℝ) * (1 / 2) + √3 / 6 * (√3 / 6) = 1 / 3 := by nlinarith [h3]
    rw [e]
    push_cast
    ring
  have e : (X - C tangentRoot) * (X - C (conj tangentRoot)) =
      X ^ 2 - C (tangentRoot + conj tangentRoot) * X + C (tangentRoot * conj tangentRoot) := by
    simp only [C_add, C_mul]
    ring
  rw [e, hsum, hprod, map_one]
  simp only [tangentPair, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_one, Polynomial.map_ofNat]
  have h3 : (C 3 : ℂ[X]) * C (1 / 3) = 1 := by rw [← C_mul]; norm_num
  have h3' : (C 3 : ℂ[X]) = 3 := map_ofNat C 3
  rw [mul_add, h3, h3']
  ring
theorem tangentRoot_mem_T : ‖tangentRoot - (1 / 2 : ℂ)‖ < 1 / 2 := by
  rw [norm_sub_half_lt_iff, Complex.sq_norm, tangentRoot, Complex.normSq_mk]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only
  nlinarith [h3]

end RootCount

/-- J8, sharpness of J1. `(3X^2 - 3X + 1)^k` (positive on `ℝ`, value `1` at `0`) has every
coefficient of absolute value `≤ 12^k`, and its `2k` roots, all in `T` with `Re z = 1/2`, give
the left side of J1 the value `k`: at least `log H / log 12` for `H = 12^k`. -/
theorem tangent_weighted_sharp (k : ℕ) :
    (∀ i, |((3 * X ^ 2 - 3 * X + 1 : ℤ[X]) ^ k).coeff i| ≤ 12 ^ k) ∧
      ((3 * X ^ 2 - 3 * X + 1 : ℤ[X]) ^ k).eval 0 = 1 ∧
      (((((3 * X ^ 2 - 3 * X + 1 : ℤ[X]) ^ k).map (Int.castRingHom ℂ)).roots.filter
        fun z => ‖z - (1 / 2 : ℂ)‖ < 1 / 2).map fun z => 1 - z.re).sum = (k : ℝ) := by
  set a := tangentRoot
  have hmap : ((3 * X ^ 2 - 3 * X + 1 : ℤ[X]) ^ k).map (Int.castRingHom ℂ) =
      (C 3 * ((X - C a) * (X - C (conj a)))) ^ k := by
    rw [Polynomial.map_pow]
    exact congrArg (· ^ k) tangentPair_factor
  have hlin : (X - C a) * (X - C (conj a)) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero _)
  have hroots : (((3 * X ^ 2 - 3 * X + 1 : ℤ[X]) ^ k).map (Int.castRingHom ℂ)).roots =
      k • ({a} + {conj a} : Multiset ℂ) := by
    rw [hmap, roots_pow, roots_C_mul _ (by norm_num), roots_mul hlin, roots_X_sub_C,
      roots_X_sub_C]
  have haT := tangentRoot_mem_T
  have hbT : ‖conj a - (1 / 2 : ℂ)‖ < 1 / 2 := by rw [norm_conj_sub_half]; exact haT
  refine ⟨fun i => ?_, by simp, ?_⟩
  · -- coefficients through the Mahler measure
    set Q : ℂ[X] := C 3 * ((X - C a) * (X - C (conj a)))
    have hnorm : ‖a‖ ≤ 1 := by
      have h := (norm_sub_half_lt_iff a).mp haT
      have hre : a.re ≤ ‖a‖ := Complex.re_le_norm a
      nlinarith [norm_nonneg a]
    have hMQ : Q.mahlerMeasure = 3 := by
      simp only [Q]
      rw [mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_X_sub_C,
        mahlerMeasure_X_sub_C, Complex.norm_conj, max_eq_left hnorm]
      norm_num
    have hdeg : (Q ^ k).natDegree ≤ 2 * k := by
      refine (natDegree_pow_le).trans ?_
      have : Q.natDegree ≤ 2 := by
        simp only [Q]
        refine (natDegree_C_mul_le _ _).trans ?_
        refine (natDegree_mul_le).trans ?_
        rw [natDegree_X_sub_C, natDegree_X_sub_C]
      nlinarith
    have h := norm_coeff_le_choose_mul_mahlerMeasure i (Q ^ k)
    rw [mahlerMeasure_pow, hMQ] at h
    have hch : ((Q ^ k).natDegree.choose i : ℝ) ≤ 4 ^ k := by
      have h1 := Nat.choose_le_two_pow (Q ^ k).natDegree i
      have h2 : 2 ^ (Q ^ k).natDegree ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hdeg
      have h3 : (2 : ℕ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
      exact_mod_cast h1.trans (h2.trans h3.le)
    have hcoeff : ‖(Q ^ k).coeff i‖ =
        ((|((3 * X ^ 2 - 3 * X + 1 : ℤ[X]) ^ k).coeff i| : ℤ) : ℝ) := by
      rw [← hmap, coeff_map, eq_intCast, Complex.norm_intCast, Int.cast_abs]
    rw [hcoeff] at h
    have : ((|((3 * X ^ 2 - 3 * X + 1 : ℤ[X]) ^ k).coeff i| : ℤ) : ℝ) ≤ 12 ^ k := by
      calc _ ≤ ((Q ^ k).natDegree.choose i : ℝ) * 3 ^ k := h
        _ ≤ 4 ^ k * 3 ^ k := by gcongr
        _ = 12 ^ k := by rw [← mul_pow]; norm_num
    exact_mod_cast this
  · rw [hroots, Multiset.filter_eq_self.mpr fun z hz => ?_]
    · rw [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_add, Multiset.sum_add,
        Multiset.map_singleton, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.sum_singleton, Complex.conj_re, nsmul_eq_mul]
      simp [a, tangentRoot]
      norm_num
    · rcases Multiset.mem_add.mp (Multiset.mem_of_mem_nsmul hz) with h | h
      · rw [Multiset.mem_singleton.mp h]; exact haT
      · rw [Multiset.mem_singleton.mp h]; exact hbT

namespace RootCount

/-! J8: a deep root at bounded distance from `1`. -/

/-- `4k ≤ 3^k` for `k ≥ 2`. -/
theorem four_mul_le_three_pow {k : ℕ} (hk : 2 ≤ k) : 4 * k ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ≤ 3 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn)
    rw [pow_succ]
    omega

end RootCount

/-- J8, depth at bounded real distance. For `k ≥ 2` the dip `X^(2k) + (3X - 1)^2` (height `9`,
positive on `[0, 1]`) has a charged root `z` with `|z - 1/3| < (2/3) 3^(-k)`: `Im z < 3^(-k)`,
exponentially small in the degree `2k`, while `1 - Re z > 1/2`. -/
theorem dip_deep_root {k : ℕ} (hk : 2 ≤ k) :
    ∃ z ∈ Charge.roots (X ^ (2 * k) + (C (3 : ℝ) * X - 1) ^ 2 : ℝ[X]),
      ‖z - (1 / 3 : ℂ)‖ < 2 / 3 * (1 / 3) ^ k ∧ z.im < (1 / 3) ^ k ∧ 1 / 2 < 1 - z.re := by
  set P : ℝ[X] := X ^ (2 * k) + (C (3 : ℝ) * X - 1) ^ 2 with hP
  set F := P.map (algebraMap ℝ ℂ) with hF
  have hFe : ∀ z : ℂ, F.eval z = z ^ (2 * k) + (3 * z - 1) ^ 2 := fun z => by
    simp [hF, hP]
  set t : ℝ := (1 / 3) ^ k with ht
  have ht0 : 0 < t := by positivity
  have ht9 : t ≤ 1 / 9 := by
    rw [ht]
    calc ((1 : ℝ) / 3) ^ k ≤ (1 / 3) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 9 := by norm_num
  have h4k : 4 * k * t ≤ 1 := by
    have h := four_mul_le_three_pow hk
    have h' : (4 * k : ℝ) ≤ 3 ^ k := by exact_mod_cast h
    rw [ht, div_pow, one_pow]
    rw [mul_one_div, div_le_one (by positivity)]
    exact h'
  set R : ℝ := 2 / 3 * t with hR
  have hR0 : 0 < R := by positivity
  set m : ℝ := 5 / 4 * t ^ 2 with hm
  have hthird : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
  have hc : ‖F.eval (1 / 3)‖ < m := by
    rw [hFe]
    have e : (1 / 3 : ℂ) ^ (2 * k) + (3 * (1 / 3) - 1) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
      rw [ht, ← pow_mul, mul_comm k 2]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hm]
    nlinarith [pow_pos ht0 2]
  have hcirc : ∀ z : ℂ, ‖z - 1 / 3‖ = R → m ≤ ‖F.eval z‖ := by
    intro z hz
    rw [hFe]
    have h3z : ‖(3 * z - 1) ^ 2‖ = 9 * R ^ 2 := by
      rw [norm_pow, show 3 * z - 1 = 3 * (z - 1 / 3) by ring, norm_mul, hz]
      norm_num
      ring
    have hz1 : ‖z‖ ≤ 1 / 3 * (1 + 2 * t) := by
      calc ‖z‖ = ‖(z - 1 / 3) + 1 / 3‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - 1 / 3‖ + ‖(1 / 3 : ℂ)‖ := norm_add_le _ _
        _ = 1 / 3 * (1 + 2 * t) := by rw [hz, hR]; norm_num; ring
    have hpow : ‖z ^ (2 * k)‖ ≤ 11 / 4 * t ^ 2 := by
      rw [norm_pow]
      calc ‖z‖ ^ (2 * k) ≤ (1 / 3 * (1 + 2 * t)) ^ (2 * k) :=
            pow_le_pow_left₀ (norm_nonneg _) hz1 _
        _ = t ^ 2 * (1 + 2 * t) ^ (2 * k) := by
            rw [mul_pow, ht, ← pow_mul, mul_comm k 2]
        _ ≤ t ^ 2 * Real.exp (2 * t) ^ (2 * k) := by
            gcongr
            linarith [Real.add_one_le_exp (2 * t)]
        _ = t ^ 2 * Real.exp (4 * k * t) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ t ^ 2 * Real.exp 1 := by gcongr
        _ ≤ 11 / 4 * t ^ 2 := by
            have := Real.exp_one_lt_d9
            nlinarith [pow_pos ht0 2]
    have h := norm_sub_norm_le ((3 * z - 1) ^ 2) (-(z ^ (2 * k)))
    rw [norm_neg, sub_neg_eq_add, add_comm] at h
    rw [hm]
    have hR2 : 9 * R ^ 2 = 4 * t ^ 2 := by rw [hR]; ring
    linarith
  obtain ⟨a, ha, had⟩ := exists_root_of_le_norm hR0 hc hcirc
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, roots_zero] at ha
    exact Multiset.notMem_zero _ ha
  have haroot : F.IsRoot a := (mem_roots hF0).mp ha
  -- the root is not real
  have him : a.im ≠ 0 := by
    intro h0
    have h := Charge.eval_of_isRoot_real haroot h0
    simp only [hP, eval_add, eval_pow, eval_X, eval_sub, eval_mul, eval_C, eval_one] at h
    have h1 : 0 ≤ a.re ^ (2 * k) := by rw [pow_mul]; positivity
    have h2 : (3 * a.re - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (3 * a.re - 1)]
    have h3 : a.re ^ (2 * k) = 0 := by nlinarith [sq_nonneg (3 * a.re - 1)]
    have h4 : a.re = 0 := pow_eq_zero_iff (by omega) |>.mp h3
    rw [h4] at h2
    norm_num at h2
  have hconj3 : conj (1 / 3 : ℂ) = 1 / 3 := by rw [hthird, Complex.conj_ofReal]
  -- pick the upper one of `a`, `conj a`
  obtain ⟨z, hzroot, hzim, hzd⟩ : ∃ z : ℂ, F.IsRoot z ∧ 0 < z.im ∧ ‖z - 1 / 3‖ < R := by
    rcases lt_or_gt_of_ne him with hneg | hpos
    · refine ⟨conj a, Charge.isRoot_conj haroot, by rw [Complex.conj_im]; linarith, ?_⟩
      rw [← hconj3, ← map_sub, Complex.norm_conj]
      exact had
    · exact ⟨a, haroot, hpos, had⟩
  have hT : ‖z - (1 / 2 : ℂ)‖ < 1 / 2 := by
    calc ‖z - (1 / 2 : ℂ)‖ = ‖(z - 1 / 3) + (-(1 / 6 : ℂ))‖ := by ring_nf
      _ ≤ ‖z - 1 / 3‖ + ‖(-(1 / 6 : ℂ))‖ := norm_add_le _ _
      _ < 1 / 2 := by
          rw [norm_neg]
          have : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
          rw [this]
          have : R ≤ 2 / 27 := by rw [hR]; linarith
          linarith
  have hmem : z ∈ Charge.roots P :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hF0).mpr hzroot), hzim, hT⟩
  refine ⟨z, hmem, hzd, ?_, ?_⟩
  · have h := Complex.abs_im_le_norm (z - 1 / 3)
    have e : (z - 1 / 3).im = z.im := by simp
    rw [e] at h
    have := abs_le.mp h
    linarith
  · have h := Complex.abs_re_le_norm (z - 1 / 3)
    have e : (z - 1 / 3).re = z.re - 1 / 3 := by simp
    rw [e] at h
    have := abs_le.mp h
    linarith

namespace RootCount

/-! J8 at height one: the well family of the report (section 4.4). -/

/-- `1 - X - X^2 + X^4 - X^5 + X^7 + X^8 + X^(2k) = (1 - X + X^2)(1 - X^2 - X^3)^2 + X^(2k)`. -/
abbrev well (k : ℕ) : ℤ[X] :=
  1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ (2 * k)

theorem well_coeff {k : ℕ} (hk : 5 ≤ k) (i : ℕ) : |(well k).coeff i| ≤ 1 := by
  simp only [well, coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
  by_cases hi : i ≤ 8
  · have hik : i ≠ 2 * k := by omega
    simp only [hik, if_false, add_zero]
    interval_cases i <;> simp
  · simp only [show i ≠ 0 by omega, show (1 : ℕ) ≠ i by omega, show i ≠ 2 by omega,
      show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 7 by omega, show i ≠ 8 by omega,
      if_false, sub_zero, zero_add, add_zero]
    split_ifs <;> simp

theorem well_eval (k : ℕ) (z : ℂ) :
    (((well k).map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).eval z =
      (1 - z + z ^ 2) * (1 - z ^ 2 - z ^ 3) ^ 2 + z ^ (2 * k) := by
  simp only [well, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one, eval_add, eval_sub, eval_pow, eval_X, eval_one]
  ring

theorem well_eval_real (k : ℕ) (x : ℝ) :
    ((well k).map (Int.castRingHom ℝ)).eval x =
      (1 - x + x ^ 2) * (1 - x ^ 2 - x ^ 3) ^ 2 + x ^ (2 * k) := by
  simp only [well, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_one, eval_add, eval_sub, eval_pow, eval_X, eval_one]
  ring

theorem well_pos (k : ℕ) (x : ℝ) : 0 < ((well k).map (Int.castRingHom ℝ)).eval x := by
  rw [well_eval_real]
  have hh : 0 < 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have h1 : 0 ≤ (1 - x + x ^ 2) * (1 - x ^ 2 - x ^ 3) ^ 2 := by positivity
  have h2 : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : (0 : ℝ) ≤ 0 ^ (2 * k) := pow_nonneg le_rfl _
    norm_num
    linarith
  · have h2' : 0 < x ^ (2 * k) := by rw [pow_mul]; positivity
    linarith

/-- `3k (4/5)^k ≤ 1` for `k ≥ 18`. -/
theorem three_mul_le_pow {k : ℕ} (hk : 18 ≤ k) : 3 * k * 4 ^ k ≤ 5 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    nlinarith [Nat.zero_le (4 ^ n)]

end RootCount

/-- J8 at height one. For `k ≥ 18` the height-one polynomial
`1 - X - X^2 + X^4 - X^5 + X^7 + X^8 + X^(2k)`, positive on `ℝ`, has a charged root with
`Im z < (4/5)^k`, exponentially small in the degree `2k`, and `1 - Re z > 1/10`: the root of
`1 - x^2 - x^3` in `[2/3, 4/5]` is a double zero of the degree-eight part. -/
theorem well_deep_root {k : ℕ} (hk : 18 ≤ k) :
    ∃ z ∈ Charge.roots ((1 - X - X ^ 2 + X ^ 4 - X ^ 5 + X ^ 7 + X ^ 8 + X ^ (2 * k) :
      ℤ[X]).map (Int.castRingHom ℝ)), z.im < (4 / 5) ^ k ∧
      1 / 10 < 1 - z.re := by
  -- the double zero `α`
  obtain ⟨α, ⟨hα1, hα2⟩, hqα⟩ : ∃ α ∈ Set.Icc (2 / 3 : ℝ) (4 / 5), 1 - α ^ 2 - α ^ 3 = 0 := by
    have hcont : ContinuousOn (fun x : ℝ => 1 - x ^ 2 - x ^ 3) (Set.Icc (2 / 3) (4 / 5)) := by
      fun_prop
    exact intermediate_value_Icc' (by norm_num) hcont (by norm_num)
  set P := ((well k).map (Int.castRingHom ℝ)) with hP
  set F := P.map (algebraMap ℝ ℂ) with hF
  set R : ℝ := α ^ k with hR
  have hα0 : 0 < α := by linarith
  have hR0 : 0 < R := by positivity
  have hRk : R ≤ (4 / 5) ^ k := pow_le_pow_left₀ hα0.le hα2 k
  have h3k : 3 * k * R ≤ 1 := by
    have h := three_mul_le_pow hk
    have h' : (3 * k : ℝ) * 4 ^ k ≤ 5 ^ k := by exact_mod_cast h
    have : (3 * k : ℝ) * (4 / 5) ^ k ≤ 1 := by
      rw [div_pow, mul_div_assoc', div_le_one (by positivity)]
      exact h'
    nlinarith [mul_le_mul_of_nonneg_left hRk (by positivity : (0 : ℝ) ≤ 3 * k)]
  have hR50 : R ≤ 1 / 50 := by
    have : ((4 : ℝ) / 5) ^ k ≤ (4 / 5) ^ 18 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h18 : ((4 : ℝ) / 5) ^ 18 ≤ 1 / 50 := by norm_num
    linarith
  set m : ℝ := 5 / 4 * R ^ 2 with hm
  have hαC : 1 - (α : ℂ) ^ 2 - (α : ℂ) ^ 3 = 0 := by exact_mod_cast hqα
  -- value at the center
  have hc : ‖F.eval (α : ℂ)‖ < m := by
    rw [hF, well_eval, hαC]
    have e : (1 - (α : ℂ) + (α : ℂ) ^ 2) * 0 ^ 2 + (α : ℂ) ^ (2 * k) = ((R ^ 2 : ℝ) : ℂ) := by
      rw [hR, ← pow_mul, mul_comm k 2]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hm]
    nlinarith [pow_pos hR0 2]
  -- the circle
  have hcirc : ∀ z : ℂ, ‖z - α‖ = R → m ≤ ‖F.eval z‖ := by
    intro z hz
    rw [hF, well_eval]
    set w := z - α with hw
    have hzw : z = α + w := by rw [hw]; ring
    have hq : 1 - z ^ 2 - z ^ 3 = w * (-(2 * α + 3 * α ^ 2) - (1 + 3 * α) * w - w ^ 2) := by
      rw [hzw]; linear_combination hαC
    have hh : 1 - z + z ^ 2 = (1 - α + α ^ 2) + ((2 * α - 1) * w + w ^ 2) := by
      rw [hzw]; ring
    have hq' : 5 / 2 * R ≤ ‖1 - z ^ 2 - z ^ 3‖ := by
      rw [hq, norm_mul, hz]
      have c1 : (2 * α + 3 * α ^ 2 : ℂ) = ((2 * α + 3 * α ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have c2 : (1 + 3 * α : ℂ) = ((1 + 3 * α : ℝ) : ℂ) := by push_cast; ring
      have h1 : ‖(-(2 * α + 3 * α ^ 2 : ℂ))‖ = 2 * α + 3 * α ^ 2 := by
        rw [norm_neg, c1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h2 : ‖(1 + 3 * α : ℂ) * w + w ^ 2‖ ≤ (1 + 3 * α) * R + R ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, hz, c2, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
      have h3 := norm_sub_norm_le (-(2 * α + 3 * α ^ 2 : ℂ)) ((1 + 3 * α : ℂ) * w + w ^ 2)
      have e : -(2 * α + 3 * α ^ 2 : ℂ) - (1 + 3 * α) * w - w ^ 2 =
          -(2 * α + 3 * α ^ 2 : ℂ) - ((1 + 3 * α : ℂ) * w + w ^ 2) := by ring
      rw [e]
      have : 5 / 2 ≤ (2 * α + 3 * α ^ 2) - ((1 + 3 * α) * R + R ^ 2) := by nlinarith
      nlinarith
    have hh' : 7 / 10 ≤ ‖1 - z + z ^ 2‖ := by
      rw [hh]
      have h1 : ‖((1 - α + α ^ 2 : ℝ) : ℂ)‖ = 1 - α + α ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
      have h2 : ‖(2 * α - 1 : ℂ) * w + w ^ 2‖ ≤ (3 / 5) * R + R ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        have c3 : (2 * α - 1 : ℂ) = ((2 * α - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, norm_pow, hz, c3, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        have : 2 * α - 1 ≤ 3 / 5 := by linarith
        nlinarith
      have h3 := norm_sub_norm_le ((1 - α + α ^ 2 : ℝ) : ℂ) (-((2 * α - 1 : ℂ) * w + w ^ 2))
      rw [norm_neg, sub_neg_eq_add, h1] at h3
      have e : ((1 - α + α ^ 2 : ℝ) : ℂ) + ((2 * α - 1 : ℂ) * w + w ^ 2) =
          (1 - α + α ^ 2) + ((2 * α - 1) * w + w ^ 2) := by push_cast; ring
      rw [e] at h3
      nlinarith
    have hG : 4 * R ^ 2 ≤ ‖(1 - z + z ^ 2) * (1 - z ^ 2 - z ^ 3) ^ 2‖ := by
      rw [norm_mul, norm_pow]
      have : (5 / 2 * R) ^ 2 ≤ ‖1 - z ^ 2 - z ^ 3‖ ^ 2 := pow_le_pow_left₀ (by positivity) hq' 2
      nlinarith [pow_pos hR0 2]
    have hz1 : ‖z‖ ≤ α * (1 + 3 / 2 * R) := by
      calc ‖z‖ = ‖(α : ℂ) + w‖ := by rw [hzw]
        _ ≤ ‖(α : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ = α + R := by rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα0]
        _ ≤ α * (1 + 3 / 2 * R) := by nlinarith
    have hpow : ‖z ^ (2 * k)‖ ≤ 11 / 4 * R ^ 2 := by
      rw [norm_pow]
      calc ‖z‖ ^ (2 * k) ≤ (α * (1 + 3 / 2 * R)) ^ (2 * k) :=
            pow_le_pow_left₀ (norm_nonneg _) hz1 _
        _ = R ^ 2 * (1 + 3 / 2 * R) ^ (2 * k) := by
            rw [mul_pow, hR, ← pow_mul, mul_comm k 2]
        _ ≤ R ^ 2 * Real.exp (3 / 2 * R) ^ (2 * k) := by
            gcongr
            linarith [Real.add_one_le_exp (3 / 2 * R)]
        _ = R ^ 2 * Real.exp (3 * k * R) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ R ^ 2 * Real.exp 1 := by gcongr
        _ ≤ 11 / 4 * R ^ 2 := by
            have := Real.exp_one_lt_d9
            nlinarith [pow_pos hR0 2]
    have h := norm_sub_norm_le ((1 - z + z ^ 2) * (1 - z ^ 2 - z ^ 3) ^ 2) (-(z ^ (2 * k)))
    rw [norm_neg, sub_neg_eq_add] at h
    rw [hm]
    linarith
  obtain ⟨a, ha, had⟩ := exists_root_of_le_norm hR0 hc hcirc
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, roots_zero] at ha
    exact Multiset.notMem_zero _ ha
  have haroot : F.IsRoot a := (mem_roots hF0).mp ha
  have him : a.im ≠ 0 := by
    intro h0
    have h := Charge.eval_of_isRoot_real haroot h0
    exact (well_pos k a.re).ne' h
  obtain ⟨z, hzroot, hzim, hzd⟩ : ∃ z : ℂ, F.IsRoot z ∧ 0 < z.im ∧ ‖z - α‖ < R := by
    rcases lt_or_gt_of_ne him with hneg | hpos
    · refine ⟨conj a, Charge.isRoot_conj haroot, by rw [Complex.conj_im]; linarith, ?_⟩
      rw [← Complex.conj_ofReal, ← map_sub, Complex.norm_conj]
      exact had
    · exact ⟨a, haroot, hpos, had⟩
  have hT : ‖z - (1 / 2 : ℂ)‖ < 1 / 2 := by
    calc ‖z - (1 / 2 : ℂ)‖ = ‖(z - α) + ((α - 1 / 2 : ℝ) : ℂ)‖ := by push_cast; ring_nf
      _ ≤ ‖z - α‖ + ‖((α - 1 / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < 1 / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          linarith
  have hmem : z ∈ Charge.roots P :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hF0).mpr hzroot), hzim, hT⟩
  refine ⟨z, hmem, ?_, ?_⟩
  · have h := Complex.abs_im_le_norm (z - α)
    have e : (z - α).im = z.im := by simp
    rw [e] at h
    have := abs_le.mp h
    linarith
  · have h := Complex.abs_re_le_norm (z - α)
    have e : (z - α).re = z.re - α := by simp
    rw [e] at h
    have := abs_le.mp h
    linarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.charge_card_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.charge_card_unbounded

/-- info: 'Navier.Semantics.UnitSign.charge_card_unbounded_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.charge_card_unbounded_sqrt

/-- info: 'Navier.Semantics.UnitSign.tangent_weighted_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tangent_weighted_sharp

/-- info: 'Navier.Semantics.UnitSign.dip_deep_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_deep_root

/-- info: 'Navier.Semantics.UnitSign.RootCount.well_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.well_coeff

/-- info: 'Navier.Semantics.UnitSign.RootCount.well_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.well_pos

/-- info: 'Navier.Semantics.UnitSign.well_deep_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.well_deep_root
