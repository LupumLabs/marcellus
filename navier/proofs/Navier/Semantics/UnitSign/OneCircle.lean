import Navier.Semantics.UnitSign.Coefficients
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.ComputeDegree

/-! One-circle criterion (Krandick and Mehlhorn 2006, Thm 22): on `[l, l + w]`, `w > 0`, a
real polynomial positive at both ends whose complex roots all avoid the open disc on the
diameter `[l, l + w]` passes the leaf test at every formal degree `N ≥ deg p`. Roots on the
circle are allowed; no separability is assumed.

Proof by the ray transform `F(T) = ∑ C(N, k) b_k T^k`, `b` the Bernstein coefficients. For
`T > 0`, `F(T) = (1 + T)^N p(l + w T / (1 + T))`, so `F` is multiplicative with degrees adding.
Splitting off one complex root at a time factors `p` into a constant, linear factors `X - x`
with `x ∉ (l, l + w)` and quadratics `X^2 - 2 Re z X + |z|^2` with `z` off the open disc;
each ray has coefficients of one sign, hence so has the product. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

namespace OneCircle

/-- Ray transform at formal degree `N` on `[l, l + w]`: `∑ C(N, k) b_k T^k`. -/
def ray (N : ℕ) (p : ℝ[X]) (l w : ℝ) : ℝ[X] :=
  ∑ k : Fin (N + 1), C ((N.choose k : ℝ) * restricted N p l w k) * X ^ (k : ℕ)

theorem ray_coeff (N : ℕ) (p : ℝ[X]) (l w : ℝ) (k : Fin (N + 1)) :
    (ray N p l w).coeff k = N.choose k * restricted N p l w k := by
  rw [ray, finsetSum_coeff, Finset.sum_eq_single k]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, if_neg fun h => hj (Fin.ext h.symm)]
  · intro h
    exact absurd (mem_univ k) h

/-- Off the pole `T = -1` the ray is `(1 + T)^N p` at local coordinate `T / (1 + T)`. -/
theorem ray_eval {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (l w : ℝ) {T : ℝ}
    (hT : 1 + T ≠ 0) :
    (ray N p l w).eval T = (1 + T) ^ N * p.eval (l + w * (T / (1 + T))) := by
  rw [restricted_value hN, mul_sum, ray, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  have hpow : (1 + T) ^ N = (1 + T) ^ (k : ℕ) * (1 + T) ^ (N - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have h1 : 1 - T / (1 + T) = 1 / (1 + T) := by
    field_simp
    ring
  rw [eval_mul, eval_C, eval_pow, eval_X, weight_formula, h1, hpow, div_pow, one_div_pow]
  field_simp

/-- The ray is fixed by its values on `T > 0`. -/
theorem ray_eq {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {l w : ℝ} {G : ℝ[X]}
    (h : ∀ T : ℝ, 0 < T → G.eval T = (1 + T) ^ N * p.eval (l + w * (T / (1 + T)))) :
    ray N p l w = G := by
  apply eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono fun T hT => ?_
  have hT : (0 : ℝ) < T := hT
  simp only [Set.mem_setOf_eq]
  rw [ray_eval hN l w (by linarith), h T hT]

/-- Multiplicativity, formal degrees adding. -/
theorem ray_mul {N M : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ M)
    (l w : ℝ) : ray (N + M) (p * q) l w = ray N p l w * ray M q l w := by
  refine ray_eq (natDegree_mul_le.trans (add_le_add hp hq)) fun T hT => ?_
  rw [eval_mul, ray_eval hp l w (by linarith), ray_eval hq l w (by linarith), eval_mul, pow_add]
  ring

theorem ray_C (N : ℕ) (a l w : ℝ) : ray N (C a) l w = C a * (1 + X) ^ N := by
  refine ray_eq (by simp) fun T _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
  ring

theorem ray_linear (x l w : ℝ) : ray 1 (X - C x) l w = C (l - x) + C (l + w - x) * X := by
  refine ray_eq (natDegree_X_sub_C_le x) fun T hT => ?_
  have hT' : 1 + T ≠ 0 := by linarith
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, pow_one]
  field_simp
  ring

theorem ray_quadratic (a s l w : ℝ) :
    ray 2 (X ^ 2 - C (2 * a) * X + C s) l w =
      C ((l - a) ^ 2 + (s - a ^ 2)) + C (2 * ((l - a) * (l + w - a) + (s - a ^ 2))) * X +
        C ((l + w - a) ^ 2 + (s - a ^ 2)) * X ^ 2 := by
  refine ray_eq (by compute_degree!) fun T hT => ?_
  have hT' : 1 + T ≠ 0 := by linarith
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  field_simp
  ring

/-- Coefficients of one sign: all `≥ 0` after scaling by some `c ≠ 0`. -/
def Signed (F : ℝ[X]) : Prop := ∃ c : ℝ, c ≠ 0 ∧ ∀ n, 0 ≤ c * F.coeff n

theorem Signed.mul {F G : ℝ[X]} (hF : Signed F) (hG : Signed G) : Signed (F * G) := by
  obtain ⟨c, hc, hF⟩ := hF
  obtain ⟨d, hd, hG⟩ := hG
  refine ⟨c * d, mul_ne_zero hc hd, fun n => ?_⟩
  rw [coeff_mul, mul_sum]
  refine sum_nonneg fun i _ => ?_
  calc (0 : ℝ) ≤ (c * F.coeff i.1) * (d * G.coeff i.2) := mul_nonneg (hF i.1) (hG i.2)
    _ = _ := by ring

theorem signed_C {a : ℝ} (ha : a ≠ 0) (N : ℕ) (l w : ℝ) : Signed (ray N (C a) l w) := by
  refine ⟨a, ha, fun n => ?_⟩
  rw [ray_C, coeff_C_mul, coeff_one_add_X_pow, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg a) (Nat.cast_nonneg _)

theorem signed_of_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Signed (C α + C β * X + C γ * X ^ 2) := by
  refine ⟨1, one_ne_zero, fun n => ?_⟩
  rw [one_mul, coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  split_ifs <;> linarith

/-- A linear factor whose root `x` is outside the open interval: `(l - x) (l + w - x) ≥ 0`. -/
theorem signed_linear {x l w : ℝ} (h : 0 ≤ (x - l) * (x - (l + w))) :
    Signed (ray 1 (X - C x) l w) := by
  rw [ray_linear]
  have h' : 0 ≤ (l - x) * (l + w - x) := by linarith [h]
  rcases mul_nonneg_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [one_mul, coeff_add, coeff_C, coeff_C_mul_X]
    split_ifs <;> linarith
  · refine ⟨-1, by norm_num, fun n => ?_⟩
    rw [coeff_add, coeff_C, coeff_C_mul_X]
    split_ifs <;> linarith

/-- `z = x + iy` is off the open disc on the diameter `[l, l + w]`: `y^2 ≥ (x - l)(l + w - x)`.
For `w ≥ 0` this is `w / 2 ≤ ‖z - (l + w / 2)‖` (`outside_iff`). -/
def Outside (l w : ℝ) (z : ℂ) : Prop := 0 ≤ (z.re - l) * (z.re - (l + w)) + z.im ^ 2

theorem outside_iff {l w : ℝ} (hw : 0 ≤ w) (z : ℂ) :
    w / 2 ≤ ‖z - ((l + w / 2 : ℝ) : ℂ)‖ ↔ Outside l w z := by
  have hsq : ‖z - ((l + w / 2 : ℝ) : ℂ)‖ ^ 2 = (z.re - (l + w / 2)) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  rw [← pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero, hsq, Outside]
  constructor <;> intro h <;> nlinarith

theorem isRoot_map_iff {p : ℝ[X]} {z : ℂ} : (p.map (algebraMap ℝ ℂ)).IsRoot z ↔ aeval z p = 0 := by
  rw [IsRoot.def, eval_map_algebraMap]

theorem eval_eq_zero_of_aeval {p : ℝ[X]} {z : ℂ} (hz : aeval z p = 0) (him : z.im = 0) :
    p.eval z.re = 0 := by
  have hzx : z = algebraMap ℝ ℂ z.re := Complex.ext (by simp) (by simp [him])
  rw [hzx, aeval_algebraMap_apply_eq_algebraMap_eval] at hz
  exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).mp hz

/-- Induction on the degree: split off a real root or a conjugate pair. -/
theorem signed_of_outside {l w : ℝ} (n : ℕ) :
    ∀ p : ℝ[X], p.natDegree = n → p ≠ 0 → (∀ z : ℂ, aeval z p = 0 → Outside l w z) →
      ∀ N, p.natDegree ≤ N → Signed (ray N p l w) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hp hfree N hN
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [eq_C_of_natDegree_eq_zero hn] at hp ⊢
    exact signed_C (fun h => hp (by rw [h, C_0])) N l w
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (by rw [degree_eq_natDegree hp, hn]; exact_mod_cast h0.ne')
  have hsub (q r : ℝ[X]) (hpq : p = r * q) : ∀ z : ℂ, aeval z q = 0 → Outside l w z := by
    intro z' hz'
    apply hfree z'
    rw [hpq, map_mul, hz', mul_zero]
  by_cases him : z.im = 0
  · set x := z.re
    obtain ⟨q, hpq⟩ := dvd_iff_isRoot.mpr (eval_eq_zero_of_aeval hz him)
    have hq : q ≠ 0 := by
      rintro rfl
      exact hp (by rw [hpq, mul_zero])
    have hdeg : p.natDegree = 1 + q.natDegree := by
      rw [hpq, natDegree_mul (X_sub_C_ne_zero x) hq, natDegree_X_sub_C]
    obtain ⟨M, rfl⟩ : ∃ M, N = 1 + M := ⟨N - 1, by omega⟩
    rw [hpq, ray_mul (natDegree_X_sub_C_le x) (by omega : q.natDegree ≤ M)]
    refine Signed.mul (signed_linear ?_) (ih q.natDegree (by omega) q rfl hq (hsub q _ hpq) M
      (by omega))
    have ho := hfree z hz
    rw [Outside, him] at ho
    linarith [ho]
  · obtain ⟨q, hpq⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
    have hQ : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)).natDegree = 2 := by compute_degree!
    have hQ0 : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hQ
      exact absurd hQ (by norm_num)
    have hq : q ≠ 0 := by
      rintro rfl
      exact hp (by rw [hpq, mul_zero])
    have hdeg : p.natDegree = 2 + q.natDegree := by
      rw [hpq, natDegree_mul hQ0 hq, hQ]
    obtain ⟨M, rfl⟩ : ∃ M, N = 2 + M := ⟨N - 2, by omega⟩
    rw [hpq, ray_mul hQ.le (by omega : q.natDegree ≤ M)]
    refine Signed.mul ?_ (ih q.natDegree (by omega) q rfl hq (hsub q _ hpq) M (by omega))
    have hs : ‖z‖ ^ 2 - z.re ^ 2 = z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have ho := hfree z hz
    rw [Outside] at ho
    rw [ray_quadratic, hs]
    exact signed_of_nonneg (by positivity) (by nlinarith) (by positivity)

end OneCircle

open OneCircle

/-- Sign-uniform form: if no complex root of `p ≠ 0` lies in the open disc on the diameter
`[l, l + w]`, the Bernstein coefficients at every formal degree `N ≥ deg p` share one sign. -/
theorem signs_of_disc_free {N : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hN : p.natDegree ≤ N) {l w : ℝ}
    (hw : 0 ≤ w)
    (hfree : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → w / 2 ≤ ‖z - ((l + w / 2 : ℝ) : ℂ)‖) :
    (∀ k, 0 ≤ restricted N p l w k) ∨ (∀ k, restricted N p l w k ≤ 0) := by
  obtain ⟨c, hc, hsign⟩ := signed_of_outside p.natDegree p rfl hp
    (fun z hz => (outside_iff hw z).mp (hfree z (isRoot_map_iff.mpr hz))) N hN
  have hb (k : Fin (N + 1)) : 0 ≤ (c * N.choose k) * restricted N p l w k := by
    rw [mul_assoc, ← ray_coeff]
    exact hsign k
  have hpos (k : Fin (N + 1)) : (0 : ℝ) < N.choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  rcases lt_or_gt_of_ne hc with h | h
  · right
    intro k
    have := hb k
    have hck : c * N.choose k < 0 := mul_neg_of_neg_of_pos h (hpos k)
    nlinarith
  · left
    intro k
    exact (mul_nonneg_iff_of_pos_left (mul_pos h (hpos k))).mp (hb k)

/-- One-circle criterion: positive ends and no complex root in the open disc on the diameter
`[l, l + w]` give the leaf test at every formal degree `N ≥ deg p`. -/
theorem passes_of_disc_free {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {l w : ℝ} (hw : 0 < w)
    (hl : 0 < p.eval l) (hr : 0 < p.eval (l + w))
    (hfree : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → w / 2 ≤ ‖z - ((l + w / 2 : ℝ) : ℂ)‖) :
    Passes N p l w := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hl
  refine ⟨?_, by rwa [restricted_first hN], by rwa [restricted_last hN]⟩
  rcases signs_of_disc_free hp hN hw.le hfree with h | h
  · exact h
  · have := h 0
    rw [restricted_first hN] at this
    linarith

/-- The criterion on a dyadic leaf. -/
theorem leafPositive_of_disc_free {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (l : Leaf)
    (hl : 0 < p.eval l.low) (hr : 0 < p.eval l.high)
    (hfree : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z →
      l.width / 2 ≤ ‖z - ((l.low + l.width / 2 : ℝ) : ℂ)‖) :
    LeafPositive N p l :=
  passes_of_disc_free hN l.width_pos hl hr hfree

namespace OneCircle

theorem coeff_one_quadratic (α β γ : ℝ) : (C α + C β * X + C γ * X ^ 2).coeff 1 = β := by
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num

/-- `1 - 3X + 3X^2 = (1 - X)^3 + X^3`, read at formal degree `3`. -/
theorem cubic_degree : (1 - 3 * X + 3 * X ^ 2 : ℝ[X]).natDegree ≤ 3 := by
  compute_degree!

theorem cubic_ray : ray 3 (1 - 3 * X + 3 * X ^ 2) 0 1 = 1 + X ^ 3 := by
  refine ray_eq cubic_degree fun T hT => ?_
  have hT' : 1 + T ≠ 0 := by linarith
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_pow, eval_ofNat]
  field_simp
  ring

theorem cubic_restricted : restricted 3 (1 - 3 * X + 3 * X ^ 2) 0 1 = ![1, 0, 0, 1] := by
  funext k
  have h := ray_coeff 3 (1 - 3 * X + 3 * X ^ 2) 0 1 k
  rw [cubic_ray] at h
  fin_cases k <;> simp [coeff_one, coeff_X_pow] at h ⊢ <;> linarith

theorem cubic_root :
    ((1 - 3 * X + 3 * X ^ 2 : ℝ[X]).map (algebraMap ℝ ℂ)).IsRoot
      (1 / 2 + (Real.sqrt 3 / 6 : ℝ) * Complex.I) := by
  rw [isRoot_map_iff]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [map_add, map_sub, map_one, map_mul, map_pow, aeval_X, map_ofNat]
  apply Complex.ext <;> simp [pow_two] <;> nlinarith [h3]

theorem cubic_inside :
    ‖(1 / 2 + (Real.sqrt 3 / 6 : ℝ) * Complex.I) - ((0 + 1 / 2 : ℝ) : ℂ)‖ < 1 / 2 := by
  have h : (1 / 2 + (Real.sqrt 3 / 6 : ℝ) * Complex.I) - ((0 + 1 / 2 : ℝ) : ℂ) =
      (Real.sqrt 3 / 6 : ℝ) * Complex.I := by
    push_cast
    ring
  have h3 : Real.sqrt 3 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [h, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith

end OneCircle

/-- Control, sufficiency is not necessity: `1 - 3X + 3X^2 = (1 - X)^3 + X^3` has coefficients
`1, 0, 0, 1` on `[0, 1]` at formal degree `3` and passes, yet its root
`1/2 + i √3/6 = 1/2 + i/(2√3)` lies in the open disc, so the disc hypothesis fails. -/
theorem disc_free_not_necessary :
    restricted 3 (1 - 3 * X + 3 * X ^ 2) 0 1 = ![1, 0, 0, 1] ∧
      Passes 3 (1 - 3 * X + 3 * X ^ 2) 0 1 ∧
      ((1 - 3 * X + 3 * X ^ 2 : ℝ[X]).map (algebraMap ℝ ℂ)).IsRoot
        (1 / 2 + (Real.sqrt 3 / 6 : ℝ) * Complex.I) ∧
      ‖(1 / 2 + (Real.sqrt 3 / 6 : ℝ) * Complex.I) - ((0 + 1 / 2 : ℝ) : ℂ)‖ < 1 / 2 ∧
      ¬ ∀ z : ℂ, ((1 - 3 * X + 3 * X ^ 2 : ℝ[X]).map (algebraMap ℝ ℂ)).IsRoot z →
        (1 : ℝ) / 2 ≤ ‖z - ((0 + 1 / 2 : ℝ) : ℂ)‖ := by
  refine ⟨cubic_restricted, ?_, cubic_root, cubic_inside, fun h => ?_⟩
  · rw [Passes, cubic_restricted]
    refine ⟨fun k => ?_, by simp, by simp⟩
    fin_cases k <;> simp
  · exact absurd (h _ cubic_root) (not_le.mpr cubic_inside)

/-- Control, degree-two sharpness: at formal degree `2` with positive ends the leaf test is
equivalent to the disc condition, for every `p` of degree at most `2` (real roots, a conjugate
pair, or degree below `2`). -/
theorem passes_two_iff_disc_free {p : ℝ[X]} (hp : p.natDegree ≤ 2) {l w : ℝ} (hw : 0 < w)
    (hl : 0 < p.eval l) (hr : 0 < p.eval (l + w)) :
    Passes 2 p l w ↔
      ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → w / 2 ≤ ‖z - ((l + w / 2 : ℝ) : ℂ)‖ := by
  refine ⟨fun hpass z hz => ?_, passes_of_disc_free hp hw hl hr⟩
  rw [outside_iff hw.le, Outside]
  rw [isRoot_map_iff] at hz
  by_cases him : z.im = 0
  · have hroot := eval_eq_zero_of_aeval hz him
    have hout : z.re ∉ Set.Icc l (l + w) := fun hx => (passes_pos hp hpass z.re hx).ne' hroot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hout
    rw [him]
    rcases hout with h | h <;> nlinarith
  · obtain ⟨q, hpq⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
    set Q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) with hQdef
    have hQ : Q.natDegree = 2 := by
      rw [hQdef]
      compute_degree!
    have hQ0 : Q ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hQ
      exact absurd hQ (by norm_num)
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hl
    have hq : q ≠ 0 := by
      rintro rfl
      exact hp0 (by rw [hpq, mul_zero])
    have hq0 : q.natDegree = 0 := by
      have := natDegree_mul hQ0 hq
      rw [← hpq, hQ] at this
      omega
    set c := q.coeff 0
    have hqc : q = C c := eq_C_of_natDegree_eq_zero hq0
    have hs : ‖z‖ ^ 2 - z.re ^ 2 = z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hray : ray 2 p l w = ray 2 Q l w * C c := by
      have h := ray_mul (N := 2) (M := 0) hQ.le (natDegree_C c).le l w
      rw [add_zero, ray_C, pow_zero, mul_one] at h
      rw [hpq, hqc, h]
    have hmid : (ray 2 p l w).coeff 1 = (Nat.choose 2 1 : ℝ) * restricted 2 p l w 1 :=
      ray_coeff 2 p l w 1
    rw [hray, coeff_mul_C, hQdef, ray_quadratic, hs, coeff_one_quadratic] at hmid
    norm_num at hmid
    have hc : 0 < c := by
      have h := hl
      rw [hpq, hqc, eval_mul, eval_C, hQdef] at h
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow] at h
      have hQl : 0 < l ^ 2 - 2 * z.re * l + ‖z‖ ^ 2 := by
        have him2 : 0 < z.im ^ 2 := by positivity
        nlinarith [sq_nonneg (l - z.re)]
      exact pos_of_mul_pos_right h hQl.le
    have hb := hpass.1 1
    nlinarith

/-- Control, exterior real roots are free: `2^m X + 1`, root `-2^(-m)`, passes on `[0, 1]` at
every formal degree `N ≥ 1`, however close the root is to `0`. -/
theorem exterior_root_passes (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    Passes N (C ((2 : ℝ) ^ m) * X + 1) 0 1 := by
  have hdeg : (C ((2 : ℝ) ^ m) * X + 1).natDegree ≤ 1 := by compute_degree!
  refine passes_of_disc_free (hdeg.trans hN) one_pos (by simp) (by simp; positivity)
    fun z hz => ?_
  rw [outside_iff zero_le_one, Outside]
  rw [isRoot_map_iff, map_add, map_mul, aeval_C, aeval_X, map_one] at hz
  have hz' : ((2 ^ m : ℝ) : ℂ) * z + 1 = 0 := hz
  have hre := congrArg Complex.re hz'
  have him := congrArg Complex.im hz'
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.one_re, Complex.zero_re,
    Complex.add_im, Complex.im_ofReal_mul, Complex.one_im, Complex.zero_im] at hre him
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have : z.re < 0 := by nlinarith
  nlinarith [sq_nonneg z.im]

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.signs_of_disc_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.signs_of_disc_free

/-- info: 'Navier.Semantics.UnitSign.passes_of_disc_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_of_disc_free

/-- info: 'Navier.Semantics.UnitSign.leafPositive_of_disc_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leafPositive_of_disc_free

/-- info: 'Navier.Semantics.UnitSign.disc_free_not_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.disc_free_not_necessary

/-- info: 'Navier.Semantics.UnitSign.passes_two_iff_disc_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_two_iff_disc_free

/-- info: 'Navier.Semantics.UnitSign.exterior_root_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.exterior_root_passes
