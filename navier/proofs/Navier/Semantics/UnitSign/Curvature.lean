import Navier.Semantics.UnitSign.Heredity
import Navier.Semantics.UnitSign.DepthLower.Tiling

/-! Curvature by value and the depth it forces at a non-dyadic point.

On a cell `[l, l + w]` whose degree-`R` Bernstein coefficients are all `≥ 0`, every interior
point `a` with `η = min (a - l) (l + w - a)` has `|p''(a)| η^2 ≤ R (R - 1) p(a)`
(`curvature_le`). For the basis function `B = (x - l)^j (l + w - x)^(R - j)`, `B'' / B` is
`j (j - 1) / (a - l)^2 - 2 j (R - j) / ((a - l)(l + w - a)) + (R - j)(R - j - 1) / (l + w - a)^2`,
whose unsigned numerators sum to `R (R - 1)`; nonnegative weights carry the bound to `p`. No
root is located. The constant is attained at the midpoint of every cell by
`(l + w - X)^R + (X - l)^R` (`curvature_sharp`), of natural degree `R` for even `R` and `R - 1`
for odd `R`, where the leading terms cancel.

W2. A point at distance `g > 0` from `2^(-D) ℤ` lies inside its depth-`D` leaf with `η ≥ g`
(`curvature_grid`). For `c / v`, `v` odd, `v ∤ c`, the gap is at least `1 / (v 2^D)`
(`odd_grid_gap`), so
every leaf holding it has `|p''| ≤ R (R - 1) p v^2 4^D` (`curvature_odd`); on a tiling with formal
degrees chosen per leaf up to `R` (`tiling_curvature_odd`).

H1, refuted: the native constant `d (d - 1)` fails at higher formal degree. For `d = 2` the ratio
reaches `2 (R - 1)` on `4^k (2X - 1)^2 + 1` at `R = 4^k + 1` (`curvature_elevated`,
`curvature_native_refuted`), and the witness of `curvature_sharp` at odd `R` has degree
`d = R - 1` and ratio `(d + 1) d`. At fixed `d` the sharp constant lies between `2 (R - 1)`
(for `d = 2`) and `R (R - 1)`; its order in `R` is not decided.

Tools: `passes_mono` (degree elevation keeps the leaf test), `restricted_eq_of_expansion`,
`Curvature.restricted_nonneg_of_cone`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

namespace Curvature

/-- `X (1 - X) g' = g (k (1 - X) - m X)` for `g = X^k (1 - X)^m`. -/
theorem first_identity (k m : ℕ) :
    X * (1 - X) * derivative (X ^ k * (1 - X) ^ m : ℝ[X]) =
      X ^ k * (1 - X) ^ m * (C (k : ℝ) * (1 - X) - C (m : ℝ) * X) := by
  rw [derivative_mul, derivative_X_pow, derivative_pow]
  simp only [derivative_sub, derivative_one, derivative_X, zero_sub]
  rcases k with _ | k <;> rcases m with _ | m
  · simp
  · simp only [Nat.cast_zero, map_zero, zero_mul, zero_add, pow_zero, one_mul,
      Nat.add_sub_cancel]
    ring
  · simp only [Nat.cast_zero, map_zero, zero_mul, pow_zero, mul_one, Nat.add_sub_cancel]
    ring
  · simp only [Nat.add_sub_cancel]
    ring

theorem second_identity (k m : ℕ) :
    X ^ 2 * (1 - X) ^ 2 * derivative (derivative (X ^ k * (1 - X) ^ m : ℝ[X])) =
      X ^ k * (1 - X) ^ m * (C (k : ℝ) * (C (k : ℝ) - 1) * (1 - X) ^ 2 -
        2 * C (k : ℝ) * C (m : ℝ) * X * (1 - X) + C (m : ℝ) * (C (m : ℝ) - 1) * X ^ 2) := by
  have E := first_identity k m
  generalize (X ^ k * (1 - X) ^ m : ℝ[X]) = g at E ⊢
  have E' := congrArg derivative E
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_C,
    zero_mul, zero_sub, mul_one, one_mul, zero_add] at E'
  linear_combination (X * (1 - X)) * E' +
    (C (k : ℝ) * (1 - X) - C (m : ℝ) * X - (1 - 2 * X)) * E

/-- The curvature factor of the Bernstein basis function `k` of degree `R`. -/
def factor (R : ℕ) (k : ℕ) : ℝ[X] :=
  C (k : ℝ) * (C (k : ℝ) - 1) * (1 - X) ^ 2 -
    2 * C (k : ℝ) * C ((R - k : ℕ) : ℝ) * X * (1 - X) +
      C ((R - k : ℕ) : ℝ) * (C ((R - k : ℕ) : ℝ) - 1) * X ^ 2

theorem bernstein_second (R k : ℕ) :
    X ^ 2 * (1 - X) ^ 2 * derivative (derivative (bernsteinPolynomial ℝ R k)) =
      bernsteinPolynomial ℝ R k * factor R k := by
  unfold factor
  rw [bernsteinPolynomial, ← map_natCast C, mul_assoc (C _), derivative_C_mul,
    derivative_C_mul]
  linear_combination C ((R.choose k : ℕ) : ℝ) * second_identity k (R - k)

theorem factor_eval (R k : ℕ) (x : ℝ) :
    (factor R k).eval x = k * (k - 1) * (1 - x) ^ 2 - 2 * k * (R - k : ℕ) * x * (1 - x) +
      (R - k : ℕ) * ((R - k : ℕ) - 1) * x ^ 2 := by
  simp [factor]

/-- `|factor| ≤ R (R - 1) max(x, 1 - x)^2` on `[0, 1]`: the three unsigned numerators sum to
`R (R - 1)`. -/
theorem factor_abs_le {R k : ℕ} (hk : k ≤ R) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(factor R k).eval x| ≤ R * (R - 1) * max x (1 - x) ^ 2 := by
  rw [factor_eval]
  set M := max x (1 - x)
  have hm : ((R - k : ℕ) : ℝ) = R - k := by rw [Nat.cast_sub hk]
  rw [hm]
  have h0 : 0 ≤ x := hx.1
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hxM : x ≤ M := le_max_left _ _
  have hyM : 1 - x ≤ M := le_max_right _ _
  have u1 : (1 - x) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h1 hyM 2
  have u2 : x * (1 - x) ≤ M ^ 2 := by nlinarith
  have u3 : x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 hxM 2
  have hkR : (k : ℝ) ≤ R := by exact_mod_cast hk
  have a1 : 0 ≤ (k : ℝ) * (k - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith
  have a3 : 0 ≤ ((R : ℝ) - k) * ((R - k) - 1) := by
    rcases Nat.eq_zero_or_pos (R - k) with h | hpos
    · have : (R : ℝ) = k := by exact_mod_cast (by omega : R = k)
      rw [this]; simp
    · have : (1 : ℝ) ≤ R - k := by
        have := (Nat.cast_le (α := ℝ)).mpr hpos
        rw [Nat.cast_sub hk] at this
        simpa using this
      nlinarith
  have a2 : 0 ≤ 2 * (k : ℝ) * (R - k) := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have v2 : 0 ≤ x * (1 - x) := mul_nonneg h0 h1
  have e : (R : ℝ) * (R - 1) = k * (k - 1) + 2 * k * (R - k) + (R - k) * ((R - k) - 1) := by
    ring
  rw [abs_le]
  constructor
  · rw [e]
    nlinarith [mul_le_mul_of_nonneg_left u1 a1, mul_le_mul_of_nonneg_left u2 a2,
      mul_le_mul_of_nonneg_left u3 a3, mul_nonneg a1 (sq_nonneg (1 - x)),
      mul_nonneg a3 (sq_nonneg x), mul_nonneg a2 v2]
  · rw [e]
    nlinarith [mul_le_mul_of_nonneg_left u1 a1, mul_le_mul_of_nonneg_left u2 a2,
      mul_le_mul_of_nonneg_left u3 a3, mul_nonneg a1 (sq_nonneg (1 - x)),
      mul_nonneg a3 (sq_nonneg x), mul_nonneg a2 v2]

/-- The second derivative of the affinely substituted polynomial. -/
theorem second_comp (p : ℝ[X]) (l w : ℝ) :
    derivative (derivative (p.comp (C l + C w * X))) =
      C (w ^ 2) * (derivative (derivative p)).comp (C l + C w * X) := by
  have hq : derivative (C l + C w * X) = C w := by simp
  rw [derivative_comp, hq, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, hq,
    ← mul_assoc, ← C_mul, sq]

/-- The identity behind W1: `w^2 x^2 (1 - x)^2 p''(l + w x)` is the Bernstein sum with each
basis value multiplied by its curvature factor. -/
theorem weighted_second {R : ℕ} {p : ℝ[X]} (hR : p.natDegree ≤ R) (l w x : ℝ) :
    w ^ 2 * (x ^ 2 * (1 - x) ^ 2) * (derivative (derivative p)).eval (l + w * x) =
      ∑ k : Fin (R + 1), restricted R p l w k * (weight R k x * (factor R k).eval x) := by
  have h := congrArg (fun f => (X ^ 2 * (1 - X) ^ 2 * derivative (derivative f)).eval x)
    (Heredity.comp_eq_restricted hR l w)
  simp only [second_comp, map_sum, map_smul, Finset.mul_sum, mul_smul_comm,
    bernstein_second] at h
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C, eval_comp, eval_add,
    eval_finsetSum, eval_smul, smul_eq_mul] at h
  simp only [weight]
  rw [← h]
  ring

end Curvature

open Curvature in
/-- W1, curvature by value: on a cell `[l, l + w]` whose degree-`R` Bernstein coefficients are
all `≥ 0`, every interior point `a` with `η = min (a - l) (l + w - a)` has
`|p''(a)| η^2 ≤ R (R - 1) p(a)`. Only nonnegativity is used, not positive ends. -/
theorem curvature_le {R : ℕ} {p : ℝ[X]} (hR : p.natDegree ≤ R) {l w a : ℝ}
    (h : ∀ k, 0 ≤ restricted R p l w k) (ha : a ∈ Set.Ioo l (l + w)) :
    |(derivative (derivative p)).eval a| * min (a - l) (l + w - a) ^ 2 ≤
      R * (R - 1) * p.eval a := by
  have hw : 0 < w := by linarith [ha.1, ha.2]
  set x := (a - l) / w with hx_def
  have hax : a = l + w * x := by rw [hx_def]; field_simp; ring
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [ha.1]) hw.le
    · rw [div_le_one hw]; linarith [ha.2]
  set M := max x (1 - x)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (by rcases le_total x (1 / 2) with h' | h'
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_trans h' (le_max_left _ _))
  have hmin : min (a - l) (l + w - a) = w * min x (1 - x) := by
    rw [mul_min_of_nonneg _ _ hw.le]
    congr 1 <;> rw [hax] <;> ring
  have hprod : x * (1 - x) = min x (1 - x) * M := (min_mul_max x (1 - x)).symm
  have key := weighted_second hR l w x
  rw [← hax] at key
  have hbound : |w ^ 2 * (x ^ 2 * (1 - x) ^ 2) * (derivative (derivative p)).eval a| ≤
      R * (R - 1) * M ^ 2 * p.eval a := by
    rw [key, hax, restricted_value hR, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hb := h k
    have hwt : 0 ≤ weight R k x := weight_nonneg R k hx
    have hf := factor_abs_le (R := R) (k := k) (Nat.le_of_lt_succ k.isLt) hx
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hwt]
    calc
      restricted R p l w k * (weight R k x * |(factor R k).eval x|) ≤
          restricted R p l w k * (weight R k x * (R * (R - 1) * M ^ 2)) := by gcongr
      _ = R * (R - 1) * M ^ 2 * (restricted R p l w k * weight R k x) := by ring
  rw [hmin]
  have e : w ^ 2 * (x ^ 2 * (1 - x) ^ 2) = (w * min x (1 - x)) ^ 2 * M ^ 2 := by
    rw [show x ^ 2 * (1 - x) ^ 2 = (x * (1 - x)) ^ 2 by ring, hprod]
    ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (w * min x (1 - x)) ^ 2 * M ^ 2)]
    at hbound
  have hM2 : 0 < M ^ 2 := by positivity
  nlinarith [hbound]

/-- W1 on a passing interval. -/
theorem curvature_le_of_passes {R : ℕ} {p : ℝ[X]} (hR : p.natDegree ≤ R) {l w a : ℝ}
    (h : Passes R p l w) (ha : a ∈ Set.Ioo l (l + w)) :
    |(derivative (derivative p)).eval a| * min (a - l) (l + w - a) ^ 2 ≤
      R * (R - 1) * p.eval a :=
  curvature_le hR h.1 ha

namespace Curvature

/-- Nonnegative coefficients from a nonnegative Bernstein expansion of the substituted
polynomial. -/
theorem restricted_nonneg_of_cone {R : ℕ} {p : ℝ[X]} (hR : p.natDegree ≤ R) {l w : ℝ}
    (h : Heredity.Cone R (p.comp (C l + C w * X))) : ∀ k, 0 ≤ restricted R p l w k := by
  obtain ⟨c, hc, he⟩ := h
  have hu := Heredity.coefficients_unique ((Heredity.comp_eq_restricted hR l w).symm.trans he)
  intro k
  rw [hu]
  exact hc k

/-- Bernstein coefficients read off an explicit expansion of the substituted polynomial. -/
theorem restricted_eq_of_expansion {R : ℕ} {p : ℝ[X]} (hR : p.natDegree ≤ R) {l w : ℝ}
    {b : Fin (R + 1) → ℝ}
    (h : p.comp (C l + C w * X) = ∑ k, b k • bernsteinPolynomial ℝ R k) :
    restricted R p l w = b :=
  Heredity.coefficients_unique ((Heredity.comp_eq_restricted hR l w).symm.trans h)

/-- Degree elevation keeps the leaf test: `Passes N` gives `Passes M` for `M ≥ N`. So a tiling
whose leaves pass at degrees chosen per leaf in `[natDegree p, R]` passes at `R` throughout. -/
theorem passes_mono {N M : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (hNM : N ≤ M) {l w : ℝ}
    (h : Passes N p l w) : Passes M p l w := by
  have hM := hN.trans hNM
  have hone : Heredity.Cone (M - N) (1 : ℝ[X]) := by
    have := Heredity.cone_pow (Heredity.cone_affine (zero_le_one' ℝ) (zero_le_one' ℝ)) (M - N)
    rwa [show (C (1 : ℝ) * (1 - X) + C 1 * X : ℝ[X]) = 1 by simp, one_pow] at this
  have hcone : Heredity.Cone M (p.comp (C l + C w * X)) := by
    have := Heredity.cone_mul ⟨restricted N p l w, h.1, Heredity.comp_eq_restricted hN l w⟩ hone
    rwa [mul_one, Nat.add_sub_cancel' hNM] at this
  refine ⟨restricted_nonneg_of_cone hM hcone, ?_, ?_⟩
  · rw [restricted_first hM, ← restricted_first hN]
    exact h.2.1
  · rw [restricted_last hM, ← restricted_last hN]
    exact h.2.2

/-- The two-peak polynomial `(l + w - X)^R + (X - l)^R`: its substitution onto `[l, l + w]` is
`w^R ((1 - X)^R + X^R)`, the two end basis functions. -/
theorem peak_comp (R : ℕ) (l w : ℝ) :
    ((C (l + w) - X) ^ R + (X - C l) ^ R).comp (C l + C w * X) =
      w ^ R • (bernsteinPolynomial ℝ R 0 + bernsteinPolynomial ℝ R R) := by
  have h1 : C (l + w) - (C l + C w * X) = C w * (1 - X) := by rw [C_add]; ring
  have h2 : C l + C w * X - C l = C w * X := by ring
  simp only [add_comp, pow_comp, sub_comp, C_comp, X_comp]
  rw [h1, h2, mul_pow, mul_pow]
  simp only [bernsteinPolynomial, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
    pow_zero, Nat.sub_zero, Nat.sub_self, mul_one, smul_eq_C_mul, C_pow]
  ring

theorem peak_natDegree (R : ℕ) (l w : ℝ) :
    ((C (l + w) - X) ^ R + (X - C l) ^ R : ℝ[X]).natDegree ≤ R := by
  have h1 : (C (l + w) - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
  have h2 : (X - C l : ℝ[X]).natDegree ≤ 1 := by compute_degree
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left R h1).trans (Nat.mul_one R).le)
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left R h2).trans (Nat.mul_one R).le)

theorem second_pow_sub (c : ℝ) (n : ℕ) :
    derivative (derivative ((C c - X) ^ (n + 2))) =
      C (((n : ℝ) + 2) * (n + 1)) * (C c - X) ^ n := by
  rw [derivative_pow_succ, derivative_mul, derivative_mul, derivative_pow_succ]
  simp only [derivative_sub, derivative_C, derivative_X, zero_sub, derivative_neg, derivative_one,
    derivative_natCast, neg_zero, mul_zero, add_zero, map_add, map_one, map_natCast, map_mul,
    map_ofNat, zero_mul]
  push_cast
  ring

theorem second_sub_pow (c : ℝ) (n : ℕ) :
    derivative (derivative ((X - C c) ^ (n + 2))) =
      C (((n : ℝ) + 2) * (n + 1)) * (X - C c) ^ n := by
  rw [derivative_pow_succ, derivative_mul, derivative_mul, derivative_pow_succ]
  simp only [derivative_sub, derivative_C, derivative_X, sub_zero, derivative_one,
    derivative_natCast, mul_zero, add_zero, map_add, map_one, map_natCast, map_mul, map_ofNat,
    mul_one, zero_mul]
  push_cast
  ring

end Curvature

open Curvature in
/-- W1 is sharp: for every `R ≥ 2` and every cell `[l, l + w]`, `w > 0`, the polynomial
`(l + w - X)^R + (X - l)^R` passes at formal degree `R` and attains equality at the midpoint,
where `η = w / 2`. So no constant below `R (R - 1)` works, and the order `R^2 / η^2` is attained.
Its natural degree is `R` for even `R` and `R - 1` for odd `R` (the leading terms cancel). -/
theorem curvature_sharp (r : ℕ) {l w : ℝ} (hw : 0 < w) :
    Passes (r + 2) ((C (l + w) - X) ^ (r + 2) + (X - C l) ^ (r + 2)) l w ∧
      |(derivative (derivative ((C (l + w) - X) ^ (r + 2) + (X - C l) ^ (r + 2)))).eval
          (l + w / 2)| * min (l + w / 2 - l) (l + w - (l + w / 2)) ^ 2 =
        ((r + 2 : ℕ) : ℝ) * ((r + 2 : ℕ) - 1) *
          ((C (l + w) - X) ^ (r + 2) + (X - C l) ^ (r + 2)).eval (l + w / 2) := by
  have hdeg := peak_natDegree (r + 2) l w
  refine ⟨⟨restricted_nonneg_of_cone hdeg ?_, ?_, ?_⟩, ?_⟩
  · rw [peak_comp]
    exact Heredity.cone_smul (by positivity)
      (Heredity.cone_add (Heredity.cone_basis _ 0) (Heredity.cone_basis _ (Fin.last _)))
  · rw [restricted_first hdeg]
    have e : ((C (l + w) - X) ^ (r + 2) + (X - C l) ^ (r + 2)).eval l = w ^ (r + 2) := by
      simp
    rw [e]
    positivity
  · rw [restricted_last hdeg]
    have e : ((C (l + w) - X) ^ (r + 2) + (X - C l) ^ (r + 2)).eval (l + w) = w ^ (r + 2) := by
      simp
    rw [e]
    positivity
  · have e1 : l + w / 2 - l = w / 2 := by ring
    have e2 : l + w - (l + w / 2) = w / 2 := by ring
    rw [e1, e2, min_self, derivative_add, derivative_add, second_pow_sub, second_sub_pow]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
    rw [e1, e2]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    ring

/-- W1, contrapositive form: where `|p''(a)| ≥ 1`, a cell with coefficients `≥ 0` at degree `R`
holding `a` inside is short on one side: `min (a - l) (l + w - a)^2 ≤ R (R - 1) p(a)`. -/
theorem cell_short {R : ℕ} {p : ℝ[X]} (hR : p.natDegree ≤ R) {l w a : ℝ}
    (h : ∀ k, 0 ≤ restricted R p l w k) (ha : a ∈ Set.Ioo l (l + w))
    (h1 : 1 ≤ |(derivative (derivative p)).eval a|) :
    min (a - l) (l + w - a) ^ 2 ≤ R * (R - 1) * p.eval a := by
  have := curvature_le hR h ha
  nlinarith [sq_nonneg (min (a - l) (l + w - a))]

/-- W2, grid form: a dyadic leaf of depth `D` whose coefficients are `≥ 0` at degree `R`, holding
a point `a` at distance at least `g > 0` from every point of `2^(-D) ℤ`, has
`|p''(a)| g^2 ≤ R (R - 1) p(a)`. The gap hypothesis puts `a` strictly inside the leaf. -/
theorem curvature_grid {R : ℕ} {p : ℝ[X]} (hR : p.natDegree ≤ R) {l : Leaf}
    (h : ∀ k, 0 ≤ restricted R p l.low l.width k) {a g : ℝ} (hg : 0 < g)
    (ha : a ∈ Set.Icc l.low l.high) (hgap : ∀ n : ℤ, g ≤ |a - n / 2 ^ l.depth|) :
    |(derivative (derivative p)).eval a| * g ^ 2 ≤ R * (R - 1) * p.eval a := by
  have h1 : g ≤ a - l.low := by
    have := hgap l.index
    rw [abs_of_nonneg (by simpa [Leaf.low] using sub_nonneg.mpr ha.1)] at this
    simpa [Leaf.low] using this
  have h2 : g ≤ l.low + l.width - a := by
    have := hgap (l.index + 1)
    have hh : (((l.index + 1 : ℤ) : ℝ)) / 2 ^ l.depth = l.high := by
      rw [Leaf.high_eq]; push_cast; ring
    rw [hh, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha.2)] at this
    exact this
  have hin : a ∈ Set.Ioo l.low (l.low + l.width) := ⟨by linarith, by linarith⟩
  have hc := curvature_le hR h hin
  have hmin : g ≤ min (a - l.low) (l.low + l.width - a) := le_min h1 h2
  have hsq : g ^ 2 ≤ min (a - l.low) (l.low + l.width - a) ^ 2 :=
    pow_le_pow_left₀ hg.le hmin 2
  have habs := abs_nonneg ((derivative (derivative p)).eval a)
  nlinarith [mul_le_mul_of_nonneg_left hsq habs]

/-- A rational `c / v` with odd `v` not dividing `c` lies at distance at least `1 / (v 2^D)`
from every point of `2^(-D) ℤ`. -/
theorem odd_grid_gap {c v : ℕ} (hv : Odd v) (hc : ¬ v ∣ c) (D : ℕ) (n : ℤ) :
    1 / ((v : ℝ) * 2 ^ D) ≤ |(c : ℝ) / v - n / 2 ^ D| := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv.pos
  have h2 : (0 : ℝ) < 2 ^ D := by positivity
  have hz : (c : ℤ) * 2 ^ D - n * v ≠ 0 := by
    intro hz
    have hd : (v : ℤ) ∣ (c : ℤ) * 2 ^ D := ⟨n, by linarith⟩
    have hcop : IsCoprime (v : ℤ) (2 ^ D) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime v (2 ^ D) := (Nat.coprime_two_right.mpr hv).pow_right D
      exact_mod_cast this
    exact hc (Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right hd))
  have hz1 : (1 : ℝ) ≤ |(((c : ℤ) * 2 ^ D - n * v : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have e : (c : ℝ) / v - n / 2 ^ D = (((c : ℤ) * 2 ^ D - n * v : ℤ) : ℝ) / (v * 2 ^ D) := by
    push_cast
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < v * 2 ^ D)]
  exact div_le_div_of_nonneg_right hz1 (by positivity)

/-- W2, odd anchor: a leaf of depth `D` with coefficients `≥ 0` at degree `R` holding
`a = c / v`, `v` odd, `v ∤ c`, has `|p''(a)| ≤ R (R - 1) p(a) v^2 4^D`. -/
theorem curvature_odd {R : ℕ} {p : ℝ[X]} (hR : p.natDegree ≤ R) {l : Leaf}
    (h : ∀ k, 0 ≤ restricted R p l.low l.width k) {c v : ℕ} (hv : Odd v) (hc : ¬ v ∣ c)
    (ha : (c : ℝ) / v ∈ Set.Icc l.low l.high) :
    |(derivative (derivative p)).eval ((c : ℝ) / v)| ≤
      R * (R - 1) * p.eval ((c : ℝ) / v) * v ^ 2 * 4 ^ l.depth := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv.pos
  have hg : (0 : ℝ) < 1 / (v * 2 ^ l.depth) := by positivity
  have key := curvature_grid hR h hg ha (odd_grid_gap hv hc l.depth)
  have e : (1 / ((v : ℝ) * 2 ^ l.depth)) ^ 2 * (v ^ 2 * 4 ^ l.depth) = 1 := by
    rw [show (4 : ℝ) ^ l.depth = (2 ^ l.depth) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
  have hpos : (0 : ℝ) ≤ v ^ 2 * 4 ^ l.depth := by positivity
  have := mul_le_mul_of_nonneg_right key hpos
  calc
    |(derivative (derivative p)).eval ((c : ℝ) / v)| =
        |(derivative (derivative p)).eval ((c : ℝ) / v)| *
          ((1 / ((v : ℝ) * 2 ^ l.depth)) ^ 2 * (v ^ 2 * 4 ^ l.depth)) := by rw [e, mul_one]
    _ ≤ _ := by nlinarith [this]

/-- `N (N - 1)` is monotone on formal degrees. -/
theorem degree_factor_mono {N R : ℕ} (h : N ≤ R) :
    (N : ℝ) * (N - 1) ≤ R * (R - 1) := by
  have h' : (N : ℝ) ≤ R := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have : N = 0 := by omega
    subst this
    simp
  · have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith

/-- W2 on certificates: every dyadic tiling whose leaves pass at formal degrees chosen per leaf
in `[natDegree p, R]` has a leaf `l` holding `c / v` (`v` odd, `v ∤ c`, `c ≤ v`) with
`|p''(c / v)| ≤ R (R - 1) p(c / v) v^2 4^depth`, and at least `depth + 1` leaves. -/
theorem tiling_curvature_odd {R : ℕ} {p : ℝ[X]} {leaves : List Leaf}
    (ht : DyadicTiling leaves)
    (hacc : ∀ l ∈ leaves, ∃ N, p.natDegree ≤ N ∧ N ≤ R ∧ LeafPositive N p l)
    {c v : ℕ} (hv : Odd v) (hc : ¬ v ∣ c) (hcv : c ≤ v) :
    ∃ l ∈ leaves, (c : ℝ) / v ∈ Set.Icc l.low l.high ∧
      |(derivative (derivative p)).eval ((c : ℝ) / v)| ≤
        R * (R - 1) * p.eval ((c : ℝ) / v) * v ^ 2 * 4 ^ l.depth ∧
      l.depth + 1 ≤ leaves.length := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv.pos
  have hmem : (c : ℝ) / v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hv0]; exact_mod_cast hcv⟩
  obtain ⟨l, hl, hx⟩ := ht.covers _ hmem
  obtain ⟨N, hN, hNR, hpass⟩ := hacc l hl
  refine ⟨l, hl, hx, ?_, tiling_depth_succ_le_length ht hl⟩
  have key := curvature_odd hN hpass.1 hv hc hx
  have hval : 0 ≤ p.eval ((c : ℝ) / v) :=
    (passes_pos hN hpass _ hx).le
  have hmono := degree_factor_mono hNR
  have hw : (0 : ℝ) ≤ p.eval ((c : ℝ) / v) * v ^ 2 * 4 ^ l.depth := by positivity
  calc
    _ ≤ (N : ℝ) * (N - 1) * p.eval ((c : ℝ) / v) * v ^ 2 * 4 ^ l.depth := key
    _ = (N : ℝ) * (N - 1) * (p.eval ((c : ℝ) / v) * v ^ 2 * 4 ^ l.depth) := by ring
    _ ≤ R * (R - 1) * (p.eval ((c : ℝ) / v) * v ^ 2 * 4 ^ l.depth) :=
      mul_le_mul_of_nonneg_right hmono hw
    _ = _ := by ring

/-- H1 refuted: elevation weakens W1. The native constant `d (d - 1)`, `d = natDegree p`, does
not bound a cell accepted at a higher formal degree. For `p_k = 4^k (2X - 1)^2 + 1`, of degree
`2`, the unit interval passes at `R = 4^k + 1`, and at `1/2` the ratio is `2 (R - 1)`:
`|p_k''(1/2)| (1/2)^2 = 2 * 4^k * p_k(1/2)`. -/
theorem curvature_elevated (k : ℕ) :
    (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1).natDegree = 2 ∧
      Passes (4 ^ k + 1) (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1) 0 1 ∧
      |(derivative (derivative (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1))).eval (1 / 2)| *
          min (1 / 2 - 0) (0 + 1 - 1 / 2) ^ 2 =
        2 * 4 ^ k * (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1).eval (1 / 2) := by
  have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨?_, (elevation_passes k (by omega)).mpr (Nat.lt_succ_self _), ?_⟩
  · have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    compute_degree!
  · have e : (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1 : ℝ[X]) =
        C (4 * 4 ^ k) * X ^ 2 - C (4 * 4 ^ k) * X + C (4 ^ k + 1) := by
      simp only [map_mul, map_add, map_one, map_ofNat]
      ring
    rw [e]
    simp only [derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow, derivative_X,
      derivative_C, map_natCast]
    norm_num
    ring

/-- H1 refuted as a universal statement. -/
theorem curvature_native_refuted :
    ¬ ∀ (R : ℕ) (p : ℝ[X]) (l w a : ℝ), p.natDegree ≤ R → Passes R p l w →
      a ∈ Set.Ioo l (l + w) →
        |(derivative (derivative p)).eval a| * min (a - l) (l + w - a) ^ 2 ≤
          p.natDegree * (p.natDegree - 1) * p.eval a := by
  intro h
  obtain ⟨hd, hp, he⟩ := curvature_elevated 1
  have := h _ _ 0 1 (1 / 2) (by rw [hd]; norm_num) hp ⟨by norm_num, by norm_num⟩
  rw [he, hd] at this
  have hv : (C ((4 : ℝ) ^ 1) * (2 * X - 1) ^ 2 + 1).eval (1 / 2) = 1 := by norm_num
  rw [hv] at this
  norm_num at this

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.curvature_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.curvature_le

/-- info: 'Navier.Semantics.UnitSign.curvature_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.curvature_sharp

/-- info: 'Navier.Semantics.UnitSign.curvature_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.curvature_grid

/-- info: 'Navier.Semantics.UnitSign.tiling_curvature_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tiling_curvature_odd

/-- info: 'Navier.Semantics.UnitSign.curvature_native_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.curvature_native_refuted
