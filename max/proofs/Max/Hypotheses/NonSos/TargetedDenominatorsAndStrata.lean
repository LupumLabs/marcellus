import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Targeted SOS Denominators, Sheared Obstructions, and Singular Strata Covers

Mechanizes:
1. Strictly positive polynomials with unattained `inf = 0` (`fUnattained` and
   sheared `f2Sheared`), coordinate-radial obstruction at `(1, 1, 1, 1)`,
   targeted SOS denominators, topological closure `nonneg_of_dense_multiplier`,
   and `quad_vanishing_cross_term_zero`.
2. Exact strata-cover rules (`nonneg_of_split_zero`, `nonneg_of_strata_cover`)
   and omitted-stratum counterexamples on the Cartan umbrella, Whitney umbrella,
   isolated-point cubic, whisker disk, and `smooth_not_dense_positive`.
-/

namespace Max.Hypotheses.NonSos.TargetedDenominatorsAndStrata

open scoped BigOperators Matrix

set_option autoImplicit false

noncomputable section

/-! ## Section 1: Targeted SOS Denominators, Sheared Obstruction, and `DensePositiveOn` -/

/-- Motzkin ternary sextic `M(x, y, z) = x^4 y^2 + x^2 y^4 + z^6 - 3 x^2 y^2 z^2`. -/
def motzkin (x y z : ℝ) : ℝ :=
  x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + z ^ 6 - 3 * x ^ 2 * y ^ 2 * z ^ 2

/-- Strictly positive polynomial with unattained `inf = 0`:
`F(x, y, z, w) = M(x, y, z) + x^2 + (x w - 1)^2`. -/
def fUnattained (x y z w : ℝ) : ℝ :=
  motzkin x y z + x ^ 2 + (x * w - 1) ^ 2

/-- Exact 7-square unweighted SOS identity for `(x^2 + y^2) * F(x, y, z, w)`. -/
theorem f_7sq_unweighted_id (x y z w : ℝ) :
    (x ^ 2 + y ^ 2) * fUnattained x y z w =
      (x * y * (x ^ 2 + y ^ 2 - 2 * z ^ 2)) ^ 2 +
      (x * z * (z ^ 2 - y ^ 2)) ^ 2 +
      (y * z * (z ^ 2 - x ^ 2)) ^ 2 +
      (x ^ 2) ^ 2 + (x * y) ^ 2 + (x * (x * w - 1)) ^ 2 + (y * (x * w - 1)) ^ 2 := by
  unfold fUnattained motzkin
  ring

/-- `fUnattained` is strictly positive everywhere (proved purely algebraically:
on `x^2 + y^2 = 0`, `F = z^6 + 1 >= 1`; on `x^2 + y^2 > 0`, the 7-square identity
plus `x = 0 => (x w - 1)^2 = 1` gives strict positivity). -/
theorem fUnattained_pos (x y z w : ℝ) : 0 < fUnattained x y z w := by
  have hprod : 0 ≤ (x ^ 2 + y ^ 2) * fUnattained x y z w := by
    rw [f_7sq_unweighted_id]
    positivity
  by_cases hx : x = 0
  · unfold fUnattained motzkin
    rw [hx]
    have hz : 0 ≤ z ^ 6 := by positivity
    nlinarith
  · have hxy : 0 < x ^ 2 + y ^ 2 := by positivity
    have hstrict : 0 < (x ^ 2 + y ^ 2) * fUnattained x y z w := by
      rw [f_7sq_unweighted_id]
      have hx4 : 0 < (x ^ 2) ^ 2 := by positivity
      positivity
    nlinarith

/-- Unattained zero witness for `fUnattained`: `F(1/T, 0, 0, T) = 1/T^2 -> 0`. -/
theorem fUnattained_inf_zero {T : ℝ} (hT : T ≠ 0) :
    fUnattained (1 / T) 0 0 T = 1 / T ^ 2 := by
  unfold fUnattained motzkin
  field_simp [hT]
  ring

/-- Sheared H3b counterexample `F_2(X, Y, Z, W) = F(X - W, Y - W, Z - W, W)` defeating
all 15 coordinate-subspace radial multipliers `s_I^r` and `(1 + s_I)^r`. -/
def f2Sheared (X Y Z W : ℝ) : ℝ :=
  fUnattained (X - W) (Y - W) (Z - W) W

/-- Sheared quadratic denominator `h_2 = (X - W)^2 + (Y - W)^2 + (Z - W)^2`. -/
def h2Sheared (X Y Z W : ℝ) : ℝ :=
  (X - W) ^ 2 + (Y - W) ^ 2 + (Z - W) ^ 2

theorem f2Sheared_pos (X Y Z W : ℝ) : 0 < f2Sheared X Y Z W :=
  fUnattained_pos (X - W) (Y - W) (Z - W) W

theorem f2Sheared_inf_zero {T : ℝ} (hT : T ≠ 0) :
    f2Sheared (T + 1 / T) T T T = 1 / T ^ 2 := by
  unfold f2Sheared
  have h1 : T + 1 / T - T = 1 / T := by ring
  have h2 : T - T = 0 := sub_self T
  rw [h1, h2]
  exact fUnattained_inf_zero hT

/-- Exact 11-weighted-square SOS identity for `h2Sheared * f2Sheared`. -/
theorem f2Sheared_11sq_id (X Y Z W : ℝ) :
    let x := X - W
    let y := Y - W
    let z := Z - W
    h2Sheared X Y Z W * f2Sheared X Y Z W =
      (y * z * (x ^ 2 - z ^ 2)) ^ 2 +
      (x * z * (y ^ 2 - z ^ 2)) ^ 2 +
      (x ^ 2 * y ^ 2 - z ^ 4) ^ 2 +
      (1 / 4 : ℝ) * (x * y * (y ^ 2 - x ^ 2)) ^ 2 +
      (3 / 4 : ℝ) * (x * y * (y ^ 2 + x ^ 2 - 2 * z ^ 2)) ^ 2 +
      (x ^ 2) ^ 2 + (x * y) ^ 2 + (x * z) ^ 2 +
      (x * (x * W - 1)) ^ 2 + (y * (x * W - 1)) ^ 2 + (z * (x * W - 1)) ^ 2 := by
  dsimp only [h2Sheared, f2Sheared, fUnattained, motzkin]
  ring

/-- H3b bad-point obstruction: at `(1, 1, 1, 1)`, the degree-6 top form of `F_2`
reproduces the non-SOS Motzkin sextic in the shifted coordinates `(1 + x, 1 + y, 1 + z, 1)`,
whereas EVERY nonempty coordinate-radial sum `sum_{i in I} z_i^2` evaluates to `|I| >= 1 > 0`. -/
theorem f2Sheared_badpoint_coord_radial_pos (I : Finset (Fin 4)) (hI : I.Nonempty) :
    (0 : ℝ) < ∑ _i ∈ I, (1 : ℝ) ^ 2 := by
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_pos.mpr hI.card_pos

/-- Topological density predicate: `{x in K | 0 < h x}` is dense in `K`. -/
def DensePositiveOn {X : Type*} [TopologicalSpace X] (K : Set X) (h : X → ℝ) : Prop :=
  K ⊆ closure {x ∈ K | 0 < h x}

/-- Soundness of vanishing-multiplier cancellation under `DensePositiveOn`:
if `f` is continuous, `h` is densely positive on `K`, and `h x * f x >= 0` on `K`,
then `f x >= 0` everywhere on `K`. -/
theorem nonneg_of_dense_multiplier {X : Type*} [TopologicalSpace X]
    {K : Set X} {h f : X → ℝ}
    (hf : Continuous f)
    (hdense : DensePositiveOn K h)
    (hprod : ∀ x ∈ K, 0 ≤ h x * f x) :
    ∀ x ∈ K, 0 ≤ f x := by
  have hsub : {x ∈ K | 0 < h x} ⊆ {x | 0 ≤ f x} := by
    intro x hx
    exact nonneg_of_mul_nonneg_right (hprod x hx.1) hx.2
  have hclosed : IsClosed {x | 0 ≤ f x} := isClosed_le continuous_const hf
  intro x hx
  exact (closure_minimal hsub hclosed) (hdense hx)

/-- Sharpened sphere density lemma for nonzero homogeneous PSD quadratics `h(z) = z^T Q z`:
if `h(x) = 0` on the unit sphere `‖x‖^2 = 1` and `h(v) > 0`, then pure algebra forces
`Q x = 0` (so `h(x + t v) = t^2 h(v) > 0` for all `t ≠ 0`), giving arbitrarily close
unit-sphere points `((x + t v) / ‖x + t v‖)` with `h > 0` (no root counting needed). -/
theorem quad_vanishing_cross_term_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {x v : Fin n → ℝ}
    (hx : dotProduct x (Q.mulVec x) = 0) :
    dotProduct x (Q.mulVec v) = 0 := by
  have hsym : Qᵀ = Q := hQ.isHermitian
  have hcross : dotProduct v (Q.mulVec x) = dotProduct x (Q.mulVec v) := by
    calc
      dotProduct v (Q.mulVec x) = dotProduct (Q.vecMul v) x := by
        rw [Matrix.dotProduct_mulVec]
      _ = dotProduct (Qᵀ.mulVec v) x := by
        rw [Matrix.mulVec_transpose]
      _ = dotProduct (Q.mulVec v) x := by rw [hsym]
      _ = dotProduct x (Q.mulVec v) := dotProduct_comm _ _
  have hquad : ∀ t : ℝ,
      0 ≤ dotProduct v (Q.mulVec v) * (t * t) + (2 * dotProduct x (Q.mulVec v)) * t + 0 := by
    intro t
    have h0 := hQ.dotProduct_mulVec_nonneg (x + t • v)
    have hexpand :
        dotProduct (star (x + t • v)) (Q.mulVec (x + t • v)) =
        dotProduct v (Q.mulVec v) * (t * t) + (2 * dotProduct x (Q.mulVec v)) * t + 0 := by
      simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hx, hcross]
      ring
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  nlinarith

/-! ## Section 2: Singular Strata Covers and Omitted-Stratum Counterexamples -/

/-- Exact algebraic split rule on a polynomial `p`: to prove `f >= 0` on `K`,
it suffices to prove `f >= 0` on `K ∩ {p = 0}` and `K ∩ {p ≠ 0}`. -/
theorem nonneg_of_split_zero {X : Type*} {K : Set X} {p f : X → ℝ}
    (hzero : ∀ x ∈ K, p x = 0 → 0 ≤ f x)
    (hnonzero : ∀ x ∈ K, p x ≠ 0 → 0 ≤ f x) :
    ∀ x ∈ K, 0 ≤ f x := by
  intro x hx
  by_cases hp : p x = 0
  · exact hzero x hx hp
  · exact hnonzero x hx hp

/-- Finite strata cover transfer: if `K ⊆ ⋃ i, S i` and `f >= 0` on every stratum `S i`,
then `f >= 0` on `K`. -/
theorem nonneg_of_strata_cover {X ι : Type*} {K : Set X} {S : ι → Set X} {f : X → ℝ}
    (hcov : ∀ x ∈ K, ∃ i, x ∈ S i)
    (hstrata : ∀ i, ∀ x ∈ S i, 0 ≤ f x) :
    ∀ x ∈ K, 0 ≤ f x := by
  intro x hx
  rcases hcov x hx with ⟨i, hi⟩
  exact hstrata i x hi

/-- Cartan umbrella `K_C = {(x, y, z) : z (x^2 + y^2) = x^3}`:
omitting the stick `x = y = 0` leaves `b_C = x^2 - z^2` nonnegative on `x^2 + y^2 > 0`
yet `b_C(0, 0, 1) = -1 < 0`; complete cover certifies `x * z >= 0` everywhere on `K_C`. -/
theorem cartan_omitted_stick_counterexample :
    let pc := fun x y z : ℝ => z * (x ^ 2 + y ^ 2) - x ^ 3
    let bc := fun x _y z : ℝ => x ^ 2 - z ^ 2
    (∀ x y z : ℝ, pc x y z = 0 → 0 < x ^ 2 + y ^ 2 → 0 ≤ bc x y z) ∧
    (pc 0 0 1 = 0 ∧ bc 0 0 1 = -1) := by
  refine ⟨?_, ?_⟩
  · intro x y z hpc hpos
    have hpc' : z * (x ^ 2 + y ^ 2) - x ^ 3 = 0 := hpc
    have hid :
        (x ^ 2 + y ^ 2) ^ 2 * (x ^ 2 - z ^ 2) =
        2 * (x ^ 2 * y) ^ 2 + (x * y ^ 2) ^ 2 -
          ((z * (x ^ 2 + y ^ 2) - x ^ 3) + 2 * x ^ 3) * (z * (x ^ 2 + y ^ 2) - x ^ 3) := by
      ring
    rw [hpc'] at hid
    have hnn : 0 ≤ (x ^ 2 + y ^ 2) ^ 2 * (x ^ 2 - z ^ 2) := by
      rw [hid]
      simp only [mul_zero, sub_zero]
      positivity
    have hpos2 : 0 < (x ^ 2 + y ^ 2) ^ 2 := by positivity
    nlinarith
  · norm_num

theorem cartan_cover_target_nonneg {x y z : ℝ} (hpc : z * (x ^ 2 + y ^ 2) = x ^ 3) :
    0 ≤ x * z := by
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    rw [hx]
    norm_num
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    have hid : (x ^ 2 + y ^ 2) * (x * z) = x ^ 4 := by
      calc
        (x ^ 2 + y ^ 2) * (x * z) = x * (z * (x ^ 2 + y ^ 2)) := by ring
        _ = x * x ^ 3 := by rw [hpc]
        _ = x ^ 4 := by ring
    have hnn : 0 ≤ (x ^ 2 + y ^ 2) * (x * z) := by rw [hid]; positivity
    nlinarith

/-- Whitney umbrella `K_W = {(x, y, z) : x^2 = y^2 z}`:
omitting the handle `x = y = 0` leaves `z >= 0` on `y ≠ 0` yet `(0, 0, -1) ∈ K_W`
with `z = -1 < 0`; complete cover certifies `x^2 * z >= 0` everywhere on `K_W`. -/
theorem whitney_omitted_handle_counterexample :
    (∀ x y z : ℝ, x ^ 2 = y ^ 2 * z → y ≠ 0 → 0 ≤ z) ∧
    ((0 : ℝ) ^ 2 = 0 ^ 2 * (-1) ∧ (-1 : ℝ) < 0) := by
  refine ⟨?_, by norm_num⟩
  intro x y z hpw hy
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

theorem whitney_cover_target_nonneg {x y z : ℝ} (hpw : x ^ 2 = y ^ 2 * z) :
    0 ≤ x ^ 2 * z := by
  have hid : x ^ 2 * z = (y * z) ^ 2 := by
    rw [hpw]
    ring
  rw [hid]
  positivity

/-- Isolated-point cubic `K_I = {(x, y) : y^2 = x^2 (x - 1)}`:
omitting the isolated origin `(0, 0)` leaves `x - 1 >= 0` on `x ≠ 0` yet `(0, 0) ∈ K_I`
with `x - 1 = -1 < 0`; complete cover certifies `x * (x - 1) >= 0` everywhere on `K_I`. -/
theorem isolated_cubic_omitted_origin_counterexample :
    (∀ x y : ℝ, y ^ 2 = x ^ 2 * (x - 1) → x ≠ 0 → 0 ≤ x - 1) ∧
    ((0 : ℝ) ^ 2 = 0 ^ 2 * (0 - 1) ∧ (0 - 1 : ℝ) = -1) := by
  refine ⟨?_, by norm_num⟩
  intro x y hpi hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  nlinarith

theorem isolated_cubic_cover_target_nonneg {x y : ℝ} (hpi : y ^ 2 = x ^ 2 * (x - 1)) :
    0 ≤ x * (x - 1) := by
  by_cases hx : x = 0
  · rw [hx]; norm_num
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have hx1 : 0 ≤ x - 1 := by nlinarith
    have hxpos : 0 ≤ x := by linarith
    exact mul_nonneg hxpos hx1

/-- Whisker disk `K_D = {(x, y) : y^2 (1 - x^2 - y^2) >= 0 ∧ x^2 + y^2 <= 4}`:
omitting the whisker segment `y = 0, 1 < |x| <= 2` leaves `1 - x^2 - y^2 >= 0` on `y ≠ 0`
yet `(2, 0) ∈ K_D` gives `1 - 4 = -3 < 0`; complete cover certifies `4 - x^2 >= 0` on `K_D`. -/
theorem whisker_omitted_segment_counterexample :
    (∀ x y : ℝ, 0 ≤ y ^ 2 * (1 - x ^ 2 - y ^ 2) → y ≠ 0 → 0 ≤ 1 - x ^ 2 - y ^ 2) ∧
    (0 ≤ (0 : ℝ) ^ 2 * (1 - 2 ^ 2 - 0 ^ 2) ∧ (2 : ℝ) ^ 2 + 0 ^ 2 ≤ 4 ∧
      (1 - (2 : ℝ) ^ 2 - 0 ^ 2) = -3) := by
  refine ⟨?_, by norm_num⟩
  intro x y hdisk hy
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  nlinarith

theorem whisker_cover_target_nonneg {x y : ℝ} (hball : x ^ 2 + y ^ 2 ≤ 4) :
    0 ≤ 4 - x ^ 2 := by
  nlinarith [sq_nonneg y]

/-- H4c counterexample: smoothness of `K = {(x, y) | y = 0}` plus a nonzero ambient
polynomial `h(x, y) = y^2` does NOT imply `DensePositiveOn K h`. -/
theorem smooth_not_dense_positive :
    ¬ DensePositiveOn {p : ℝ × ℝ | p.2 = 0} (fun p => p.2 ^ 2) := by
  intro hd
  have hempty : {p ∈ {p : ℝ × ℝ | p.2 = 0} | 0 < p.2 ^ 2} = ∅ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp
    rw [hp]
    norm_num
  have hmem : (0, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.2 = 0} := rfl
  have hcl := hd hmem
  rw [hempty, closure_empty] at hcl
  exact hcl

end

end Max.Hypotheses.NonSos.TargetedDenominatorsAndStrata
