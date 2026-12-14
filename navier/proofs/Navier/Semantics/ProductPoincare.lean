import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite product Poincare bounds derived from explicit one-dimensional line
inequalities. The proof uses variance decomposition and Jensen's inequality for
finite means. Axis successors and exact nonnegative edge weights are inputs;
no product spectral premise or native arithmetic correspondence is assumed.
-/

namespace Navier.Semantics.ProductPoincare

open Finset

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

noncomputable section

universe u v

variable {α : Type u} {β : Type v}

/-- The exact uniform mean over a finite type. -/
def mean [Fintype α] (q : α → ℝ) : ℝ :=
  (∑ i, q i) / (Fintype.card α : ℝ)

def variance [Fintype α] (q : α → ℝ) : ℝ :=
  ∑ i, (q i - mean q) ^ 2

def edgeEnergy [Fintype α] (next : α → α) (q : α → ℝ) : ℝ :=
  ∑ i, (q (next i) - q i) ^ 2

def mean2 [Fintype α] [Fintype β] (p : α → β → ℝ) : ℝ :=
  mean (fun i => mean (p i))

def variance2 [Fintype α] [Fintype β] (p : α → β → ℝ) : ℝ :=
  ∑ i, ∑ j, (p i j - mean2 p) ^ 2

private theorem card_positive [Fintype α] [Nonempty α] :
    0 < (Fintype.card α : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem sum_eq_card_mul_mean [Fintype α] [Nonempty α] (q : α → ℝ) :
    (∑ i, q i) = (Fintype.card α : ℝ) * mean q := by
  have nonzero : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (card_positive (α := α))
  simp only [mean]
  field_simp

theorem mean_sub [Fintype α] (p q : α → ℝ) :
    mean (fun i => p i - q i) = mean p - mean q := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem variance_nonnegative [Fintype α] (q : α → ℝ) : 0 ≤ variance q := by
  exact sum_nonneg fun _ _ => sq_nonneg _

private theorem square_sum_expansion [Fintype α] (q : α → ℝ) (value : ℝ) :
    (∑ i, (q i - value) ^ 2) = (∑ i, q i ^ 2) -
      2 * value * (∑ i, q i) + (Fintype.card α : ℝ) * value ^ 2 := by
  calc
    (∑ i, (q i - value) ^ 2) =
        ∑ i, (q i ^ 2 - 2 * value * q i + value ^ 2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        card_univ, nsmul_eq_mul]

/-- The cross term vanishes because the mean is the exact finite mean. -/
theorem sum_sq_sub_decomposition [Fintype α] [Nonempty α] (q : α → ℝ) (value : ℝ) :
    (∑ i, (q i - value) ^ 2) =
      variance q + (Fintype.card α : ℝ) * (mean q - value) ^ 2 := by
  rw [square_sum_expansion]
  unfold variance
  rw [square_sum_expansion]
  simp only [sum_eq_card_mul_mean q]
  ring

/-- Jensen's inequality for the square, derived from nonnegative variance. -/
theorem mean_square_le [Fintype α] [Nonempty α] (q : α → ℝ) :
    (Fintype.card α : ℝ) * mean q ^ 2 ≤ ∑ i, q i ^ 2 := by
  have decomposition := sum_sq_sub_decomposition q 0
  simp only [sub_zero] at decomposition
  have nonnegative := variance_nonnegative q
  linarith

theorem mean2_eq [Fintype α] [Fintype β] (p : α → β → ℝ) :
    mean2 p = (∑ i, ∑ j, p i j) /
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
  simp only [mean2, mean, ← sum_div, div_div]
  rw [mul_comm]

theorem mean2_eq_product [Fintype α] [Fintype β] (p : α → β → ℝ) :
    mean2 p = mean (fun entry : α × β => p entry.1 entry.2) := by
  simp only [mean2_eq, mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]

/-- Within-line variance plus the variance of line means. -/
theorem variance2_decomposition [Fintype α] [Fintype β] [Nonempty β]
    (p : α → β → ℝ) :
    variance2 p = (∑ i, variance (p i)) +
      (Fintype.card β : ℝ) * variance (fun i => mean (p i)) := by
  unfold variance2
  simp_rw [sum_sq_sub_decomposition]
  rw [sum_add_distrib, ← mul_sum]
  rfl

/-- Averaging the second factor cannot increase first-axis edge energy. -/
theorem mean_edge_energy_le [Fintype α] [Fintype β] [Nonempty β]
    (next : α → α) (p : α → β → ℝ) :
    (Fintype.card β : ℝ) * edgeEnergy next (fun i => mean (p i)) ≤
      ∑ i, ∑ j, (p (next i) j - p i j) ^ 2 := by
  simp only [edgeEnergy, mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [mean_sub] using mean_square_le (fun j => p (next i) j - p i j)

theorem weighted_line_bound [Fintype α] (next : α → α) (ell weight lambda : ℝ)
    (weight_nonnegative : 0 ≤ weight) (ell_le : ell ≤ weight * lambda)
    (line_bound : ∀ q : α → ℝ, lambda * variance q ≤ edgeEnergy next q)
    (q : α → ℝ) :
    ell * variance q ≤ weight * edgeEnergy next q := by
  calc
    ell * variance q ≤ (weight * lambda) * variance q :=
      mul_le_mul_of_nonneg_right ell_le (variance_nonnegative q)
    _ = weight * (lambda * variance q) := by ring
    _ ≤ weight * edgeEnergy next q :=
      mul_le_mul_of_nonneg_left (line_bound q) weight_nonnegative

/-- Two-factor tensorization. The second factor may already carry the combined
energy of several independent axes, so the theorem composes without a spectral
claim about that factor. -/
theorem tensorize_energy [Fintype α] [Fintype β] [Nonempty β]
    (next : α → α) (ell weight lambda : ℝ)
    (weight_nonnegative : 0 ≤ weight) (ell_le : ell ≤ weight * lambda)
    (line_bound : ∀ q : α → ℝ, lambda * variance q ≤ edgeEnergy next q)
    (secondEnergy : (β → ℝ) → ℝ)
    (second_bound : ∀ q : β → ℝ, ell * variance q ≤ secondEnergy q)
    (p : α → β → ℝ) :
    ell * variance2 p ≤
      weight * (∑ i, ∑ j, (p (next i) j - p i j) ^ 2) +
        ∑ i, secondEnergy (p i) := by
  have within : ell * (∑ i, variance (p i)) ≤ ∑ i, secondEnergy (p i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => second_bound (p i)
  have between : ell * ((Fintype.card β : ℝ) * variance (fun i => mean (p i))) ≤
      weight * (∑ i, ∑ j, (p (next i) j - p i j) ^ 2) := by
    calc
      ell * ((Fintype.card β : ℝ) * variance (fun i => mean (p i))) =
          (Fintype.card β : ℝ) * (ell * variance (fun i => mean (p i))) := by ring
      _ ≤ (Fintype.card β : ℝ) *
          (weight * edgeEnergy next (fun i => mean (p i))) :=
        mul_le_mul_of_nonneg_left
          (weighted_line_bound next ell weight lambda weight_nonnegative ell_le
            line_bound (fun i => mean (p i))) (le_of_lt (card_positive (α := β)))
      _ = weight * ((Fintype.card β : ℝ) *
          edgeEnergy next (fun i => mean (p i))) := by ring
      _ ≤ weight * (∑ i, ∑ j, (p (next i) j - p i j) ^ 2) :=
        mul_le_mul_of_nonneg_left (mean_edge_energy_le next p) weight_nonnegative
  rw [variance2_decomposition, mul_add]
  calc
    ell * (∑ i, variance (p i)) +
        ell * ((Fintype.card β : ℝ) * variance (fun i => mean (p i))) ≤
        (∑ i, secondEnergy (p i)) +
          weight * (∑ i, ∑ j, (p (next i) j - p i j) ^ 2) := add_le_add within between
    _ = _ := add_comm _ _

theorem weighted_two_factor [Fintype α] [Fintype β] [Nonempty β]
    (nextX : α → α) (nextY : β → β) (ell bX bY lambdaX lambdaY : ℝ)
    (_ell_nonnegative : 0 ≤ ell) (bX_nonnegative : 0 ≤ bX) (bY_nonnegative : 0 ≤ bY)
    (ell_le_X : ell ≤ bX * lambdaX) (ell_le_Y : ell ≤ bY * lambdaY)
    (lineX : ∀ q : α → ℝ, lambdaX * variance q ≤ edgeEnergy nextX q)
    (lineY : ∀ q : β → ℝ, lambdaY * variance q ≤ edgeEnergy nextY q)
    (p : α → β → ℝ) :
    ell * variance2 p ≤
      bX * (∑ i, ∑ j, (p (nextX i) j - p i j) ^ 2) +
        bY * (∑ i, ∑ j, (p i (nextY j) - p i j) ^ 2) := by
  have bound := tensorize_energy nextX ell bX lambdaX bX_nonnegative ell_le_X lineX
    (fun q => bY * edgeEnergy nextY q)
    (weighted_line_bound nextY ell bY lambdaY bY_nonnegative ell_le_Y lineY) p
  simpa only [edgeEnergy, mul_sum] using bound

/-- The explicit exact mean over three finite coordinate axes. -/
def globalMean {nx ny nz : ℕ} (p : Fin nx → Fin ny → Fin nz → ℝ) : ℝ :=
  (∑ x, ∑ y, ∑ z, p x y z) / ((nx : ℝ) * (ny : ℝ) * (nz : ℝ))

/-- Independent weighted line bounds tensorize to the three-axis product.
The hypotheses need only the displayed line inequalities and coefficient
comparisons; positive one-dimensional gaps are a sufficient specialization. -/
theorem weighted_three_factor (nx ny nz : ℕ)
    (_nx_positive : 0 < nx) (ny_positive : 0 < ny) (nz_positive : 0 < nz)
    (nextX : Fin nx → Fin nx) (nextY : Fin ny → Fin ny) (nextZ : Fin nz → Fin nz)
    (ell bX bY bZ lambdaX lambdaY lambdaZ : ℝ)
    (ell_nonnegative : 0 ≤ ell)
    (bX_nonnegative : 0 ≤ bX) (bY_nonnegative : 0 ≤ bY) (bZ_nonnegative : 0 ≤ bZ)
    (ell_le_X : ell ≤ bX * lambdaX) (ell_le_Y : ell ≤ bY * lambdaY)
    (ell_le_Z : ell ≤ bZ * lambdaZ)
    (lineX : ∀ q : Fin nx → ℝ, lambdaX * variance q ≤ edgeEnergy nextX q)
    (lineY : ∀ q : Fin ny → ℝ, lambdaY * variance q ≤ edgeEnergy nextY q)
    (lineZ : ∀ q : Fin nz → ℝ, lambdaZ * variance q ≤ edgeEnergy nextZ q)
    (p : Fin nx → Fin ny → Fin nz → ℝ) :
    ell * (∑ x, ∑ y, ∑ z, (p x y z - globalMean p) ^ 2) ≤
      ∑ x, ∑ y, ∑ z,
        (bX * (p (nextX x) y z - p x y z) ^ 2 +
          bY * (p x (nextY y) z - p x y z) ^ 2 +
          bZ * (p x y (nextZ z) - p x y z) ^ 2) := by
  letI : Nonempty (Fin ny) := ⟨⟨0, ny_positive⟩⟩
  letI : Nonempty (Fin nz) := ⟨⟨0, nz_positive⟩⟩
  let secondEnergy : (Fin ny × Fin nz → ℝ) → ℝ := fun q =>
    bY * (∑ y, ∑ z, (q (nextY y, z) - q (y, z)) ^ 2) +
      bZ * (∑ y, ∑ z, (q (y, nextZ z) - q (y, z)) ^ 2)
  have second_bound : ∀ q : Fin ny × Fin nz → ℝ,
      ell * variance q ≤ secondEnergy q := by
    intro q
    have bound := weighted_two_factor nextY nextZ ell bY bZ lambdaY lambdaZ
      ell_nonnegative bY_nonnegative bZ_nonnegative ell_le_Y ell_le_Z lineY lineZ
      (fun y z => q (y, z))
    simpa only [variance, variance2, mean2_eq_product, Fintype.sum_prod_type,
      secondEnergy] using bound
  have bound := tensorize_energy nextX ell bX lambdaX bX_nonnegative ell_le_X lineX
    secondEnergy second_bound (fun x entry => p x entry.1 entry.2)
  simpa only [variance2, mean2_eq, Fintype.sum_prod_type, Fintype.card_fin,
    Fintype.card_prod, Nat.cast_mul, globalMean, mul_assoc, secondEnergy,
    mul_sum, sum_add_distrib, add_assoc] using bound

end
end Navier.Semantics.ProductPoincare

/-- info: 'Navier.Semantics.ProductPoincare.sum_eq_card_mul_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.sum_eq_card_mul_mean

/-- info: 'Navier.Semantics.ProductPoincare.mean_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.mean_sub

/-- info: 'Navier.Semantics.ProductPoincare.variance_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.variance_nonnegative

/-- info: 'Navier.Semantics.ProductPoincare.sum_sq_sub_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.sum_sq_sub_decomposition

/-- info: 'Navier.Semantics.ProductPoincare.mean_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.mean_square_le

/-- info: 'Navier.Semantics.ProductPoincare.mean2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.mean2_eq

/-- info: 'Navier.Semantics.ProductPoincare.mean2_eq_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.mean2_eq_product

/-- info: 'Navier.Semantics.ProductPoincare.variance2_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.variance2_decomposition

/-- info: 'Navier.Semantics.ProductPoincare.mean_edge_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.mean_edge_energy_le

/-- info: 'Navier.Semantics.ProductPoincare.weighted_line_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.weighted_line_bound

/-- info: 'Navier.Semantics.ProductPoincare.tensorize_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.tensorize_energy

/-- info: 'Navier.Semantics.ProductPoincare.weighted_two_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.weighted_two_factor

/-- info: 'Navier.Semantics.ProductPoincare.weighted_three_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ProductPoincare.weighted_three_factor
