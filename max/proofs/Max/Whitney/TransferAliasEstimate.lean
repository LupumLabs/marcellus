import Max.Whitney.TransferAlias
import Mathlib.Algebra.Order.Chebyshev

/-! The alternating transverse load is controlled by periodic edge differences. -/

namespace Max.TransferAlias

open scoped BigOperators

noncomputable section

set_option autoImplicit false

/-- The forward difference along one transverse field interval. -/
def diffY {n : ℕ} (a : Transverse n) : Transverse n :=
  fun y z => (a (next y) z - a y z) / width n

/-- The forward difference along the other transverse field interval. -/
def diffZ {n : ℕ} (a : Transverse n) : Transverse n :=
  fun y z => (a y (next z) - a y z) / width n

private theorem alternating_pairs {n : ℕ} (f : Vertex n → ℝ) :
    (∑ y, alternating y * f y) = ∑ y, if y.2 then 0 else f (next y) - f y := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp [alternating, next, sub_eq_add_neg]

private def yWeight {n : ℕ} (y z : Vertex n) : ℝ :=
  if y.2 then 0 else 1 + alternating z

private def zWeight {n : ℕ} (z : Vertex n) : ℝ := if z.2 then 0 else 1

private def weightedDiff {n : ℕ} (a : Transverse n) : Transverse n :=
  fun y z => yWeight y z * diffY a y z + zWeight z * diffZ a y z

private theorem group_y {n : ℕ} (a : Transverse n) :
    (∑ y, ∑ z, alternating y * (1 + alternating z) * a y z) =
      ∑ y, ∑ z, yWeight y z * (a (next y) z - a y z) := by
  calc
    _ = ∑ z, ∑ y, alternating y * (1 + alternating z) * a y z := Finset.sum_comm
    _ = ∑ z, (1 + alternating z) * (∑ y, alternating y * a y z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ z, ∑ y, yWeight y z * (a (next y) z - a y z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [alternating_pairs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      cases h : y.2 <;> simp [yWeight, h]
    _ = _ := Finset.sum_comm

private theorem group_z {n : ℕ} (a : Transverse n) :
    (∑ y, ∑ z, alternating z * a y z) = ∑ y, ∑ z, zWeight z * (a y (next z) - a y z) := by
  apply Finset.sum_congr rfl
  intro y _
  rw [alternating_pairs]
  apply Finset.sum_congr rfl
  intro z _
  cases h : z.2 <;> simp [zWeight, h]

private theorem grouped_load {n : ℕ} (a : Transverse n) :
    pairing (loadError (width n)) a = width n ^ 3 * (∑ y, ∑ z, weightedDiff a y z) := by
  calc
    _ = width n ^ 2 * (∑ y, ∑ z, (alternating y * (1 + alternating z) + alternating z) * a y z) := by
      simp only [pairing, loadError_formula, Finset.mul_sum, mul_assoc]
    _ = width n ^ 2 *
        ((∑ y, ∑ z, alternating y * (1 + alternating z) * a y z) + (∑ y, ∑ z, alternating z * a y z)) := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ = width n ^ 2 * (∑ y, ∑ z,
        (yWeight y z * (a (next y) z - a y z) + zWeight z * (a y (next z) - a y z))) := by
      rw [group_y a, group_z a]
      simp only [Finset.sum_add_distrib]
    _ = width n ^ 2 * (∑ y, ∑ z, width n * weightedDiff a y z) := by
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      unfold weightedDiff diffY diffZ
      field_simp [(width_pos n).ne']
    _ = _ := by
      rw [show width n ^ 3 = width n ^ 2 * width n by ring, mul_assoc]
      simp only [Finset.mul_sum]

private theorem weightedDiff_sq_le {n : ℕ} (a : Transverse n) (y z : Vertex n) :
    (weightedDiff a y z) ^ 2 ≤ 4 * ((diffY a y z) ^ 2 + (diffZ a y z) ^ 2) := by
  have nonnegY := sq_nonneg (diffY a y z)
  have nonnegZ := sq_nonneg (diffZ a y z)
  cases hy : y.2 <;> cases hz : z.2 <;>
    simp [weightedDiff, yWeight, zWeight, alternating, hy, hz] <;> nlinarith

/-- Pairing the alternating load across even and odd vertices yields one
power of the width in the norm bound, uniformly in the number of intervals. -/
theorem periodic_alias_bound {n : ℕ} (a : Transverse n) :
    (pairing (loadError (width n)) a) ^ 2 ≤ 4 * width n ^ 4 *
      (∑ y : Vertex n, ∑ z : Vertex n, ((diffY a y z) ^ 2 + (diffZ a y z) ^ 2)) := by
  let card : ℝ := Fintype.card (Vertex n)
  have scale : width n * card = 1 := by
    simpa only [card, vertex_count] using width_mul_intervals n
  have cauchy : (∑ y, ∑ z, weightedDiff a y z) ^ 2 ≤ card ^ 2 * (∑ y, ∑ z, (weightedDiff a y z) ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Vertex n × Vertex n))) (f := fun p => weightedDiff a p.1 p.2)
    simpa only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, card, pow_two] using h
  have sumBound : (∑ y, ∑ z, (weightedDiff a y z) ^ 2) ≤
      4 * (∑ y, ∑ z, ((diffY a y z) ^ 2 + (diffZ a y z) ^ 2)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => weightedDiff_sq_le a y z
  calc
    _ = (width n ^ 3) ^ 2 * (∑ y, ∑ z, weightedDiff a y z) ^ 2 := by rw [grouped_load, mul_pow]
    _ ≤ (width n ^ 3) ^ 2 * (card ^ 2 * (∑ y, ∑ z, (weightedDiff a y z) ^ 2)) :=
      mul_le_mul_of_nonneg_left cauchy (sq_nonneg _)
    _ = width n ^ 4 * (width n * card) ^ 2 * (∑ y, ∑ z, (weightedDiff a y z) ^ 2) := by ring
    _ = width n ^ 4 * (∑ y, ∑ z, (weightedDiff a y z) ^ 2) := by rw [scale, one_pow, mul_one]
    _ ≤ width n ^ 4 * (4 * (∑ y, ∑ z, ((diffY a y z) ^ 2 + (diffZ a y z) ^ 2))) :=
      mul_le_mul_of_nonneg_left sumBound (pow_nonneg (width_pos n).le 4)
    _ = _ := by ring

end

end Max.TransferAlias

/-- info: 'Max.TransferAlias.periodic_alias_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferAlias.periodic_alias_bound
