import Navier.CyclicTail.MetricDual

/-! A joint factorization of two directions and their checkerboard reflections.
A skew change of the image columns cancels in the symmetric product. The
single-direction ceiling below applies to every choice of positive chord lengths. -/

namespace Navier.CyclicTail.Lattice.Relaxation.MetricDual

set_option autoImplicit false

variable {ι : Type*} (color : ι → Bool) (x y : Bool → ι → ℚ)

def paired (p : Bool → ι → ℚ) (k : Bool × Bool) : ι → ℚ :=
  reflected color (p k.1) k.2

/-- The image columns are modified only inside the factors. The tests still
use the two actual full images, including every exit. -/
def skew (h : Bool → ℚ) (k : Bool) (i : ι) : ℚ :=
  y k i + (if k then -h (color i) else h (color i)) * x (!k) i

def skewChords (h : Bool → ℚ) {t : Bool → ℚ} (ht : ∀ s, 0 < t s) (sign : ℚ) :
    Factors ι (Bool × Bool) where
  col k := (chords color (x k.1) (skew color x y h k.1) ht sign).col k.2
  weight k := (t k.2)⁻¹
  nonneg k := (inv_pos.mpr (ht k.2)).le

theorem skew_identity (h : Bool → ℚ) {t : Bool → ℚ} (ht : ∀ s, 0 < t s) (i j : ι) :
    product (fun _ => 1) (paired color x) (paired color y) i j +
      product (fun _ => 1) (paired color y) (paired color x) i j =
      (skewChords color x y h ht 1).gram i j - (skewChords color x y h ht (-1)).gram i j := by
  let z := skew color x y h
  have cancel :
      product (fun _ => 1) (paired color x) (paired color y) i j +
        product (fun _ => 1) (paired color y) (paired color x) i j =
      product (fun _ => 1) (paired color x) (paired color z) i j +
        product (fun _ => 1) (paired color z) (paired color x) i j := by
    cases hi : color i <;> cases hj : color j <;>
      simp [product, paired, reflected, z, skew, Fintype.sum_prod_type, hi, hj] <;> ring
  rw [cancel]
  simp only [product, paired, Factors.gram, skewChords, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => chord_identity color (x k) (z k) ht i j

/-- A scalar lower bound for the symmetric part of a two-column Gram block.
No eigenvalue estimate is needed. -/
theorem gram_floor {a b c d l : ℝ}
    (hl : l ≤ min a d - |(b + c) / 2|) (u v : ℝ) :
    l * (u ^ 2 + v ^ 2) ≤ a * u ^ 2 + (b + c) * u * v + d * v ^ 2 := by
  let r := (b + c) / 2
  have left : l + |r| ≤ a := (le_sub_iff_add_le.mp hl).trans (min_le_left _ _)
  have right : l + |r| ≤ d := (le_sub_iff_add_le.mp hl).trans (min_le_right _ _)
  have mid : 2 * r * u * v = (b + c) * u * v := by unfold r; ring
  rw [← mid]
  linarith only [mul_le_mul_of_nonneg_right left (sq_nonneg u),
    mul_le_mul_of_nonneg_right right (sq_nonneg v),
    mul_nonneg (sub_nonneg.mpr (le_abs_self r)) (sq_nonneg (u - v)),
    mul_nonneg (neg_le_iff_add_nonneg.mp (neg_le_abs r)) (sq_nonneg (u + v))]

/-- Verify a uniform ceiling for ordinary chords. Here m and q are the
squared masses of the input and image by color, p is their total pairing,
and d is any lower bound on the product of the two norms by color. -/
theorem chord_ceiling {m q d t : Bool → ℝ} {p c : ℝ}
    (hm : ∀ j, 0 ≤ m j) (hq : ∀ j, 0 ≤ q j) (hd : ∀ j, d j ^ 2 ≤ m j * q j)
    (ht : ∀ j, 0 < t j) (hc : 1 ≤ c ^ 2)
    (margin : 0 < (c ^ 2 - 1) * (∑ j, d j) + (c ^ 2 + 1) * p) :
    let D := ∑ j, (m j / t j + t j * q j)
    D - 2 * p < c ^ 2 * (D + 2 * p) := by
  intro D
  have h : 2 * (∑ j, d j) ≤ D := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hprod : m j / t j * (t j * q j) = m j * q j := by
      rw [← mul_assoc, div_mul_cancel₀ _ (ht j).ne']
    apply le_of_sq_le_sq _ (add_nonneg (div_nonneg (hm j) (ht j).le)
      (mul_nonneg (ht j).le (hq j)))
    nlinarith only [hd j, hprod, sq_nonneg (m j / t j - t j * q j)]
  linarith only [margin, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc)]

end Navier.CyclicTail.Lattice.Relaxation.MetricDual

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.skew_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.skew_identity

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.gram_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.gram_floor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricDual.chord_ceiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricDual.chord_ceiling
