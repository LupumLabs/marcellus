import Max.Hypotheses.PolyMax.Bidegree.Signature
import Max.Hypotheses.PolyMax.Bidegree.Truncated.Window
import Max.Hypotheses.PolyMax.Sheet.Orthant
import Max.Hypotheses.PolyMax.Sheet.Parity.Cut
import Max.Hypotheses.PolyMax.Sheet.Proper

/-! # Discrepancy of signs on the complete softened lift -/

namespace Max.Hypotheses.PolyMax.Sheet.Imbalance

open Relative Bidegree.Truncated
open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ} {t : ℝ}

open Bidegree (jacobian)
open Orthant (strict strict_mul)

/-- The residual sign after orienting the physical three-dimensional block. -/
def weight (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j) : ℝ :=
  strict (Orientation.H p q j t z * (jacobian (system p q j t) z).det)

/-- Every nonvanishing test of these degrees has the same discrepancy
bound. This uses every real root, including those outside the positive
orthant. -/
theorem discrepancy {J : Type} [Fintype J] {z : J → Point j}
    (ht : 0 < t) (inj : Function.Injective z)
    (exactly : ∀ u, system p q j t u = 0 ↔ u ∈ range z)
    (regular : ∀ i, Function.Bijective (fderiv ℝ (system p q j t) (z i))) (k : ℕ) :
    Orthant.Discrepancy z (fun i => weight p q t (z i)) (4*k,16*k)
      (2*window (n-1) k - Bidegree.budget (degrees j) 4) := by
  intro P deg nz
  let r (i : Spatial ⊕ Ratio j) : ℝ := (Fintype.equivFin _ i).val
  have hr : Function.Injective r := fun _ _ he =>
    (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective (R := ℝ) he))
  have red := Bidegree.window_reduces (α := Spatial) (by simp [Spatial]) hr (degrees j)
    rfl (fun _ => rfl) (fun _ => rfl) k
  have nonzero (i) : Orientation.H p q j t (z i) *
      (jacobian (system p q j t) (z i)).det ≠ 0 := by
    have good := regular i
    obtain ⟨s,x,_,eq⟩ := Proper.graph p q j ht _ ((exactly _).mpr (mem_range_self i))
    rw [eq] at good ⊢
    exact left_ne_zero_of_mul (Orientation.signed ht good).ne'
  have ne (i) : (Orientation.H p q j t * P) (z i) ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul (nonzero i)) (nz i)
  have disc := Bidegree.Signature.discrepancy hr red (system_degrees p q j t)
    (Proper.bounded p q j ht) (Bidegree.mul (Orientation.degree p q j t) deg)
    (Parity.split j k) inj exactly regular ne
  rw [← Parity.card j,show 4 = Fintype.card Spatial by simp [Spatial]]
  convert disc using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold weight
  rw [← strict_mul (nonzero i) (nz i),Pi.mul_apply,mul_right_comm]
  rfl

theorem positive (ht : 0 < t) {z : Point j} (root : system p q j t z = 0)
    (reg : Function.Bijective (fderiv ℝ (system p q j t) z)) (pos : ∀ i, 0 < v j z i) :
    weight p q t z = 1 := by
  obtain ⟨x,eq⟩ := Proper.graph_signs p q j ht z root
  simp only [pos,decide_true] at eq
  rw [eq] at reg ⊢
  exact if_pos (Orientation.positive ht reg)

end
end Max.Hypotheses.PolyMax.Sheet.Imbalance
