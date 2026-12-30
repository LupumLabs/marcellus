import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! # General position for the one-anchor count -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}

def sep (p : Fin n → Space) (i k : Fin n) : ℝ := ‖p i - p k‖^2

@[simp] theorem sep_self (p : Fin n → Space) (i : Fin n) : sep p i i = 0 := by
  simp [sep]

theorem sep_comm (p : Fin n → Space) (i k : Fin n) : sep p i k = sep p k i := by
  rw [sep, sep, norm_sub_rev]

/-- No three collinear, no four coplanar and no right triangle.
The independence conditions on pairs include distinctness. -/
structure General (p : Fin n → Space) : Prop where
  affine : ∀ s : Finset (Fin n), s.card ≤ 4 → AffineIndependent ℝ (fun i : s => p i)
  oblique : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → sep p i k + sep p j k ≠ sep p i j

namespace General

theorem injective (gp : General p) : Function.Injective p := by
  intro i k e
  by_contra ne
  have h := (gp.affine {i,k} (by rw [Finset.card_pair ne]; decide)).injective
  exact ne (congrArg Subtype.val (h (a₁ := ⟨i, by simp⟩) (a₂ := ⟨k, by simp⟩) e))

theorem sep_ne (gp : General p) {i k : Fin n} (ne : i ≠ k) : sep p i k ≠ 0 :=
  pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (gp.injective.ne ne)))

theorem free (gp : General p) (hs : s.card ≤ 4) {f : Fin n → ℝ}
    (total : ∑ i ∈ s, f i = 0) (moment : ∑ i ∈ s, f i • p i = 0) :
    ∀ i ∈ s, f i = 0 := by
  have h := (gp.affine s hs).eq_zero_of_sum_eq_zero (s := Finset.univ)
    (w := fun i : s => f i)
    ((Finset.sum_coe_sort s _).trans total)
    ((Finset.sum_coe_sort s (fun i => f i • p i)).trans moment)
  exact fun i hi => h ⟨i,hi⟩ (Finset.mem_univ _)

end General

end
end Max.Hypotheses.PolyMax.ComplexDegree
