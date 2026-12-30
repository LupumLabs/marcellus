import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirForm
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionFlow
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionSpread

/-! # Discarding all senders which dominate any geometric projection

A single set of at most 40k labels contains every sender with at least
a 1/k share of a nonzero absolute sum. Remaining senders see a common
set paying k copies of each term. The receiver, test and axis can all
change after this set is chosen. On an exactly balanced axis the same
price splits equally between the two signs on the entire array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirHeavy

open Electrostatics Resolution.BranchEigen RayPruneProjectionAtom RayPruneProjectionForm
open RayPruneProjectionPlane RayPruneProjectionFlow RayPruneProjectionSpread
open RayPruneReservoir RayPruneReservoirForm RayPruneReservoirMass
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e v : Space} {i j : Fin n}

def picked (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (k : ℕ) :=
  Classical.choose (select_all (table p q x) k)

theorem size (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (k : ℕ) :
    (picked p q x k).card ≤ k * 40 := by
  simpa only [RayPruneReservoirForm.count,picked] using
    (Classical.choose_spec (select_all (table p q x) k)).1

theorem valid (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (k : ℕ) :
    Keeps (table p q x) (picked p q x k) k :=
  (Classical.choose_spec (select_all (table p q x) k)).2

theorem support (off : ∀ i, x ≠ p i) (out : i ∉ picked p q x k)
    (A : Form) (e : Space) (j : Fin n) :
    (k : ℝ) * |term A p q x e j i| ≤ ∑ a ∈ picked p q x k, |term A p q x e j a| :=
  subtotal (terms off q A e j) (valid _ _ _ _) out

theorem diffuse (off : ∀ i, x ≠ p i) (out : i ∉ picked p q x k)
    (A : Form) (e : Space) (j : Fin n) :
    ((k : ℝ)+1) * |term A p q x e j i| ≤ spread A p q x e j :=
  RayPruneReservoirMass.full (terms off q A e j) (valid _ _ _ _) out

theorem selected (off : ∀ i, x ≠ p i) {A : Form}
    (nz : term A p q x e j i ≠ 0) (high : spread A p q x e j ≤ k * |term A p q x e j i|) :
    i ∈ picked p q x k := by
  by_contra out
  exact (RayPruneReservoirMass.strict (terms off q A e j) (valid _ _ _ _) out nz).not_ge high

theorem two_sided (off : ∀ i, x ≠ p i) (out : i ∉ picked p q x k)
    (ax : Axis p q x e) (norm : Normal p q x e v) (j : Fin n) :
    ((k : ℝ)+1) * |RayPruneProjectionPlane.force p q x e v j i| ≤ 2 * back p q x e v j := by
  have h := diffuse off out ⟨0,v,0⟩ e j
  have eq (a) : term ⟨0,v,0⟩ p q x e j a = 3 * RayPruneProjectionPlane.force p q x e v j a := by
    simp [term,RayPruneProjectionForm.read,RayPruneProjectionPlane.force,mul_assoc]
  simp only [spread,eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),← Finset.mul_sum,
    both off ax norm] at h
  linarith only [h]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirHeavy
