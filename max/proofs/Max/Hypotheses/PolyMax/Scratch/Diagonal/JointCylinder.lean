import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSection
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRuling

/-! # No common low-degree cylindrical exception

The direction of translation and the equation can both be chosen
from the observed positions. A transverse coordinate section of the
cylinder is a curve even if the equation has repeated factors.
The charge sum is used for criticality along affine lines.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCylinder

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology
open JointRuling JointTraces
open JointSection

set_option autoImplicit false
noncomputable section

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

variable {u : Space} {T : Set Space}

def sweeps (T : Set Space) (u : Space) := {x | ∃ y ∈ T, ∃ t : ℝ, y + t • u = x}

theorem move (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (h : Covered T) (hu : u ≠ 0) :
    Absent p q (sweeps T u) := by
  obtain ⟨ι,c,f,sub⟩ := h
  apply JointNull.countable (fun i => rulings (f i) (fun _ => u)) _ (fun _ => lines hp hq net ..)
  rintro _ ⟨y,hy,t,rfl⟩
  obtain ⟨i,s,df,rfl⟩ := mem_iUnion.mp (sub hy)
  exact mem_iUnion.mpr ⟨i,s,t,df,differentiableAt_const _,hu,rfl⟩

def Parallel (P : Poly) (u : Space) := ∀ x ∈ sheet P, ∀ t : ℝ, x + t • u ∈ sheet P

theorem cover (c : Parallel P u) {j : Fin 3} (live : u j ≠ 0) (z : Space) :
    sheet P ⊆ sweeps {x ∈ sheet P | x j = z j} u := by
  intro x hx
  let t := (z j - x j) / u j
  refine ⟨x + t • u,⟨c x hx t,?_⟩,-t,?_⟩
  · change x j + t * u j = z j
    rw [show t * u j = z j - x j from div_mul_cancel₀ _ live]
    ring
  rw [neg_smul,add_neg_cancel_right]

theorem absent (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (ne : P ≠ 0) (hu : u ≠ 0) (c : Parallel P u) :
    Absent p q (sheet P) := by
  obtain ⟨j,live⟩ : ∃ j, u j ≠ 0 := by
    by_contra! all
    exact hu (by ext i; exact all i)
  obtain ⟨z,hz⟩ := nonzero ne
  exact JointCurve.mono (move hp hq net (slice ne hz j) hu) (cover c live z)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCylinder
