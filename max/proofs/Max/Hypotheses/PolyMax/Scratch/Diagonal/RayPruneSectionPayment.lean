import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRolle

/-! # Physical charges for all roots, events and levels on a complete annulus

One projective comparison per component for the derivative controls
all signed levels of one line and the entire critical fiber on that
line. For equilibria it also suffices to compare the height alone.
The comparison remains a hypothesis on the physical graph.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPayment

open Electrostatics RayAngle RayPruneSectionGraph RayPruneSectionTrace
open RayPruneSectionEvent RayPruneSectionTicket Set

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Frame p q}
  {r R t : ℝ} {S : Set Space}

theorem events (h : Complete f r R) (pay : Paid (rate f) (patch f r R) d)
    (sub : S ⊆ strip f r R ∩ line f)
    (sing : ∀ y ∈ S, ¬ Function.Bijective (fderiv ℝ (field p q) y)) :
    S.encard ≤ ↑(4*(6*d+1) : ℕ) := by
  apply spatial h pay sub
  intro y hy
  by_contra ne
  have on := (sub hy).2
  have ok := (regular f (mem_image_of_mem _ on)).mpr ne
  rw [recover f on] at ok
  exact sing y hy ok

theorem lifts (h : Complete f r R) (pay : Paid (rate f) (patch f r R) d)
    (sub : S ⊆ strip f r R) (level : ∀ y ∈ S, field p q y = t • dir f.a) :
    S.encard ≤ ↑(4*(6*d+2) : ℕ) := by
  have inc : S ⊆ strip f r R ∩ line f :=
    fun y hy => ⟨sub hy,h _ (sub hy),t,(level y hy).symm⟩
  apply (encard_le_encard_of_injOn (mapsTo_image (axial f) S)
    ((unique f).mono (inc.trans inter_subset_right))).trans
  apply RayPruneSectionRolle.all h pay (image_mono inc) (t := t)
  rintro _ ⟨y,hy,rfl⟩
  exact ((correspondence f t).1 ⟨h _ (sub hy),level y hy⟩).2

theorem equilibria (h : Complete f r R) (pay : Paid (height f) (patch f r R) d)
    (sub : S ⊆ strip f r R) (zero : ∀ y ∈ S, field p q y = 0) :
    S.encard ≤ ↑(4*(6*d+1) : ℕ) := by
  have inc : S ⊆ strip f r R ∩ line f :=
    fun y hy => ⟨sub hy,h _ (sub hy),0,by simp [zero y hy]⟩
  apply spatial h pay inc
  intro y hy
  rw [height,recover f (inc hy).2,zero y hy]
  rfl

def Comparison (f : Frame p q) (r R : ℝ) (d : ℕ) :=
  Complete f r R ∧ (Paid (height f) (patch f r R) d ∨ Paid (rate f) (patch f r R) d)

theorem bound (h : Comparison f r R d) (sub : S ⊆ strip f r R)
    (zero : ∀ y ∈ S, field p q y = 0) : S.encard ≤ ↑(4*(6*d+2) : ℕ) := by
  rcases h with ⟨full,pay|pay⟩
  · exact (equilibria full pay sub zero).trans (ENat.coe_le_coe.mpr (by omega))
  exact lifts full pay sub (t := 0) fun y hy => (zero y hy).trans (zero_smul _ _).symm

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPayment
