import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularStart
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegions

/-! # Price a mixed component from a single regular observation

The observation can be either starting root or any interior
equilibrium on the same true component, even beyond several turns.
No condition on any fold is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularPrice

open Electrostatics JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteGeneric
open JointWeakDeleteSpine JointMixedRegions JointMixedMinority JointMixedLocus
open JointMixedComponent JointMixedRegularTest Set
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {C : Block} {T : Finset Space}

def Exposed (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (m : ℕ) (C : Block) :=
  ∃ w ∈ C, Clear p (load q (merge q i j) w.1) w.2 m

def exposed (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (m : ℕ) (T : Finset Space) :=
  (mixed p q i j T).filter (Exposed p q i j m)

theorem observation (r : Ready p q) (d : Directed q i j) (hc : C ∈ exposed p q i j m T) :
    ∃ w ∈ C, w ∈ visible p q (merge q i j) (m+1) := by
  obtain ⟨mix,⟨t,y⟩,hw,clear⟩ := Finset.mem_filter.mp hc
  obtain ⟨x,_,z,_,l,rfl⟩ := (member r d).mp mix
  obtain ⟨last,root⟩ := (exhausted r d l.1 (distinct l) ((link r d).mp l).2.2.2).2 _ hw
  have ht : 0 ≤ t := (connectedComponentIn_subset _ _ hw).1.1
  rcases ht.eq_or_lt with e|before
  · subst t
    have h : Clear p q y m := by simpa [load] using clear
    rw [component,connectedComponentIn_eq hw]
    exact JointMixedRegularStart.initial (r.prepared.initial _ (zero hw)) ⟨i,r.prepared.active i⟩ h _
  refine ⟨_,hw,⟨before,last⟩,root,le_trans ?_ clear⟩
  exact mul_le_mul_of_nonneg_right (JointMixedRegularStart.relax m).le
    (pow_nonneg (Conditioned.slope_pos (active (r.prepared.active i) d.ne _
      ⟨before,last⟩) root.1).le _)

theorem count :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n},
      Ready p q → Directed q i j → ∀ m : ℕ, ∀ T : Finset Space,
      (exposed p q i j m T).card ≤ K*n*(m+1)^3 := by
  obtain ⟨K,pay⟩ := JointMixedRegularDetector.separated
  refine ⟨K*2^3,?_⟩
  intro n _ p q i j r d m T
  let Q := merge q i j
  let F := exposed p q i j m T
  have live := active (r.prepared.active i) d.ne
  choose w hw vis using fun C : F => observation r d C.property
  have fam (C : F) : C.val ∈ family p q i j T :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp C.property).1).1
  have wi : Function.Injective w := by
    intro C D e
    exact Subtype.ext (shared (fam C) (fam D) (hw C) (e.symm ▸ hw D))
  have same (C D : F) (h : w D ∈ connectedComponentIn (channel p q Q (m+1)) (w C)) :
      w D ∈ C.val := by
    obtain ⟨x,_,_,_,l,eq⟩ := (member r d).mp (Finset.mem_filter.mp C.property).1
    rw [eq]
    exact JointMixedRegularLift.separator live (complete r d l.1).1 (vis C)
      (show w C ∈ component p q i j x from eq ▸ hw C) (vis D) h
  let U := Finset.univ.image w
  have size : U.card = F.card := by
    rw [show U = Finset.univ.image w from rfl,Finset.card_image_of_injective _ wi,
      Finset.card_univ,Fintype.card_coe]
  have mem : ∀ z ∈ U, z ∈ visible p q Q (m+1) := by
    intro z hz
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hz
    exact vis C
  have sep : InjOn (connectedComponentIn (channel p q Q (m+1))) (U : Set (ℝ × Space)) := by
    intro x hx y hy eq
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hy
    have h : w D ∈ connectedComponentIn (channel p q Q (m+1)) (w C) := by
      rw [eq]
      exact mem_connectedComponentIn (JointMixedRegularTest.inside live (vis D))
    exact congrArg w (Subtype.ext (shared (fam C) (fam D) (same C D h) (hw D)))
  calc
    F.card ≤ K*n*(m+1+1)^3 := size.ge.trans (pay (aligned d) live _ U mem sep)
    _ ≤ K*n*(2*(m+1))^3 := by gcongr; omega
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularPrice
