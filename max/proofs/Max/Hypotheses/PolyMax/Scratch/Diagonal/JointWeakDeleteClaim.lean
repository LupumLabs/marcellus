import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCount

/-! # A geometric test for the same deleted array

Assign a perturbed regular root only to a *strictly* closest old
equilibrium. A root with a tie is never counted. The strength and
the gain needed to certify such a claim may depend on the old root.
The full test itself has no derivative hypothesis at old positions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClaim

open Electrostatics Conditioned Resolution.SplitScale Challenge Finset
open JointWeakDeleteCount JointWeakDeleteGain JointWeakDeleteError

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y : Space} {T : Finset Space}

def Owns (p : Fin n → Space) (q : Fin n → ℝ) (x y : Space) :=
  ∀ z, Equilibrium p q z → z ≠ x → dist x y < dist z y

def Claimed (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  ∃ y, Nondegenerate p Q y ∧ Owns p q x y

theorem unique {z : Space} (hx : Equilibrium p q x) (hz : Equilibrium p q z)
    (a : Owns p q x y) (b : Owns p q z y) : x = z := by
  by_contra ne
  exact (a z hz (Ne.symm ne)).not_ge (b x hx ne).le

theorem label (ok : ∀ x ∈ T, Equilibrium p q x ∧ Claimed p q Q x) :
    ∃ f : T → Space, Function.Injective f ∧
      ∀ i, Nondegenerate p Q (f i) ∧ Owns p q i.val (f i) := by
  choose f reg claim using fun i : T => (ok _ i.property).2
  refine ⟨f,?_,fun i => ⟨reg i,claim i⟩⟩
  intro i j eq
  apply Subtype.ext
  exact unique (ok _ i.property).1 (ok _ j.property).1 (claim i) (by rw [eq]; exact claim j)

theorem count (hn : 2 ≤ n) (zero : ∃ i, Q i = 0)
    (ok : ∀ x ∈ T, Equilibrium p q x ∧ Claimed p q Q x) :
    T.card ≤ maxCount (n-1) := by
  obtain ⟨_,inj,live⟩ := label ok
  simpa only [Fintype.card_coe] using deleted hn zero inj (fun i => (live i).1)

variable [NeZero n] {L : ℕ} {δ : ℝ}

theorem inside (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (close : dist x y ≤ reach p x L) : Owns p q x y := by
  intro z rz ne
  by_contra! bad
  apply ne
  apply (same active root gain _ rz.2).symm
  linarith only [dist_triangle_right x z y,bad,close]

theorem certified (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (dp : 0 < δ) (safe : Safe L δ) (err : Error p q Q x δ) :
    Claimed p q Q x := by
  obtain ⟨y,near,hy⟩ := persist active root gain dp safe err
  exact ⟨y,hy,inside active root gain near.le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClaim
