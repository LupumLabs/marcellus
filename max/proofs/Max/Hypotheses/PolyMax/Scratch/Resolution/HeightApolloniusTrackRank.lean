import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackGram

/-! # Rank bound for a regular overdetermined system

The anchor derivative acts on the spatial variables before radius
substitution. No derivative of a short rational law is used. A
single sample denominator per site suffices after the determinant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRank

open HeightApolloniusTrack HeightApolloniusSpace HeightApolloniusSubstitute
open HeightApolloniusTrackGram

set_option autoImplicit false
noncomputable section

variable {I J T B : Type*} [Fintype I] [Fintype J] [Fintype T] [Fintype B]
  {p : T → Space} {x : J → Space} {r : B → Space} {M : J → J → ℝ} {d e : ℕ}
  {C : T → J → ℝ} {F : I → Space → ℝ}

theorem sample (paid : Paid p r x C e) (nz : ∀ i z, C i z ≠ 0)
    (inj : Function.Injective x) (root : ∀ z i, F i (x z) = 0)
    (reg : ∀ z, Regular F (x z)) (ok : ∀ w, M w w ≠ 0)
    (test : ∀ w i, Track p x (x w) (M w) d (F i)) :
    Fintype.card J ≤ 2^Fintype.card B * (3*d+Fintype.card T*e+1)^3 := by
  classical
  choose L sec der small using fun w i => (test w i).forms
  let H (w z : J) (i : I) := L w i z
  let K := Matrix.of fun z w => (M w z • gram (H w w) (H w z)).det
  refine HeightApolloniusSheetCount.rank (M := K) paid nz ?_ ?_ ?_
  · intro w
    exact low (M := M w) (H := H w) (H w w) (small w)
  · intro w
    change (M w w • gram (H w w) (H w w)).det ≠ 0
    rw [Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ (ok w)) (live ?_)
    exact fun v hv => reg w v fun i => ⟨_,der w i w rfl,hv i⟩
  intro z w diff
  have kill (i) : H w z i (x z - x w) = 0 := by
    rw [show H w z i = L w i z from rfl,sec,root,root,sub_self]
  have null := dead (H w w) (H w z) (sub_ne_zero.mpr (inj.ne diff)) kill
  change (M w z • gram (H w w) (H w z)).det = 0
  rw [Matrix.det_smul,null,mul_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRank
