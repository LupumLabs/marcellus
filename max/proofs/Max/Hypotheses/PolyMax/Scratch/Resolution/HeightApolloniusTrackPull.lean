import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackOrdinary
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackDet
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRank

/-! # The augmented spatial derivative at an actual ordinary event

The intrinsic fold theorem uses displacements scaled by the minimal
source distance. Pull a joint null vector from physical coordinates to
that chart. The geometric derivative statement uses the actual radii,
independently of any interpolation identities later imposed on rows.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackPull

open SignSpread HeightApolloniusTrackDet HeightApolloniusTrackOrdinary
open SignSpread.ArcWitness HeightApolloniusTrackGram HeightApolloniusSubstitute
open HeightApolloniusTrackRadius

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space}

theorem pull [NeZero n] (p : Fin n → Space) {f : Space → ℝ}
    {L : Space →L[ℝ] ℝ} (h : HasFDerivAt f L x) (hv : L v = 0) :
    fderiv ℝ (f ∘ FoldScale.point p x) 0 v = 0 := by
  have at0 : HasFDerivAt f L (FoldScale.point p x 0) := by rw [FoldNull.base]; exact h
  rw [(at0.comp 0 (FoldNull.diff p x)).fderiv,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,ContinuousLinearMap.id_apply,map_smul,hv,smul_zero]

theorem joint (live : q i ≠ 0) (ord : Ordinary p q i x) :
    Regular (tests p q i) x := by
  letI : NeZero n := ⟨i.pos.ne'⟩
  obtain ⟨van,ok⟩ := facts ord
  intro v all
  refine FoldInjective.injective live van ok ⟨?_,?_⟩
  · intro u
    obtain ⟨_,h,hv⟩ := all (some u)
    exact pull p h hv
  obtain ⟨_,h,hv⟩ := all none
  exact pull p h hv

variable {B J : Type*} [Fintype B] [Fintype J] {r : B → Space}
  {z : J → Space} {C : Fin n → J → ℝ} {e : ℕ}

theorem sample (paid : Paid p r z C e) (nz : ∀ k w, C k w ≠ 0)
    (inj : Function.Injective z) (ord : ∀ w, Ordinary p q i (z w)) :
    Fintype.card J ≤ 2^Fintype.card B * (3*cost n+n*e+1)^3 := by
  have hit := fun w => rebase (ord w)
  have null := fun w => (facts (hit w)).1
  have off := fun w => (null w).1
  have root (w) (j) : tests p (shift q i) i j (z w) = 0 := by
    cases j with
    | some u => exact (null w).2.1 u
    | none => exact (null w).2.2
  have ok (w) : cube (full p z (z w)) w ≠ 0 := by
    have pos := (positive (off w) off w).ne'
    exact mul_ne_zero (mul_ne_zero pos pos) pos
  have bound := HeightApolloniusTrackRank.sample (M := fun w => cube (full p z (z w)))
    paid nz inj root (fun w => joint (active q i) (hit w)) ok
    (fun w => four (off w) off (shift q i) i)
  rwa [Fintype.card_fin] at bound

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackPull
