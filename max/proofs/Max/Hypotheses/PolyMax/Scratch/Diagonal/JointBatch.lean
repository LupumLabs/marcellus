import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExtend

/-! # Several independent bias directions on a single retained population

One new column costs at most n + 2·2^(6L) starts, regardless of how
the columns already chosen intersect. Its transport list and angular
region can differ from theirs. The earlier placements are restricted
in place. The result keeps every observation on the same rows.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatch

open Electrostatics RaySurface JointScreen JointRows JointPicking JointAvoid RaySignedPlan
open Set MeasureTheory JointColumns

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {κ ι : Type} {n l b L : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : κ → ι → Plan n l}
  {I : Finset κ} {T U V : Finset Space} {W : Set Space} {Y : κ → Set Plane}
  {a : κ → Plane} {g : κ → Space → Space}

variable [Countable κ] [Fintype ι]

theorem batch (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (π : κ → ι → Plan n l)
    (pay : JointAlong.price n L b (Fintype.card ι) ≤ 2^(5*L))
    (large : ∀ j, Large L (Y j)) (seen : W.Countable) (I : Finset κ) :
    ∃ U ⊆ T, ∃ a g, T.card ≤ I.card * loss n L + U.card ∧
      Bundle p q π L b D W Y I U a g := by
  have step : JointCurve.Absent p q ∅ := by
    filter_upwards with _ _ _ _
    exact Set.notMem_empty _
  obtain ⟨U,sub,a,g,len,bundle,_⟩ := JointExtend.strengthen hc hd hp hq net reg π pay
    large seen I (fun _ _ _ _ => True) trivial (by
      intro _ _ _ _ _ _ _ _
      exact ⟨∅,step,fun _ _ _ _ _ _ => trivial⟩)
  exact ⟨U,sub,a,g,len,bundle⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatch
