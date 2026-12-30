import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExtend
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCharge

/-! # A family in general position for every prescribed degree

At each step remove common zero sets determined by all subsets of
the earlier finite pool and base observations, whenever their bearing
images are null. The procedure chooses the next ray before knowing
which points, tests, or degrees will be used in the final count.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAdaptive

open Electrostatics RaySurface JointScreen JointRows JointPicking JointAvoid RaySignedPlan
open Set MeasureTheory JointColumns
open JointSpan JointCharge

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {κ ι : Type} {n l b L : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : κ → ι → Plan n l}
  {I : Finset κ} {T U V : Finset Space} {W : Set Space} {Y : κ → Set Plane}
  {a : κ → Plane} {g : κ → Space → Space}

variable {F : ℕ → Tests} {B : Finset Space}

omit [NeZero n] in
theorem smaller (p : Fin n → Space) (q : Fin n → ℝ) (F : ℕ → Tests)
    (B : Finset Space) (I : Finset κ) (g : κ → Space → Space) (sub : V ⊆ U) :
    ban p q F (pool B I V g) ⊆ ban p q F (pool B I U g) := by
  have inc : pool B I V g ⊆ pool B I U g := by
    apply Finset.union_subset_union (Finset.Subset.refl _)
    intro y hy
    obtain ⟨j,hj,mem⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.image_subset_image sub mem⟩
  intro y hy
  obtain ⟨d,h⟩ := mem_iUnion.mp hy
  obtain ⟨S,h⟩ := mem_iUnion.mp h
  obtain ⟨null,hit⟩ := mem_iUnion.mp h
  have s := Finset.mem_powerset.mpr ((Finset.mem_powerset.mp S.property).trans inc)
  exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨⟨S.val,s⟩,mem_iUnion.mpr ⟨null,hit⟩⟩⟩

variable [Countable κ] [Fintype ι]

theorem batch (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (π : κ → ι → Plan n l)
    (pay : JointAlong.price n L b (Fintype.card ι) ≤ 2^(5*L))
    (large : ∀ j, Large L (Y j)) (seen : W.Countable) (I : Finset κ)
    (B : Finset Space) (fd : ∀ d, FiniteDimensional ℝ (F d)) :
    ∃ U ⊆ T, ∃ a g, T.card ≤ I.card * loss n L + U.card ∧
      Bundle p q π L b D W Y I U a g ∧ Charged p q F B I U g := by
  apply JointExtend.strengthen hc hd hp hq net reg π pay large seen I
    (fun I U _ g => Charged p q F B I U g) (JointCharge.empty p q F B T _)
  intro I U a g _ h j _
  refine ⟨_,negligible p q F (pool B I U g),?_⟩
  intro V inc c f col clear
  refine JointCharge.extend fd (JointCharge.restrict h inc) ?_
  intro y hy miss
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact clear _ (col.actual.legal x hx) (col.actual.angle x hx)
    (smaller p q F B I g inc miss)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAdaptive
