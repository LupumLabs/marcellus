import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointColumns
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNull

/-! # Adaptive selection with an additional invariant

The new null set can depend on all previous measurements. Its only
cost is to remove a set of bearings of outer area zero from the
current window. The loss of original rows stays exactly the same.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExtend

open Electrostatics RaySurface JointScreen JointRows JointPicking JointAvoid RaySignedPlan
open Set MeasureTheory JointColumns JointNull

set_option autoImplicit false
noncomputable section

open scoped ENNReal Classical

variable {κ ι : Type} {n l b L : ℕ} [NeZero n] {C D : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : κ → ι → Plan n l}
  {I : Finset κ} {T U V : Finset Space} {W : Set Space} {Y : κ → Set Plane}
  {a : κ → Plane} {g : κ → Space → Space}

variable [Countable κ] [Fintype ι]

theorem strengthen (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (π : κ → ι → Plan n l)
    (pay : JointAlong.price n L b (Fintype.card ι) ≤ 2^(5*L))
    (large : ∀ j, Large L (Y j)) (seen : W.Countable) (I : Finset κ)
    (R : Finset κ → Finset Space → (κ → Plane) → (κ → Space → Space) → Prop)
    (start : R ∅ T (fun _ => 0) (fun _ _ => 0))
    (extend : ∀ I U a g, U ⊆ T → R I U a g → ∀ j ∉ I,
      ∃ N, JointCurve.Absent p q N ∧ ∀ V ⊆ U, ∀ c f,
        Column p q (π j) L b D c V f → Clear p q N c →
        R (insert j I) V (Function.update a j c) (Function.update g j f)) :
    ∃ U ⊆ T, ∃ a g, T.card ≤ I.card * loss n L + U.card ∧
      Bundle p q π L b D W Y I U a g ∧ R I U a g := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨T,Finset.Subset.refl _,fun _ => 0,fun _ _ => 0,by simp,?_,start⟩
    constructor <;> simp
  | @insert j I new ih =>
    obtain ⟨U,sub,a,g,len,h,old⟩ := ih
    obtain ⟨N,null,keep⟩ := extend I U a g sub old j new
    let w (e : κ × U × Fin n) := g e.1 e.2.1 - p e.2.2
    obtain ⟨c,place,avoid,fresh,V,inc,f,size,col⟩ := pick hc hd hp hq net
      (T := U) (fun _ hx => reg _ (sub hx)) (π j) pay (retain (large j) null)
      (countable_range a) (seen.union (countable_range w))
    have ok : Fresh p q c W :=
      fun x hx eq i u hu => fresh x hx eq i u (Or.inl hu)
    have sep (k) (_hk : k ∈ I) : c ≠ a k ∧ Apart p V f (g k) := by
      refine ⟨fun eq => avoid ⟨k,eq.symm⟩,?_⟩
      intro x hx y hy i r t _
      have side : g k y - p r ∈ W ∪ range w :=
        Or.inr ⟨(k,⟨y,inc hy⟩,r),rfl⟩
      exact fresh _ (col.actual.legal x hx) (col.actual.angle x hx) i _ side t
    refine ⟨V,inc.trans sub,_,_,?_,(h.restrict inc).insert new place.1 ok col sep,
      keep V inc c f col place.2⟩
    rw [Finset.card_insert_of_notMem new,Nat.succ_mul]
    omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExtend
