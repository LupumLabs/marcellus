import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPick
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAdaptive

/-! # Select all bearings on one retained family of named starts

The personal exposure of every surviving start is capped before
any further observations. For each chosen direction the start also
avoids the actual exceptional set on that direction. Preserve the
adaptive geometric exclusions on the same reached positions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakBatch

open Electrostatics RaySurface JointPicking JointAvoid RaySignedPlan JointColumns JointNull
open JointSpan JointCharge JointBitBudget JointWeakFloor JointWeakUse JointWeakAllowance
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {κ ι : Type} {n l b L : ℕ} [NeZero n] {C D τ : ℝ} {M : Menu n}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : κ → ι → Plan n l}
  {I : Finset κ} {T U : Finset Space} {W : Set Space} {Y : κ → Set Plane}
  {a : κ → Plane} {g : κ → Space → Space}
  {F : ℕ → Tests} {B : Finset Space}

def Secure (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (L : ℕ)
    (M : Menu n) (I : Finset κ) (U : Finset Space) (a : κ → Plane) :=
  ∀ j ∈ I, ∀ x ∈ U, JointWeakPick.Ready p q τ L M (a j) x

variable [Countable κ] [Fintype ι]

theorem batch (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (π : κ → ι → Plan n l)
    (hn : 2 ≤ n) (hl : 0 < L) (floor : Floor p q τ) (models : Valid p q (cut L) M)
    (personal : JointWeakRate.Affordable n L) (pay : funded n L b (Fintype.card ι))
    (large : ∀ j, Large L (Y j)) (seen : W.Countable) (I : Finset κ)
    (B : Finset Space) (fd : ∀ d, FiniteDimensional ℝ (F d)) :
    ∃ U ⊆ T, ∃ a g, T.card ≤ I.card * loss n L + U.card ∧
      Bundle p q π L b D W Y I U a g ∧ Charged p q F B I U g ∧
      Secure p q τ L M I U a := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨T,Finset.Subset.refl _,fun _ => 0,fun _ _ => 0,by simp,?_,
      JointCharge.empty p q F B T _,by simp [Secure]⟩
    constructor <;> simp
  | @insert j I new ih =>
    obtain ⟨U,sub,a,g,len,h,old,safe⟩ := ih
    let w (e : κ × U × Fin n) := g e.1 e.2.1 - p e.2.2
    have thin := negligible p q F (pool B I U g)
    obtain ⟨c,place,avoid,fresh,V,inc,f,size,col,ready⟩ :=
      JointWeakPick.pick hc hd hp hq net (T := U) (fun _ hx => reg _ (sub hx))
        (π j) hn hl floor models personal pay (retain (large j) thin)
        (countable_range a) (seen.union (countable_range w))
    have ok : Fresh p q c W := fun x hx eq i u hu => fresh x hx eq i u (Or.inl hu)
    have sep (k) (_hk : k ∈ I) : c ≠ a k ∧ Apart p V f (g k) := by
      refine ⟨fun eq => avoid ⟨k,eq.symm⟩,?_⟩
      intro x hx y hy i r t _
      have side : g k y - p r ∈ W ∪ range w :=
        Or.inr ⟨(k,⟨y,inc hy⟩,r),rfl⟩
      exact fresh _ (col.actual.legal x hx) (col.actual.angle x hx) i _ side t
    refine ⟨V,inc.trans sub,_,_,?_,(h.restrict inc).insert new place.1 ok col sep,
      JointCharge.extend fd (JointCharge.restrict old inc) ?_,?_⟩
    · rw [Finset.card_insert_of_notMem new,Nat.succ_mul]
      omega
    · intro y hy miss
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact place.2 _ (col.actual.legal x hx) (col.actual.angle x hx)
        (JointAdaptive.smaller p q F B I g inc miss)
    · intro k hk x hx
      rcases Finset.mem_insert.mp hk with rfl | prev
      · rw [Function.update_self]
        exact ready x hx
      · rw [Function.update_of_ne (show k ≠ j from fun e => new (e ▸ prev))]
        exact safe k prev x (inc hx)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakBatch
