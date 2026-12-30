import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakAllowance
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakOverflow
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakUse

/-! # Make a new column while retaining the old loss and window thresholds

Before the bearing is chosen remove expensive rows. Reject bearings
on which too many of the original rows get into the weak set. After
selecting a bearing, remove precisely the remaining affected rows.
The two losses and the original restrictions share one allowance.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPick

open Electrostatics RaySurface RaySignedPlan JointPicking JointAvoid JointScreen JointBitBudget
open JointWeakFloor JointWeakEntry JointWeakUse JointWeakOverflow JointWeakAllowance
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n l b L : ℕ} [NeZero n] {C D τ : ℝ}
  {p : Fin n → Space} {q : Fin n → ℝ} {π : ι → Plan n l} {M : Menu n}
  {T U V : Finset Space} {W : Set Space} {Y B : Set Plane} {a : Plane} {g : Space → Space}

def Ready (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (L : ℕ)
    (M : Menu n) (a : Plane) (x : Space) :=
  x ∉ JointWeak.weak p q τ (cut L) ∧ JointWeakDebit.safe p q τ (cut L) L x ∧
    a ∉ exposed p q τ (cut L) x ∧ Protected p q τ (cut L) M a x

theorem pick (hc : RayFoldPhysical.Constants C b) (hd : RayClusterModel.Constants D)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (net : (∑ i, q i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate p q x) (π : ι → Plan n l)
    (hn : 2 ≤ n) (hl : 0 < L) (floor : Floor p q τ) (models : Valid p q (cut L) M)
    (personal : JointWeakRate.Affordable n L) (pay : funded n L b (Fintype.card ι))
    (large : Large L Y) (prev : B.Countable) (seen : W.Countable) :
    ∃ a ∈ Y, a ∉ B ∧ Fresh p q a W ∧ ∃ V ⊆ T, ∃ g, T.card ≤ loss n L + V.card ∧
      Column p q π L b D a V g ∧ ∀ x ∈ V, Ready p q τ L M a x := by
  let Z := JointWeakDebit.keep p q τ (cut L) L T
  obtain ⟨zt,before,cheap⟩ := JointWeakRate.retain hn floor personal reg
  let G := JointAlong.region p q π L b D
  let E := exposed p q τ (cut L)
  let P := fun a => JointPermit.Permit p q G (cut L) (quota L) a ∧
    (affected E T a).card ≤ quota L
  have area : 2^L * volume {a ∈ RayBudget.square | ¬P a} ≤ 1 := by
    apply JointWeakAllowance.union hl _ pay (JointAlong.bound hc hd hp hq net π L (quota L))
      (price hn floor (cut L) (quota L) reg)
    rintro a ⟨ha,h⟩
    exact or_iff_not_imp_right.mpr fun few => ⟨ha,fun good => h ⟨good,le_of_not_gt few⟩⟩
  obtain ⟨a,ha,new,⟨ok,few⟩,fresh⟩ :=
    JointAvoid.room large.1 large.2 area (avoid hp hq seen) prev
  obtain ⟨U,uz,g,len,h,miss,quiet,stable⟩ :=
    JointWindowRows.place hq ok (T := Z) (fun _ hx => reg _ (zt hx))
      (JointWeakAllowance.room hl pay)
  have col : Column p q π L b D a U g :=
    ⟨h,fun x hx => severe (h.legal _ hx) (fun e => miss x hx (Or.inl e)),large.1 ha,quiet,
      fun x hx e => miss x hx (Or.inr e),stable⟩
  obtain ⟨V,vu,last,clear⟩ := trim E (uz.trans zt) few
  refine ⟨a,ha,new,fresh,V,vu.trans (uz.trans zt),g,?_,JointPicking.keep col vu,?_⟩
  · change T.card ≤ 2^(5*L) + Z.card at before
    have := small hl
    rw [loss,← twice hl]
    omega
  · intro x hx
    have t := cheap x (uz (vu hx))
    exact ⟨t.1,t.2,clear x hx,protect hp hq floor.pos models col.inside (clear x hx)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPick
