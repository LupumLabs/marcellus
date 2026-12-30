import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakKeep

/-! # One bearing for the old component and the new comparison

Retain the same named starts, height quantifiers and earlier exclusions.
Both personal fees use the size of the chosen subset. We can use the
actual remaining window after the first fee, or the sufficient test
charging both fees against its original area.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakCommon

open Electrostatics RaySurface JointWeak JointWeakFloor JointWeakEntry JointWeakRate
open JointWeakDebit JointWeakUse JointBitBudget JointExponent JointColumns JointPacking
open SignSpread SignSpread.DeleteWitness SignSpread.ArcJoint JointCompanions
open JointPathCell JointPicking JointRows RaySignedPlan Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d b L l : ℕ} [NeZero n] {A : Table n} {τ D : ℝ} {M : Menu n}
  {ι : Type} {π : ι → Plan n l} {w : Plane} {g : Space → Space}
  {U V : Finset Space} {Y B C : Set Plane} {P : Plane → Prop}

theorem room (cost : 2^L * volume C ≤ (V.card : ℝ≥0∞))
    (free : 2 * (V.card : ℝ≥0∞) < 2^L * volume (Y \ B)) :
    (V.card : ℝ≥0∞) < 2^L * volume (Y \ (B ∪ C)) := by
  by_contra! deny
  have inc : Y \ B ⊆ (Y \ (B ∪ C)) ∪ C := by
    intro a ha
    by_cases h : a ∈ C
    · exact Or.inr h
    exact Or.inl ⟨ha.1,not_or.mpr ⟨ha.2,h⟩⟩
  apply free.not_ge
  apply (mul_le_mul_right ((measure_mono inc).trans (measure_union_le _ _)) _).trans
  rw [mul_add,two_mul]
  exact add_le_add deny cost

def Together (A : Table n) (τ : ℝ) (L : ℕ) (M : Menu n) (V : Finset Space) (a : Plane) :=
  (∀ x ∈ V, Protected A.p A.q τ (cut L) M a x) ∧
  (∀ z ∈ A.T, ∀ x ∈ V, confined A L z x a) ∧
  ∃ W ⊆ V, ∃ f, V.card ≤ n + W.card ∧ Placement A.p A.q a W f ∧
    (∀ x ∈ W, (∃ k, Checked A.p A.q τ (cut L) M k (f x)) ∧
      ∀ z ∈ A.T, f x ∈ basin A L z) ∧
    V.card ≤ n + 2 * (W.image f).card

theorem later (hard : Hard A d) (hl : 4 ≤ bits n d)
    (tp : 0 < τ) (models : Valid A.p A.q (cut (bits n d)) M)
    (sub : U ⊆ A.T) (col : Column A.p A.q π (bits n d) b D w U g)
    (take : V ⊆ JointWeakKeep.saved A τ (bits n d) U) :
    ∃ C : Set Plane, IsOpen C ∧ 2^(bits n d) * volume C ≤ (V.card : ℝ≥0∞) ∧
      ∀ Y ⊆ RayBudget.square, ∀ B : Set Plane,
        (V.card : ℝ≥0∞) < 2^(bits n d) * volume (Y \ (B ∪ C)) →
        ∀ P : Plane → Prop, (∀ᵐ a ∂volume, P a) →
          ∃ a ∈ Y \ (B ∪ C), P a ∧ Together A τ (bits n d) M V a := by
  have keep := fun x (hx : x ∈ V) => Finset.mem_filter.mp (take hx)
  have incl : V ⊆ U := fun x hx => (Finset.mem_filter.mp (keep x hx).1).1
  obtain ⟨C,op,fee,stay⟩ := JointPathCell.later hard hl sub col incl
  refine ⟨C,op,fee,?_⟩
  intro Y inside B free P ae
  obtain ⟨a,ha,prop,all,W,ws,f,len,h,valid,cap⟩ :=
    JointWeakWindow.choose hard.1.inj hard.1.active
      (fun x hx => (hard.2.2.2.2.2.2.2 x (sub (incl hx))).1) tp models
      (fun x hx => (keep x hx).2) (Finset.Subset.refl V) inside free ae
  have same := stay a (inside ha.1) fun hc => ha.2 (Or.inr hc)
  refine ⟨a,ha,prop,all,same,W,ws,f,len,h,?_,cap⟩
  intro x hx
  have e := h.legal x hx
  exact ⟨valid x hx,fun z hz => same z hz x (ws hx) _ e.2 (h.angle x hx) _ _
    (h.reached x hx) e.1.1⟩

theorem choose (hard : Hard A d) (hl : 4 ≤ bits n d)
    (tp : 0 < τ) (models : Valid A.p A.q (cut (bits n d)) M)
    (sub : U ⊆ A.T) (col : Column A.p A.q π (bits n d) b D w U g)
    (take : V ⊆ JointWeakKeep.saved A τ (bits n d) U) (inside : Y ⊆ RayBudget.square)
    (free : 2 * (V.card : ℝ≥0∞) < 2^(bits n d) * volume (Y \ B))
    (ae : ∀ᵐ a ∂volume, P a) : ∃ a ∈ Y \ B, P a ∧ Together A τ (bits n d) M V a := by
  obtain ⟨C,_,fee,works⟩ := later hard hl tp models sub col take
  obtain ⟨a,ha,h⟩ := works Y inside B (room fee free) P ae
  exact ⟨a,⟨ha.1,fun hb => ha.2 (Or.inl hb)⟩,h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakCommon
