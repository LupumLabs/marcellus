import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelCost
import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelProfile

/-! # All three tests at the same physical endpoints

An arbitrary finite incidence table is copied into an array with
at most two more sites. Once the radial resolution can detect all
the original angles, every larger finite depth is possible. One
spectator dominates both absolute source tests, all allowed spheres
are crossed, and all events still receive their original starts.
The construction need not preserve maximality.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTransfer

open Electrostatics Challenge Filter Topology CancelCommon CancelTable CancelSplit

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open StableTip StableTable CancelProfile FoldPrice FoldModes

variable {n K B : ℕ} {A : P n} {R E : Type*}
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n} {τ : ℝ}

structure Severe [NeZero n] (τ : ℝ) (B K : ℕ) (A : P n) (x : R → Space)
    (i : E → Fin n) (y : E → Tip) (L : R → E → Prop) : Prop where
  joint : Joint τ B A x i y L
  strict : Strict K K 0 A i y
  bits : ∀ e, K < cost A.1 A.2 (i e) (y e).2.1 ∧ Weak A.1 A.2 (i e) (y e).2.1 K
  tests : ∀ e, ¬Failed A.1 A.2 (i e) K (y e).2.1 0 ∧
    Failed A.1 A.2 (i e) K (y e).2.1 1 ∧ Failed A.1 A.2 (i e) K (y e).2.1 2

def Realize [NeZero n] (τ : ℝ) (B K : ℕ) (A : P n) (x : R → Space) (i : E → Fin n)
    (y : E → Tip) (L : R → E → Prop) : Prop :=
  ∀ test : P n → (R → Space) → (E → Tip) → Prop,
    (∀ᶠ a : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y), test a.1 a.2.1 a.2.2) →
    ∃ᶠ C in 𝓝 A, ∃ u v, Severe τ B K C u i v L ∧ test C u v

variable [Finite R] [Finite E]

theorem one (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) (hn : 3 ≤ n)
    (spare : ∀ e, i e ≠ j) (pos : 0 < τ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ B in atTop, ∀ᶠ s in atTop,
      Realize τ B K (add A j s) x (up i) y L := by
  obtain ⟨D,fee⟩ := CancelCost.large
  filter_upwards [CancelProfile.both h spare] with K pay
  filter_upwards [eventually_ge_atTop (2*K+D)] with B room
  filter_upwards [CancelCommon.one h used hn spare B pos,pay K] with s keep small
  intro test extra
  have table := CancelTable.lift (s := s) h fun e => .inl (spare e)
  have ok := (CancelProfile.stable table small).and extra
  apply (keep (fun C u v => Strict K K 0 C (up i) v ∧ test C u v) ok).mono
  rintro C ⟨u,v,joint,strict,t⟩
  refine ⟨u,v,⟨joint,strict,fee joint room,profile joint.table strict ?_⟩,t⟩
  exact fun e => (Fin.succ_ne_zero (i e)).symm

theorem two (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) (hn : 2 ≤ n)
    (j : Fin n) (pos : 0 < τ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ B in atTop, ∀ᶠ s in atTop,
      Realize τ B K (add (add A j 0) 0 s) x (up (up i)) y L :=
  one (CancelTable.spare h j).1 used (by omega) (CancelTable.spare h j).2 pos

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTransfer
