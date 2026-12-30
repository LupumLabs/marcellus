import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyQuiet

/-! # A copy of any incidence table with arbitrarily small jets on every incoming lift

All starts, all folds and every intermediate point belong to one
connected open region. Throughout that region, for each selected
reversal and every time, all spatial derivatives through the chosen
finite order are small on the scale of a single unmoved charge.
Every extra open test true at the split reference may be retained.
The resulting signed array is prepared and in general position.
Its maximizing status is unknown.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyTransfer

open Electrostatics Challenge Set Filter Topology StableTable StableTip CancelSplit CancelTable

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open JourneyQuiet CancelTransfer

variable {n : ℕ} {A : P n} {R E : Type*}
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n} {τ : ℝ}

structure Copy [NeZero n] (τ : ℝ) (B K D : ℕ) (A : P n) (x : R → Space)
    (i : E → Fin n) (y : E → Tip) (L : R → E → Prop) : Prop where
  severe : Severe τ B K A x i y L
  paths : Protected τ B D A x i y L

def Keeps [NeZero n] (τ : ℝ) (B K D : ℕ) (A : P n) (x : R → Space) (i : E → Fin n)
    (y : E → Tip) (L : R → E → Prop) : Prop :=
  ∀ test : P n → (R → Space) → (E → Tip) → Prop,
    (∀ᶠ a : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y), test a.1 a.2.1 a.2.2) →
    ∃ᶠ C in 𝓝 A, ∃ u v, Copy τ B K D C u i v L ∧ test C u v

variable [Finite R] [Finite E]

theorem one (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) (hn : 3 ≤ n)
    (spare : ∀ e, i e ≠ j) (pos : 0 < τ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ B in atTop, ∀ D, ∀ᶠ s in atTop,
      Keeps τ B K D (add A j s) x (up i) y L := by
  filter_upwards [CancelTransfer.one h used hn spare pos] with K kb
  filter_upwards [kb] with B take
  intro D
  filter_upwards [take,eventually_protected h spare pos B D] with s hs keep
  intro test extra
  have pair := keep.and extra
  apply (hs (fun C u v =>
    (Table C u (up i) v L → Protected τ B D C u (up i) v L) ∧ test C u v) pair).mono
  rintro C ⟨u,v,severe,protect,hc⟩
  exact ⟨u,v,⟨severe,protect severe.joint.table⟩,hc⟩

theorem two (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) (hn : 2 ≤ n)
    (j : Fin n) (pos : 0 < τ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ B in atTop, ∀ D, ∀ᶠ s in atTop,
      Keeps τ B K D (add (add A j 0) 0 s) x (up (up i)) y L :=
  one (CancelTable.spare h j).1 used (by omega) (CancelTable.spare h j).2 pos

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyTransfer
