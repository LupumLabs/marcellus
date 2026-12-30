import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelNetwork

/-! # Arbitrarily fine common cells for an arbitrary physical incidence table

The precision and field threshold are fixed before constructing the
array. One neighborhood protects the entire incidence table, all
observation points, all tested labels and any further open condition
true of the split reference. No maximality of the old or new array is
asserted. An arbitrary rate of increase of the precision is allowed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelCommon

open Electrostatics Challenge Set Filter Topology CancelSplit CancelTable CancelRegion CancelNetwork

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open StableTable StableTip

variable {n B : ℕ} {A : P n} {R E : Type*} [Finite R] [Finite E]
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n} {τ : ℝ}

/-- A single connected open region simultaneously meets every required observation. -/
def Shared [NeZero n] (τ : ℝ) (B : ℕ) (A : P n) (x : R → Space) (y : E → Tip) :=
  ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧ Covers U A x y ∧ U ⊆ region τ B A

structure Joint [NeZero n] (τ : ℝ) (B : ℕ) (A : P n) (x : R → Space)
    (i : E → Fin n) (y : E → Tip) (L : R → E → Prop) : Prop where
  data : Prepared.Data A.1 A.2
  position : GeneralPosition A.1
  chamber : Chamber.AllGood (Height.parameters A.1 A.2)
  table : Table A x i y L
  shared : Shared τ B A x y

def Retain [NeZero n] (τ : ℝ) (B : ℕ) (A : P n) (x : R → Space) (i : E → Fin n)
    (y : E → Tip) (L : R → E → Prop) : Prop :=
  ∀ test : P n → (R → Space) → (E → Tip) → Prop,
    (∀ᶠ a : P n × (R → Space) × (E → Tip) in 𝓝 (A,x,y), test a.1 a.2.1 a.2.2) →
    ∃ᶠ C in 𝓝 A, ∃ u v, Joint τ B C u i v L ∧ test C u v

theorem keep [NeZero n] (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) (hn : 4 ≤ n)
    {U : Set Space} (op : IsOpen U) (con : IsPreconnected U)
    (mem : Covers U A x y) (inside : ∀ᶠ C in 𝓝 A, U ⊆ region τ B C) :
    Retain τ B A x i y L := by
  intro test stable
  have pass := (open_test op mem).and ((continuousAt_fst.eventually inside).and stable)
  have move := dense h used hn
    (test := fun C u v => Covers U C u v ∧ U ⊆ region τ B C ∧ test C u v) pass
  apply move.mono
  rintro C ⟨data,gp,ch,u,v,t,cov,reg,ok⟩
  exact ⟨u,v,⟨data,gp,ch,t,U,op,con,cov,reg⟩,ok⟩

theorem one (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) (hn : 3 ≤ n)
    (spare : ∀ e, i e ≠ j) (B : ℕ) (pos : 0 < τ) :
    ∀ᶠ s in atTop, Retain τ B (add A j s) x (up i) y L := by
  filter_upwards [network h j B pos] with s hs
  obtain ⟨U,op,con,mem,inside⟩ := hs
  exact keep (lift h fun e => .inl (spare e)) used (by omega) op con mem inside

theorem two (h : Table A x i y L) (used : ∀ e, ∃ r, L r e) (hn : 2 ≤ n)
    (j : Fin n) (B : ℕ) (pos : 0 < τ) :
    ∀ᶠ s in atTop, Retain τ B (add (add A j 0) 0 s) x (up (up i)) y L :=
  one (CancelTable.spare h j).1 used (by omega) (CancelTable.spare h j).2 B pos

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelCommon
