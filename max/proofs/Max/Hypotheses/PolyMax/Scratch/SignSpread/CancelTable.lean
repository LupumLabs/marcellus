import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelFold

/-! # One spare label or two new labels

A table can use any subset of labels. With a spectator only one more
site is needed. If every label is in use we first insert a zero-strength
duplicate, retaining all old labels. The table is physically exact
at this step, with a coincident pair still to be separated.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTable

open Electrostatics Challenge Record EndMap StableTip StableTable CancelSplit

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {R E : Type*}
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n} {s : ℝ}

def up (i : E → Fin n) (e : E) := (i e).succ

theorem lift (h : Table A x i y L) (ok : ∀ e, Allowed (i e) j s) :
    Table (add A j s) x (up i) y L :=
  ⟨fun r => Record.regular (h.regular r) j s,
    fun e => CancelFold.preserve (ok e) (h.events e),
    fun r e a => arrive (ok e) (h.links r e a)⟩

theorem spare (h : Table A x i y L) (j : Fin n) :
    Table (add A j 0) x (up i) y L ∧ ∀ e, up i e ≠ 0 :=
  ⟨lift h (fun _ => .inr rfl),fun _ => Fin.succ_ne_zero _⟩

theorem all (h : Table A x i y L) (j : Fin n) (s : ℝ) :
    Table (add (add A j 0) 0 s) x (up (up i)) y L :=
  lift (spare h j).1 fun e => .inl ((spare h j).2 e)

theorem off (h : Table A x i y L) (e : E) : ∀ j, (y e).2.1 ≠ A.1 j := by
  have near := (h.events e).2.2.1.root.1
  rwa [Prepared.path] at near

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTable
