import Max.Hypotheses.PolyMax.Scratch.SignSpread.EndpointJoint

/-! # Which geometric tests fail and on which half of the reversal?

The first three bits record all failures and allow several to occur.
The fourth records whether the demanded charge still has its original
sign. These are properties of the endpoint itself. Each negative test
has a physical unit kernel witness, with derivatives at fixed strength.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldModes

open Electrostatics Challenge Folds FoldSection FoldControl FoldRebase

set_option autoImplicit false
noncomputable section

open EventPhysical EventBarrier EndpointPalette EndMap Resolution.SplitScale
open scoped RealInnerProductSpace Classical

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i : Fin n} {x z : Space} {t : unitInterval}

def Failed (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (K : ℕ) (z : Space)
    (k : Fin 3) : Prop :=
  ∃ v, Critical (height p q i z) z v ∧
    let m := tol K * massAt p (reset q i 0) i z
    let Q := adjusted p q i z
    let g := gap p z
    let D := dist z (p i)
    ![|⟪v,FoldResponse.direction p i z⟫| < tol K,
      g*D*‖fderiv ℝ (field p Q) z‖ < m, g*D^2*|FoldDetRate.cubic p Q z v| < m] k

theorem failure (zero : EventZeros.Vanishing p q i z)
    (h : ¬FoldBackground.Pass p q i K z) : ∃ k, Failed p q i K z k := by
  obtain ⟨v,crit,bad⟩ := FoldBackground.fails zero h
  simp only [FoldBackground.Check,not_and_or,not_le] at bad
  rcases bad with a | b | c
  · exact ⟨0,v,crit,a⟩
  · exact ⟨1,v,crit,b⟩
  exact ⟨2,v,crit,c⟩

def Before (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (z : Space) :=
  0 < q i * adjusted p q i z i

omit [NeZero n] in
theorem before (data : Prepared.Data p q) (a : Ends p q i x t z) :
    Before p q i z ↔ (t : ℝ) < 1/2 := by
  have pos := sq_pos_of_ne_zero (data.active i)
  unfold Before adjusted
  rw [(EventZeros.event.mp a.1).2,Prepared.path]
  simp only [Transport.move,Function.update_self]
  rw [show q i * ((1-2*(t:ℝ))*q i) = (1-2*(t:ℝ))*q i^2 by ring,mul_pos_iff_of_pos_right pos]
  constructor <;> intro h <;> linarith

abbrev Profile := (Fin 3 → Bool) × Bool

def encode : Profile ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by simp [Profile])

def report (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (K : ℕ) (z : Space) :
    Profile := (fun k => decide (Failed p q i K z k),decide (Before p q i z))

def tag (K : ℕ) : Symbol n := fun p q i z => encode (report p q i K z)

theorem decode {w : Fin 16} (data : Prepared.Data p q) (a : Ends p q i x t z)
    (eq : tag K p q i z = w) :
    (∀ k, Failed p q i K z k ↔ (encode.symm w).1 k = true) ∧
    ((t : ℝ) < 1/2 ↔ (encode.symm w).2 = true) := by
  subst w
  simp only [tag,Equiv.symm_apply_apply,report,decide_eq_true_eq,before data a]
  exact ⟨fun _ => trivial,trivial⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldModes
