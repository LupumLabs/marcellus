import Max.Hypotheses.PolyMax.Height.Search.Box
import Max.Hypotheses.PolyMax.Height.Search.Cube
import Max.Hypotheses.PolyMax.Height.Search.Grid

/-! # Deciding whether an integer polynomial has a real zero

The search uses exact rational comparisons. It is a finite reference
procedure, with a very large worst-case mesh. A positive test need not
give a rational zero of the input polynomial.
-/

namespace Max.Hypotheses.PolyMax.Height.Search

open Sampling

set_option autoImplicit false

variable {σ : Type} [Fintype σ]

def denominator (p : Term σ) : ℕ := gridSize (Fintype.card (σ ⊕ σ)) (degree p) (bits p)

def nearZero (p : Term σ) (u : σ ⊕ σ → ℤ) : Bool :=
  decide ((2:ℚ)^precision (Fintype.card (σ ⊕ σ)) (degree p) (bits p) *
    objective p (fun i => (u i : ℚ) / denominator p) < 1)

theorem nearZero_iff (p : Term σ) (u : σ ⊕ σ → ℤ) :
    nearZero p u = true ↔ (2:ℝ)^precision (Fintype.card (σ ⊕ σ)) (degree p) (bits p) *
      value (form p) (grid u (denominator p)) < 1 := by
  rw [nearZero,decide_eq_true_eq,value_form,← Rat.cast_lt (K := ℝ)]
  simp [cast_objective]
  rfl

theorem exists_nearZero_iff (p : Term σ) :
    (∃ u : σ ⊕ σ → ℤ, (∀ i, (u i).natAbs ≤ denominator p) ∧ nearZero p u = true) ↔
      ∃ x : σ → ℝ, p.eval x = 0 := by
  constructor
  · rintro ⟨u,small,ok⟩
    by_contra none
    exact (nearZero_iff p u |>.mp ok).not_ge
      (box_gap (form_degree p) (form_size p) (boundary p) (fun y _ => positive none y) _
        (grid_inside (gridSize_pos ..) small))
  intro hit
  obtain ⟨y,hy,zero⟩ := realize hit
  obtain ⟨u,small,ok⟩ := reachable (form_degree p) (form_size p) hy zero
  exact ⟨u,small,(nearZero_iff p u).mpr ok⟩

omit [Fintype σ] in
private theorem constant (p : Term σ) (h : p.degree = 0) (x y : σ → ℝ) :
    p.eval x = p.eval y := by
  induction p with
  | var i => simp [Term.degree] at h
  | lit a => rfl
  | add p q hp hq | mul p q hp hq =>
    simp [Term.degree] at h
    simp [Term.eval,hp h.1,hq h.2]
  | pow p k hp =>
    simp [Term.degree] at h
    rcases h with rfl|h
    · simp [Term.eval]
    · simp [Term.eval,hp h]

variable [DecidableEq σ]

/-- Test the origin first. Only a syntactic degree bound of zero
rules out the mesh after a miss. Cancellations may go undetected. -/
def hasZero (p : Term σ) : Bool :=
  decide (p.eval (0 : σ → ℚ) = 0) ||
    (decide (p.degree ≠ 0) && anyBox (denominator p) (nearZero p))

theorem hasZero_iff (p : Term σ) :
    hasZero p = true ↔ ∃ x : σ → ℝ, p.eval x = 0 := by
  rw [hasZero,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    anyBox_iff,exists_nearZero_iff]
  have origin : p.eval (0 : σ → ℚ) = 0 ↔ p.eval (0 : σ → ℝ) = 0 := by
    rw [← Rat.cast_inj (α := ℝ),Term.cast_eval,Rat.cast_zero]
    simp only [Pi.zero_apply,Rat.cast_zero]
    rfl
  rw [origin]
  constructor
  · rintro (h|⟨_,h⟩)
    · exact ⟨0,h⟩
    · exact h
  rintro ⟨x,hx⟩
  by_cases h : p.degree = 0
  · exact Or.inl ((constant p h _ _).trans hx)
  exact Or.inr ⟨h,x,hx⟩

end Max.Hypotheses.PolyMax.Height.Search
