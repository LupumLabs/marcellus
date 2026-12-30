import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDetRate

/-! # A physical angle, field derivative and axial cubic give a counting bound

Evaluate the field and both derivatives at the event's demanded strength.
The mass still uses the reference array. The tests use nearest distance g
and distance D to the moving site. K bits on the three tests suffice for
an absolute constant times n(K+1)³ events, even across a whole strength line.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPhysical

open Electrostatics Challenge Folds FoldSpectral FoldSection EventZeros

set_option autoImplicit false
noncomputable section

open EventBarrier EventPhysical FoldControl FoldResponse FoldDetRate Resolution.SplitScale
open scoped RealInnerProductSpace

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {E : Axes}

def Strong (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x v : Space) (K : ℕ) :=
  tol K ≤ |⟪v,direction p i x⟫| ∧
  tol K * massAt p q i x ≤ gap p x * dist x (p i) *
    ‖fderiv ℝ (field p (adjusted p q i x)) x‖ ∧
  tol K * massAt p q i x ≤ gap p x * dist x (p i)^2 *
    |cubic p (adjusted p q i x) x v|

theorem tests (live : q i ≠ 0) (z : Vanishing p q i x)
    (h : Frame (fderiv ℝ (field p (adjusted p q i x)) x) E)
    (s : Strong p q i x (E 1) K) : FoldThree.Checks p q i x (E 1) (3*K) := by
  obtain ⟨a,b,c⟩ := s
  have g := gap_pos z.1
  have d := dist_pos.mpr (z.1 i)
  have t := FoldWall.positive K
  have m : 0 < massAt p q i x := EventModel.positive p q i x z.1 live
  have eq : tol (3*K) = tol K^3 := by unfold tol; rw [Nat.mul_comm,pow_mul,inv_pow]
  have red : tol (3*K) ≤ tol K := by
    rw [eq]
    exact pow_le_of_le_one t.le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (by decide)
  refine ⟨red.trans a,?_,?_⟩
  · intro w perp
    rw [← fderiv_field z.1,h.stretch w perp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right red m.le).trans b)
      (norm_nonneg _)
  unfold FoldVertical.Change
  rw [eq,axial z.1 h,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),← mul_pow]
  have better := b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (nearest p x i) d.le) (norm_nonneg _))
  rw [pow_succ]
  exact (mul_le_mul (pow_le_pow_left₀ (mul_nonneg t.le m.le) better 2) c
    (by positivity) (by positivity)).trans_eq (by ring)

theorem budget :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {x : Space} {K : ℕ}, q i ≠ 0 → Vanishing p q i x →
      (∀ v, Critical (height p q i x) x v → Strong p q i x v K) →
        FoldGain.Gain p q i x (9*K+B) := by
  obtain ⟨B,buy⟩ := FoldThree.budget
  refine ⟨B,?_⟩
  intro n _ p q i x K live z s
  obtain ⟨E,h,crit⟩ := at_event z
  rw [show 9*K+B = 3*(3*K)+B by ring]
  exact buy live z crit (tests live z h (s _ crit))

theorem count :
    ∃ A : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {K : ℕ}, q i ≠ 0 → ∀ T : Finset Space,
        (∀ x ∈ T, Vanishing p q i x ∧
          ∀ v, Critical (height p q i x) x v → Strong p q i x v K) →
        T.card ≤ A*n*(K+1)^3 := by
  obtain ⟨A,bd⟩ := FoldThree.count
  refine ⟨A*3^3,?_⟩
  intro n _ p q i K live T good
  have h := bd (p := p) live (K := 3*K) T (fun x hx => by
    obtain ⟨z,s⟩ := good x hx
    obtain ⟨E,h,crit⟩ := at_event z
    exact ⟨z,E 1,crit,tests live z h (s _ crit)⟩)
  have le : 3*K+1 ≤ 3*(K+1) := by omega
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPhysical
