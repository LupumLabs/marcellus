import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldTerms

/-! # Configuration-independent quadratic error for a physical reversal

On the half gap ball the force error has scale D M, and the
determinant error has scale D⁶ M³. The mass in both expressions
is evaluated at the centre. The absolute constant comes only from
the fixed two-site kernels.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldControl

open Finset EventModel FoldScale FoldWeights FoldJet

set_option autoImplicit false
noncomputable section


variable {n : ℕ} [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x v : Space)

def massAt := mass p q i x (exactInput p x)

def amount := massAt p q i (point p x v)

def value (a : Axis) (u : Space) :=
  EventModel.residual p q i (point p x u) (exactInput p (point p x u)) a

def entries := matrix p q i (point p x v) (exactInput p (point p x v))

def volume := (entries p q i x v).det

def first := dist x (p i) * massAt p q i x

def third := dist x (p i)^6 * massAt p q i x ^ 3

structure Control (C : ℝ) : Prop where
  size : Bound (amount p q i x) (C * massAt p q i x)
  force : ∀ a, Bound (value p q i x a) (C * first p q i x)
  det : Bound (volume p q i x) (C * third p q i x)

theorem uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {i : Fin n} {x : Space}, (∀ j, x ≠ p j) → q i ≠ 0 → Control p q i x C := by
  obtain ⟨C,one,h1,h2,h3,h4⟩ := FoldAtom.all
  have cp : 0 ≤ C := by linarith
  let K := max C (1728*C^3)
  have le : C ≤ K := le_max_left ..
  refine ⟨K,one.trans le,?_⟩
  intro n _ p q i x off live
  have pos : 0 < massAt p q i x := EventModel.positive p q i x off live
  have m (j) := (pull h1 off i j).scale |major p q x i j|
  have l (j) := (pull h2 off i j).scale |minor p q x j|
  have d := dist_pos.mpr (off i)
  refine ⟨?_,?_,?_⟩
  · unfold amount massAt
    simp_rw [FoldTerms.price off]
    have b := weighted (q := q) (i := i) off (fun j =>
      ((m j).add (l j)).mono (by rw [cost,add_mul,abs_abs,abs_abs]))
    exact b.mono (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right le pos.le)
  · intro a
    unfold value first massAt
    simp_rw [FoldTerms.force_eq off]
    have b := weighted (q := q) (i := i) off (fun j =>
      ((pull (h3 a) off i j).scale (mixed p q x i j)).mono
        (mul_le_mul_of_nonneg_right (dominate q i j off) cp))
    apply (b.scale (dist x (p i))).mono
    rw [abs_of_pos d,← mul_assoc,mul_comm K]
    exact mul_le_mul_of_nonneg_left le (mul_nonneg d.le pos.le)
  have b (a b : Axis) :
      Bound (fun v => entries p q i x v a b) (dist x (p i)^2 * massAt p q i x * (2*C)) := by
    unfold entries massAt
    simp_rw [FoldTerms.tide_eq off]
    have each (j) :
        |major p q x i j| * C + |mixed p q x i j| * C ≤ cost p q x i j * (2*C) := by
      have small : |major p q x i j| ≤ cost p q x i j :=
        le_add_of_nonneg_right (abs_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right small cp,
        mul_le_mul_of_nonneg_right (dominate q i j off) cp]
    have h := weighted (q := q) (i := i) off (fun j =>
      (((pull (h4 a b).1 off i j).scale (major p q x i j)).sub
        ((pull (h4 a b).2 off i j).scale (mixed p q x i j))).mono (each j))
    refine (h.scale (dist x (p i)^2)).mono ?_
    rw [abs_of_pos (pow_pos d 2),mul_assoc]
  apply (FoldProduct.det (A := entries p q i x) b).mono
  calc
    _ = 1728*C^3 * third p q i x := by unfold third; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by unfold third; positivity)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldControl
