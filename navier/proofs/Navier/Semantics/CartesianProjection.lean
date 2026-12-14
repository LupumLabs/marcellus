import Navier.Semantics.CartesianDiffusion

/-! Closed-face projection in exact arithmetic, independent of spatial dimension.

The topology and inverse spacings are inputs. These identities do not establish
Rust enumeration, Krylov convergence, floating acceptance, or continuum accuracy.
-/

namespace Navier.Semantics.CartesianProjection

open Finset
open scoped NNReal

noncomputable section

structure Model (cells faces : ℕ) where
  tail : Fin faces → Fin cells
  head : Fin faces → Fin cells
  inverseSpacing : Fin faces → ℝ≥0

namespace Model

variable {cells faces : ℕ} (m : Model cells faces)

def gradient (p : Fin cells → ℝ) (f : Fin faces) : ℝ :=
  (m.inverseSpacing f : ℝ) * (p (m.head f) - p (m.tail f))

def divergence (u : Fin faces → ℝ) (i : Fin cells) : ℝ :=
  ∑ f, ((if i = m.tail f then (m.inverseSpacing f : ℝ) * u f else 0) -
    (if i = m.head f then (m.inverseSpacing f : ℝ) * u f else 0))

theorem pairing (p : Fin cells → ℝ) (u : Fin faces → ℝ) :
    ∑ i, p i * m.divergence u i = -(∑ f, m.gradient p f * u f) := by
  simp only [divergence, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro f _
  simp only [mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  simp only [gradient]
  ring

theorem gradient_constant (c : ℝ) : m.gradient (fun _ => c) = fun _ => 0 := by
  funext f
  simp [gradient]

theorem divergence_total (u : Fin faces → ℝ) : ∑ i, m.divergence u i = 0 := by
  simpa [m.gradient_constant] using m.pairing (fun _ => 1) u

def laplacian (p : Fin cells → ℝ) (i : Fin cells) : ℝ :=
  -m.divergence (m.gradient p) i

theorem laplacian_energy (p : Fin cells → ℝ) :
    ∑ i, p i * m.laplacian p i = ∑ f, m.gradient p f ^ 2 := by
  simp only [laplacian, mul_neg, sum_neg_distrib, m.pairing, neg_neg, pow_two]

theorem laplacian_nonnegative (p : Fin cells → ℝ) :
    0 ≤ ∑ i, p i * m.laplacian p i := by
  rw [m.laplacian_energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

def corrected (u : Fin faces → ℝ) (p : Fin cells → ℝ) (f : Fin faces) : ℝ :=
  u f - m.gradient p f

theorem correction_divergence (u : Fin faces → ℝ) (p : Fin cells → ℝ) (i : Fin cells) :
    m.divergence (m.corrected u p) i = m.divergence u i + m.laplacian p i := by
  simp only [divergence, corrected, laplacian, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  split_ifs <;> ring

theorem solved_projection (u : Fin faces → ℝ) (p : Fin cells → ℝ)
    (solved : ∀ i, m.laplacian p i = -m.divergence u i) :
    ∀ i, m.divergence (m.corrected u p) i = 0 := by
  intro i
  rw [m.correction_divergence, solved, add_neg_cancel]

theorem projection_balance (u : Fin faces → ℝ) (p : Fin cells → ℝ) :
    (∑ f, m.corrected u p f ^ 2) + (∑ f, m.gradient p f ^ 2) - (∑ f, u f ^ 2) =
      2 * ∑ i, p i * m.divergence (m.corrected u p) i := by
  rw [m.pairing]
  simp only [← sum_add_distrib, ← sum_sub_distrib, mul_neg, ← sum_neg_distrib, mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [corrected]
  ring

theorem projection_orthogonal (u : Fin faces → ℝ) (p : Fin cells → ℝ)
    (closed : ∀ i, m.divergence (m.corrected u p) i = 0) :
    ∑ f, m.gradient p f * m.corrected u p f = 0 := by
  have h := m.pairing p (m.corrected u p)
  simp only [closed, mul_zero, sum_const_zero] at h
  exact neg_eq_zero.mp h.symm

theorem projection_pythagoras (u : Fin faces → ℝ) (p : Fin cells → ℝ)
    (closed : ∀ i, m.divergence (m.corrected u p) i = 0) :
    ∑ f, u f ^ 2 = (∑ f, m.corrected u p f ^ 2) + ∑ f, m.gradient p f ^ 2 := by
  have orthogonal := m.projection_orthogonal u p closed
  have expansion : (∑ f, u f ^ 2) -
      ((∑ f, m.corrected u p f ^ 2) + ∑ f, m.gradient p f ^ 2) =
      2 * ∑ f, m.gradient p f * m.corrected u p f := by
    simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro f _
    simp only [corrected]
    ring
  rw [orthogonal, mul_zero] at expansion
  exact sub_eq_zero.mp expansion

theorem projection_nonincreasing (u : Fin faces → ℝ) (p : Fin cells → ℝ)
    (closed : ∀ i, m.divergence (m.corrected u p) i = 0) :
    (∑ f, m.corrected u p f ^ 2) ≤ ∑ f, u f ^ 2 := by
  rw [m.projection_pythagoras u p closed]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end Model
end
end Navier.Semantics.CartesianProjection

/--
info: 'Navier.Semantics.CartesianProjection.Model.projection_pythagoras' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Semantics.CartesianProjection.Model.projection_pythagoras
