import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependPath
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Independence for a rational family of vectors

A fixed linear projection turns an independent family at the test endpoint
into the standard basis. Its determinant is a fraction along the path. Hence
the projected family is also independent arbitrarily close to the initial
endpoint. No continuation through interior poles is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependLinear

open DependPath Filter Topology Module

set_option autoImplicit false
noncomputable section

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]

/-- Every fixed scalar projection has a rational expression at the ends. -/
def Rational (f : ℝ → E) : Prop := ∀ L : Dual ℝ E, Fraction (fun t => L (f t))

namespace Rational

variable {f g : ℝ → E} {h : ℝ → F} {r : ℝ → ℝ}

theorem const (a : E) : Rational (fun _ => a) := fun _ => Fraction.const _

theorem scalar (hr : Fraction r) : Rational r := by
  intro L
  refine (hr.mul (Fraction.const (L 1))).congr (Eventually.of_forall ?_)
  intro t
  simpa using (map_smul L (r t) (1 : ℝ)).symm

theorem pair (hf : Rational f) (hh : Rational h) : Rational (fun t => (f t,h t)) := by
  intro L
  refine ((hf (L.comp (LinearMap.inl ℝ E F))).add
    (hh (L.comp (LinearMap.inr ℝ E F)))).congr (Eventually.of_forall ?_)
  intro t
  simp [← map_add]

theorem sub (hf : Rational f) (hg : Rational g) : Rational (fun t => f t - g t) := by
  intro L
  simp only [map_sub]
  exact (hf L).sub (hg L)

theorem smul (hr : Fraction r) (hf : Rational f) : Rational (fun t => r t • f t) := by
  intro L
  simp only [map_smul, smul_eq_mul]
  exact hr.mul (hf L)

end Rational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem determinant {M : ℝ → Matrix ι ι ℝ} (h : ∀ i j, Fraction (fun t => M t i j)) :
    Fraction (fun t => (M t).det) := by
  simp only [Matrix.det_apply']
  exact Fraction.sum _ (fun σ => (Fraction.const _).mul
    (Fraction.prod _ (fun i => h (σ i) i)))

/-- Dual coordinates making the given independent family into the identity matrix. -/
theorem projection {x : ι → E} (h : LinearIndependent ℝ x) :
    ∃ G : E →ₗ[ℝ] (ι → ℝ), ∀ i, G (x i) = Pi.single i 1 := by
  have inj := linearIndependent_iff_injective_fintypeLinearCombination.mp h
  obtain ⟨G,eq⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨G,fun i => ?_⟩
  simpa [Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using
    LinearMap.congr_fun eq (Pi.single i 1)

/-- Full rank at the test endpoint implies full rank arbitrarily near the initial point. -/
theorem frequent {u : ℝ → ι → E} (r : ∀ i, Rational (fun t => u t i))
    (h : LinearIndependent ℝ (u 1)) :
    ∃ᶠ t in 𝓝 (0 : ℝ), LinearIndependent ℝ (u t) := by
  obtain ⟨G,eq⟩ := projection h
  let M := fun t => Matrix.of (fun i => G (u t i))
  have mr : Fraction (fun t => (M t).det) := determinant
    (fun i j => r i ((LinearMap.proj j).comp G))
  have m1 : M 1 = 1 := by
    ext i j
    simp [M, eq, Pi.single_apply, Matrix.one_apply, eq_comm]
  have nz : (M 1).det ≠ 0 := by rw [m1, Matrix.det_one]; exact one_ne_zero
  exact (mr.frequent nz).mono fun t ht =>
    LinearIndependent.of_comp G (Matrix.linearIndependent_rows_of_det_ne_zero ht)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependLinear
