import Max.Hypotheses.PolyMax.Energy.RootTest.Lower
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Tests of the square-root Laplacian as a positive functional -/

namespace Max.Hypotheses.PolyMax.Energy.RootTest

open Electrostatics Filter Topology MeasureTheory Laplacian Ratio
open scoped Classical ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {φ ψ : Space → ℝ}

def action (p : Fin n → Space) (q : Fin n → ℝ) (φ : Space → ℝ) : ℝ :=
  ∫ x, root p q x * (Δ φ) x

structure Test (p : Fin n → Space) (φ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 φ
  compact : HasCompactSupport φ
  off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i

theorem Test.near (f : Test p φ) (i : Fin n) : φ =ᶠ[𝓝 (p i)] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => f.off _ h i rfl

theorem Test.add (f : Test p φ) (g : Test p ψ) : Test p (φ + ψ) := by
  refine ⟨f.smooth.add g.smooth, f.compact.add g.compact, ?_⟩
  rintro _ hx i rfl
  exact notMem_tsupport_iff_eventuallyEq.mpr
    (by simpa using (f.near i).add (g.near i)) hx

theorem Test.mul (f : Test p φ) (g : ContDiff ℝ 2 ψ) : Test p (φ * ψ) :=
  ⟨f.smooth.mul g, f.compact.mul_right, fun _ hx => f.off _ (tsupport_mul_subset_left hx)⟩

theorem Test.smul (f : Test p φ) (a : ℝ) : Test p (a • φ) := by
  simpa only [smul_eq_mul, Pi.mul_def, mul_comm, Pi.smul_def] using!
    f.mul (contDiff_const (c := a))

theorem Test.integrable (f : Test p φ) (q : Fin n → ℝ) :
    Integrable (fun x => root p q x * (Δ φ) x) :=
  integrable_mul_laplacian f.smooth f.compact fun x hx => continuous_root (f.off x hx) q

theorem action_add (f : Test p φ) (g : Test p ψ) (q : Fin n → ℝ) :
    action p q (φ + ψ) = action p q φ + action p q ψ := by
  unfold action
  have eq (x) := (f.smooth.contDiffAt (x := x)).laplacian_add g.smooth.contDiffAt
  simp_rw [eq, mul_add]
  exact integral_add (f.integrable q) (g.integrable q)

theorem action_smul (f : Test p φ) (q : Fin n → ℝ) (a : ℝ) :
    action p q (a • φ) = a * action p q φ := by
  unfold action
  simp_rw [InnerProductSpace.laplacian_smul a f.smooth.contDiffAt, smul_eq_mul,
    mul_left_comm (root p q _) a]
  exact integral_const_mul _ _

theorem action_mono (f : Test p φ) (g : Test p ψ) (q : Fin n → ℝ) (le : φ ≤ ψ) :
    action p q φ ≤ action p q ψ := by
  have off : ∀ x ∈ tsupport (ψ - φ), ∀ i, x ≠ p i := by
    rintro _ hx i rfl
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (by simpa using (g.near i).sub (f.near i)) hx
  have h := test_nonneg q (g.smooth.sub f.smooth) (g.compact.sub f.compact)
    (fun x => sub_nonneg.mpr (le x)) off
  have eq (x) := (g.smooth.contDiffAt (x := x)).laplacian_sub f.smooth.contDiffAt
  change 0 ≤ action p q (ψ - φ) at h
  unfold action at h ⊢
  simp_rw [eq, mul_sub] at h
  rwa [integral_sub (g.integrable q) (f.integrable q), sub_nonneg] at h

theorem regular_action (f : Test p φ) (pos : ∀ x, 0 ≤ φ x)
    (away : ∀ x ∈ tsupport φ, field p q x ≠ 0) :
    ENNReal.ofReal (action p q φ) = ∫⁻ x, ENNReal.ofReal (φ x * density p q x) := by
  have sm (x) (hx : x ∈ tsupport φ) := smooth_root (show domain p q x from
    ⟨f.off x hx, away x hx⟩)
  have int : Integrable (fun x => φ x * (Δ (root p q)) x) :=
    integrable_test_mul f.compact f.smooth.continuous fun x hx => laplacian_continuousAt (sm x hx)
  have eq (x) : φ x * (Δ (root p q)) x = φ x * density p q x := by
    by_cases hx : x ∈ tsupport φ
    · rw [density, if_pos ⟨f.off x hx,away x hx⟩]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  rw [action, ← integral_test f.smooth f.compact sm]
  simp_rw [eq] at int ⊢
  exact ofReal_integral_eq_lintegral_ofReal int
    (Eventually.of_forall fun x => mul_nonneg (pos x) (density_nonneg p q x))

end
end Max.Hypotheses.PolyMax.Energy.RootTest
