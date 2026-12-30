import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCircle
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveExtract

/-! # Reconstruction of arbitrary signed axial moments

The null moments are averaged on the transverse circle of a real axis.
No interpolation factor occurs in this direction. The estimate permits
different weights at different orders and a zero coefficient bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMean

open Complex Angular HeightAdaptiveOrder HeightAdaptiveCircle HeightAdaptiveExtract Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem sub {f g : ℂ → ℂ} (cf : Continuous f) (cg : Continuous g) :
    mean (fun ζ => f ζ - g ζ) = mean f - mean g :=
  Real.circleAverage_fun_sub (cf.continuousOn.circleIntegrable zero_le_one)
    (cg.continuousOn.circleIntegrable zero_le_one)

theorem first (a b c : ℝ) : mean (Z a b c) = -(a:ℂ) := by
  have h := average (f := fun ζ => -(a:ℂ) - Z a b c ζ) (g := V b c)
    (by unfold Z; fun_prop) (velocity a b c)
  rw [sub (by fun_prop) (by unfold Z; fun_prop),mean,Real.circleAverage_const] at h
  exact (sub_eq_zero.mp h).symm

theorem coefficient {a b c : ℝ} (one : a^2+b^2+c^2 = 1) (k : ℕ) :
    mean (fun ζ => Z a b c ζ ^ k) = (poly k a : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [poly,mean,Real.circleAverage_const]
  | one => simpa [poly] using first a b c
  | more k h g =>
    have eq := recurrence one k
    unfold combination at eq
    rw [sub (by unfold Z; fun_prop) (by unfold Z; fun_prop),
      sub (by unfold Z; fun_prop) (by unfold Z; fun_prop),mean_mul,mean_mul,mean_mul,g,h] at eq
    rw [poly]
    push_cast
    have nz : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
    rw [eq_div_iff nz]
    linear_combination -eq

theorem single {u : Space} (one : ‖u‖ = 1) (F : Frame) (k : ℕ) :
    mean (fun ζ => (-(F.proj ζ u))^k) = (poly k ⟪u,F.u⟫ : ℂ) := by
  have sum := F.parseval u
  rw [one,one_pow] at sum
  simp only [Frame.proj_apply,real_inner_comm F.u u]
  exact coefficient sum k

variable {ι : Type*} [Fintype ι] {u : ι → Space} {a : ι → ℝ} {k : ℕ} {M : ℝ}

theorem reconstruct (one : ∀ i, ‖u i‖ = 1) (a : ι → ℝ) (k : ℕ) (F : Frame) :
    mean (fun ζ => ∑ i, (a i:ℂ)*(-(F.proj ζ (u i)))^k) = (radial u a k F.u : ℂ) := by
  have cont (i : ι) : Continuous (fun ζ => (a i:ℂ)*(-(F.proj ζ (u i)))^k) := by
    simp only [Frame.proj_apply]
    fun_prop
  rw [mean,Real.circleAverage_fun_sum
    (fun i _ => (cont i).continuousOn.circleIntegrable zero_le_one),radial,ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [← mean,mean_mul,single (one i),ofReal_mul]

theorem restore (one : ∀ i, ‖u i‖ = 1)
    (bound : ∀ z : NullDirection, ‖z.u‖ = 1 → ‖moment u a k z‖ ≤ M)
    {e : Space} (unit : ‖e‖ = 1) : |radial u a k e| ≤ M := by
  obtain ⟨F,rfl⟩ := Frame.through unit
  rw [← Real.norm_eq_abs,← Complex.norm_real,← reconstruct one]
  apply norm_mean_le
  intro ζ one
  exact bound (F.null ζ one) F.nu

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMean
