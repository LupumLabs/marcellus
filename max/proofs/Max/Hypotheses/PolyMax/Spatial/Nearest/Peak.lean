import Max.Hypotheses.Electrostatics.KernelPlaneShift
import Max.Hypotheses.Electrostatics.KernelSphereEnergyCore
import Max.Hypotheses.PolyMax.Basic

/-! # Nonnegative tests with prescribed peak on the unit sphere

For even degree square the reproducing kernel. For odd degree first
select its part with the parity of the top degree, square that part
and multiply by one plus the height. This gives the extra odd factor
without a choice of normalization for the Legendre polynomials.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Electrostatics SpherePolynomial RepresentedKernel SphereEnergy MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
/-- The even and odd peak factors, using integer floor and ceiling. -/
def peakFactor (k : ℕ) := (k / 2 + 1) * ((k + 1) / 2 + 1)

namespace Nearest

noncomputable section

private theorem dim : Module.finrank ℝ Space = 3 := by simp [Space]

private def opposite (x : UnitNode Space) : UnitNode Space :=
  ⟨-x.val, (norm_neg _).trans x.property⟩

private theorem antipodal (m : ℕ) (x : UnitNode Space) :
    (kernel dim m x).val (opposite x) = (-1 : ℝ)^m * (m+1 : ℝ) := by
  induction m with
  | zero =>
    obtain ⟨f, hf, e⟩ := (kernel dim 0 x).property
    have h := (HarmonicLayer.antipode (n := 0) (f := f) hf x.val x.property)
    change (restrict hf).val = _ at e
    change (restrict hf).val (opposite x) = _ * (restrict hf).val x at h
    rw [e, diagonal] at h
    simpa using h
  | succ m ih =>
    let g := kernel dim (m+1) x - up (Nat.le_succ m) (kernel dim m x)
    obtain ⟨f, hf, e⟩ := g.property
    have eq : restrict hf = g := Subtype.ext e
    have layer : HarmonicLayer (m+1) f := by
      refine ⟨hf, fun h hh => ?_⟩
      change ⟪restrict hf, up (Nat.le_succ m) (restrict hh)⟫ = 0
      rw [eq, show g = _ from rfl, inner_sub_left, reproduce, inner_up, reproduce]
      exact sub_self _
    have h := layer.antipode x.val x.property
    change (restrict hf).val (opposite x) = _ * (restrict hf).val x at h
    rw [eq] at h
    change (kernel dim (m+1) x).val (opposite x) - (kernel dim m x).val (opposite x) =
      _ * ((kernel dim (m+1) x).val x - (kernel dim m x).val x) at h
    rw [ih, diagonal, diagonal, pow_succ, Nat.cast_succ] at h
    rw [pow_succ, Nat.cast_succ]
    linear_combination h

private def symmetric (m : ℕ) (x : UnitNode Space) : restrictions Space m :=
  kernel dim m x + (-1 : ℝ)^m • kernel dim m (opposite x)

private theorem sign_sq (m : ℕ) : ((-1 : ℝ)^m)^2 = 1 := by
  rw [← pow_mul, mul_comm m, pow_mul]
  simp

private theorem symmetric_val (m : ℕ) (x : UnitNode Space) :
    (symmetric m x).val x = (m+1 : ℝ) * (m+2 : ℝ) := by
  change (kernel dim m x).val x + (-1 : ℝ)^m * (kernel dim m (opposite x)).val x = _
  rw [diagonal, kernel_symm, antipodal]
  linear_combination ((m:ℝ)+1) * sign_sq m

private theorem symmetric_neg (m : ℕ) (x y : UnitNode Space) :
    (symmetric m x).val (opposite y) = (-1:ℝ)^m * (symmetric m x).val y := by
  have flip (a : UnitNode Space) : (kernel dim m a).val (opposite y) =
      (kernel dim m (opposite a)).val y :=
    congrArg (fun f : restrictions Space m => f.val y)
      (turn_kernel dim (LinearIsometryEquiv.neg ℝ) a (opposite a) (neg_neg _) m)
  have opp : opposite (opposite x) = x := Subtype.ext (neg_neg x.val)
  simp only [symmetric, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, flip, opp]
  linear_combination -((kernel dim m (opposite x)).val y) * sign_sq m

private theorem symmetric_mean (m : ℕ) (x : UnitNode Space) :
    ⟪symmetric m x, symmetric m x⟫ = 2 * (symmetric m x).val x := by
  change ⟪kernel dim m x + (-1 : ℝ)^m • kernel dim m (opposite x), symmetric m x⟫ = _
  rw [inner_add_left, real_inner_smul_left, reproduce, reproduce, symmetric_neg]
  linear_combination (symmetric m x).val x * sign_sq m

private theorem odd_zero {m : ℕ} {f : Space → ℝ} (hf : f ∈ space Space m)
    (odd : ∀ y, ‖y‖ = 1 → f (-y) = -f y) :
    areaMoment Space m (restrict hf) = 0 := by
  have eq := area_invariant (LinearIsometryEquiv.neg ℝ) f (continuous_of_mem hf)
  have neg (y : Metric.sphere (0 : Space) 1) :
      f ((LinearIsometryEquiv.neg ℝ) y.val) = -f y.val := odd y.val (by simp)
  rw [areaMoment_apply, average_eq]
  simp only [neg, average_eq, integral_neg, smul_neg] at eq
  exact self_eq_neg.mp eq

private theorem odd_peak (m : ℕ) (x : UnitNode Space) :
    ∃ f ∈ space Space (2*m+1), (∀ y, ‖y‖ = 1 → 0 ≤ f y) ∧
      0 < f x.val ∧ f x.val = (m+1 : ℝ) * (m+2 : ℝ) *
        ⨍ y, f y.val ∂(volume : Measure Space).toSphere := by
  obtain ⟨g, hg, e⟩ := (symmetric m x).property
  have eq : restrict hg = symmetric m x := Subtype.ext e
  have val : g x.val = (m+1 : ℝ) * (m+2 : ℝ) :=
    (congrArg (fun f : restrictions Space m => f.val x) eq).trans (symmetric_val m x)
  let l := fun y : Space => ⟪x.val, y⟫
  have hl : l ∈ space Space 1 := by
    rw [space_one]
    exact ⟨0, innerₗ Space x.val, by simp [l]⟩
  have sq := mono (by omega : m + m ≤ 2*m+1) (mul_mem hg hg)
  have term := mono (by omega : 1 + (m+m) ≤ 2*m+1) (mul_mem hl (mul_mem hg hg))
  have odd : areaMoment Space _ (restrict term) = 0 := by
    apply odd_zero
    intro y hy
    have par : g (-y) = (-1:ℝ)^m * g y := by
      change (restrict hg).val (opposite ⟨y,hy⟩) = _ * (restrict hg).val ⟨y,hy⟩
      rw [eq, symmetric_neg]
    simp only [Pi.mul_apply, l, inner_neg_right, par]
    linear_combination -(⟪x.val, y⟫ * g y ^ 2) * sign_sq m
  have mem := (space Space (2*m+1)).add_mem sq term
  have at_x : (g*g + l*(g*g)) x.val = 2 * ((m+1 : ℝ)*(m+2 : ℝ))^2 := by
    simp only [Pi.add_apply, Pi.mul_apply, l, real_inner_self_eq_norm_sq, x.property, val]
    ring
  refine ⟨_, mem, ?_, by rw [at_x]; positivity, ?_⟩
  · intro y hy
    have lb := real_inner_le_one_of_norm_eq_one x.property ((norm_neg y).trans hy)
    rw [inner_neg_right] at lb
    simp only [Pi.add_apply, Pi.mul_apply, l, ← one_add_mul]
    exact mul_nonneg (by linarith) (mul_self_nonneg _)
  · have split : restrict mem = restrict sq + restrict term := rfl
    have av : areaMoment Space _ (restrict sq) = ⟪restrict hg, restrict hg⟫ := rfl
    rw [at_x, ← areaMoment_apply mem, split, map_add, odd, av, eq, symmetric_mean,
      symmetric_val]
    ring

private theorem even_peak (m : ℕ) (x : UnitNode Space) :
    ∃ f ∈ space Space (2*m), (∀ y, ‖y‖ = 1 → 0 ≤ f y) ∧
      0 < f x.val ∧ f x.val = (m+1 : ℝ) * (m+1 : ℝ) *
        ⨍ y, f y.val ∂(volume : Measure Space).toSphere := by
  obtain ⟨g, hg, e⟩ := (kernel dim m x).property
  have eq : restrict hg = kernel dim m x := Subtype.ext e
  have val : g x.val = (m+1 : ℝ)^2 :=
    (congrArg (fun f : restrictions Space m => f.val x) eq).trans (diagonal dim m x)
  have mem := mono (by omega : m + m ≤ 2*m) (mul_mem hg hg)
  have av : areaMoment Space _ (restrict mem) = ⟪restrict hg, restrict hg⟫ := rfl
  refine ⟨_, mem, fun y _ => mul_self_nonneg _, ?_, ?_⟩
  · rw [Pi.mul_apply, val]
    positivity
  · rw [← areaMoment_apply mem, av, eq, reproduce, diagonal, Pi.mul_apply, val]
    ring

/-- At any chosen boundary point a nonnegative test attains the even
or odd peak factor times its mean. -/
theorem exists_peak (k : ℕ) {x : Space} (hx : ‖x‖ = 1) :
    ∃ f ∈ space Space k, (∀ y, ‖y‖ = 1 → 0 ≤ f y) ∧
      0 < f x ∧ f x = (peakFactor k : ℝ) *
        ⨍ y, f y.val ∂(volume : Measure Space).toSphere := by
  rw [peakFactor, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  generalize h : k / 2 = m
  rcases (show k = 2*m ∨ k = 2*m+1 by omega) with rfl|rfl
  · rw [show (2*m+1)/2 = m by omega]
    exact even_peak m ⟨x,hx⟩
  · rw [show (2*m+1+1)/2 = m+1 by omega, Nat.cast_succ,
      show (m:ℝ)+1+1 = m+2 by ring]
    exact odd_peak m ⟨x,hx⟩

end
end Nearest
end Max.Hypotheses.PolyMax.Spatial
