import Max.Hypotheses.Electrostatics.KernelPlanesExclusion
import Max.Hypotheses.Electrostatics.KernelPlanesMoments

/-! # No pair of affine planes carries a two-radius rule through degree four -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false

open Finset Module Planes
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r c d : ℝ} {D : ℕ} {a b : UnitNode V}

private theorem fixed (hw : ∀ i, 0 ≤ w i)
    (plane : ∀ z ∈ Band.support x w, ⟪a.val,z.val⟫ = c)
    (s : ℝ) (f : V → ℝ) :
    shell x w s (height a.val*f) = (s*c)*shell x w s f := by
  simp only [shell, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, height,
    real_inner_smul_right, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases (hw i).eq_or_lt with z | hi
  · rw [← z]; ring
  rw [plane _ (active_node x hw hi)]
  ring

theorem Planes.supported_positive {α : Type*} (p : κ → α) (hw : ∀ i, 0 ≤ w i)
    {z : α} (hz : z ∈ Band.support p w) : ∃ i, 0 < w i ∧ p i = z := by
  classical
  by_contra! h
  apply (mem_filter.mp hz).2
  exact sum_eq_zero fun i hi => le_antisymm (le_of_not_gt fun hp =>
    h i hp (mem_filter.mp hi).2) (hw i)

private theorem variance (hw : ∀ i, 0 ≤ w i)
    (spread : ∀ c : ℝ, ¬ ∀ z ∈ Band.support x w, ⟪a.val,z.val⟫ = c)
    (hr : 0 < r) :
    (shell x w r (height a.val))^2 < shell x w r 1 * shell x w r (height a.val^2) := by
  let O := shell x w r
  let X := height a.val
  have witness (c : ℝ) : ∃ i, 0 < w i ∧ X (r • (x i).val) ≠ c := by
    have h := spread (c/r)
    push Not at h
    obtain ⟨z, hz, ne⟩ := h
    obtain ⟨i, hi, rfl⟩ := supported_positive x hw hz
    refine ⟨i, hi, fun e => ne ((eq_div_iff hr.ne').mpr ?_)⟩
    rw [mul_comm]
    exact (real_inner_smul_right _ _ _).symm.trans e
  have pos : 0 < O 1 := by
    obtain ⟨i, hi, _⟩ := witness 0
    rw [show O = shell x w r from rfl, shell_one]
    exact sum_pos' (fun j _ => hw j) ⟨i, mem_univ _, hi⟩
  let c := O X / O 1
  have hc : c * O 1 = O X := div_mul_cancel₀ _ pos.ne'
  have strict : 0 < O (X^2) - 2*c*O X + c^2*O 1 := by
    obtain ⟨i, hi, ne⟩ := witness c
    have h : 0 < ∑ j, w j * (X (r • (x j).val) - c)^2 :=
      sum_pos' (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
        ⟨i, mem_univ i, mul_pos hi (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))⟩
    refine h.trans_eq ?_
    simp only [O, shell, LinearMap.coe_mk, AddHom.coe_mk, Pi.pow_apply, Pi.one_apply,
      mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  change (O X)^2 < O 1 * O (X^2)
  linear_combination O 1 * strict + (c*O 1 - O X)*hc

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The two affine planes may have different normals. -/
theorem TwoRadius.no_planes (mom : TwoRadius x y w v r D)
    (dim : finrank ℝ V = 3) (budget : 4 ≤ D)
    (outer : ∀ z ∈ Band.support x w, ⟪a.val,z.val⟫ = c)
    (inner : ∀ z ∈ Band.support y v, ⟪b.val,z.val⟫ = d) : False := by
  let O := shell x w 1
  let I := shell y v r
  let M := O + I
  let S := O + r^2 • I
  let X := height a.val
  let Y := height b.val
  let h := ⟪a.val,b.val⟫
  have mx := moments mom dim budget a.val
  have my := moments mom dim budget b.val
  have mp := moments mom dim budget (a.val+b.val)
  have mm := moments mom dim budget (a.val-b.val)
  have ep : height (a.val+b.val) = X+Y := funext fun z => inner_add_left _ _ _
  have em : height (a.val-b.val) = X-Y := funext fun z => inner_sub_left _ _ _
  have np : ‖a.val+b.val‖^2 = 2+2*h := by
    rw [norm_add_sq_real, a.property, b.property]
    dsimp [h]; ring
  have nm : ‖a.val-b.val‖^2 = 2-2*h := by
    rw [norm_sub_sq_real, a.property, b.property]
    dsimp [h]; ring
  simp only [a.property, b.property, one_pow, one_mul, mul_one] at mx my
  simp only [ep, em, np, nm] at mp mm
  have pair := mixed₂ M X Y mx.2.1 my.2.1 mp.2.1
  have cubic := mixed₃ M S X Y mx.2.2.1 my.2.2.1 mp.2.2.1 mm.2.2.1
  refine impossible O I X Y ?_ ?_ ?_ (sq_pos_of_pos mom.radius.1)
    (by nlinarith [mom.radius.1, mom.radius.2]) (fixed mom.outer outer 1)
    (fixed mom.inner inner r) ?_ ?_ mx.1 my.1 mx.2.1 my.2.1 pair cubic.1 cubic.2 ?_
  · rw [show O = shell x w 1 from rfl, shell_one]
    exact sum_nonneg fun i _ => mom.outer i
  · rw [show I = shell y v r from rfl, shell_one]
    exact sum_nonneg fun i _ => mom.inner i
  · simpa only [O, I, shell_one] using mom.mass
  · exact variance mom.outer (fun _ eq => mom.no_parallel_latitudes dim budget eq inner)
      zero_lt_one
  · exact variance mom.inner (fun _ eq => mom.no_parallel_latitudes dim budget outer eq)
      mom.radius.1
  · intro hz
    simp only [hz, mul_zero, add_zero, sub_zero] at mp mm
    rw [← pow_mul]
    exact mixed₄ M S X Y mx.2.2.2 my.2.2.2 mp.2.2.2 mm.2.2.2

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
