import Max.Hypotheses.Electrostatics.KernelLegendreProduct
import Max.Hypotheses.Electrostatics.KernelLatitudeCrossingMoments

/-! # Self-adjointness of circular averaging on polynomial tests

Normalized area pushes forward to half the interval measure. Distinct
height layers are thus orthogonal for ordinary integration. The same
monic basis on both sides makes the diagonal case automatic.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Polynomial Module MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r c : ℝ}

private def area (a : UnitNode V) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := 2 * ⨍ x, p.eval ⟪a.val, x.val⟫ ∂(volume : Measure V).toSphere
  map_add' p q := by
    have integrable (f : ℝ[X]) :
        Integrable (fun x => f.eval ⟪a.val, x.val⟫) (volume : Measure V).toSphere :=
      (f.continuous.comp (continuous_const.inner continuous_subtype_val)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simp only [eval_add, average_eq, integral_add (integrable p) (integrable q), smul_add, mul_add]
  map_smul' b p := by
    simp only [eval_smul, average_eq, RingHom.id_apply, smul_eq_mul, integral_const_mul]
    ring

theorem height_integral (dim : finrank ℝ V = 3) (a : UnitNode V) (p : ℝ[X]) :
    (∫ t in (-1 : ℝ)..1, p.eval t) =
      2 * ⨍ x, p.eval ⟪a.val, x.val⟫ ∂(volume : Measure V).toSphere := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  have eq (q : ℝ[X]) : integralMoment (fun _ => 1) continuousOn_const q =
      (∫ t in (-1 : ℝ)..1, q.eval t) := by simp [integralMoment]
  rw [← eq]
  refine moments_ext dim a (G := area a) ?_ ?_ p le_rfl
  · rw [eq]
    norm_num [area, average_const]
  · intro n _ q _ hq avg
    rw [eq, avg]
    have zero := hq.2 _ (const_mem 1)
    simp only [Band.pair, mul_one] at zero
    change _ = 2 * ⨍ x, q.eval ⟪a.val, x.val⟫ ∂(volume : Measure V).toSphere
    rw [zero, mul_zero]

theorem mean_one (c t : ℝ) : mean c (fun _ => 1) t = 1 := by
  simp [mean, average, smul_eq_mul, Real.pi_ne_zero]

theorem mean_poly_cont (c : ℝ) (p : ℝ[X]) : Continuous (mean c (fun t => p.eval t)) := by
  unfold mean average
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact p.continuous.comp (show Continuous (fun x : ℝ × ℝ => dot c x.1 x.2) by unfold dot; fun_prop)

private def averagedTest (c : ℝ) (q : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in (-1:ℝ)..1, q.eval t * mean c (fun s => p.eval s) t
  map_add' p p' := by
    have add (t : ℝ) : mean c (fun s => (p+p').eval s) t =
        mean c (fun s => p.eval s) t + mean c (fun s => p'.eval s) t := by
      have hd : Continuous (dot c t) := by unfold dot; fun_prop
      simp only [mean, average, eval_add]
      rw [intervalIntegral.integral_add (f := fun φ => p.eval (dot c t φ))
        (g := fun φ => p'.eval (dot c t φ)) (p.continuous.comp hd |>.intervalIntegrable _ _)
        (p'.continuous.comp hd |>.intervalIntegrable _ _), add_div]
    simp only [add, mul_add]
    exact intervalIntegral.integral_add
      ((q.continuous.mul (mean_poly_cont c p)).intervalIntegrable _ _)
      ((q.continuous.mul (mean_poly_cont c p')).intervalIntegrable _ _)
  map_smul' b p := by
    simp only [mean, average, eval_smul, smul_eq_mul, RingHom.id_apply, intervalIntegral.integral_const_mul,
      mul_div_assoc, mul_left_comm (q.eval _) b]

private def paired (c : ℝ) (p q : ℝ[X]) : Prop :=
  (∫ t in (-1:ℝ)..1, p.eval t * mean c (fun s => q.eval s) t) =
    ∫ t in (-1:ℝ)..1, q.eval t * mean c (fun s => p.eval s) t

private theorem paired_of_orthogonal {p q : ℝ[X]}
    (hp : ∃ b, ∀ t ∈ Set.Icc (-1:ℝ) 1, mean c (fun s => p.eval s) t = b * p.eval t)
    (hq : ∃ b, ∀ t ∈ Set.Icc (-1:ℝ) 1, mean c (fun s => q.eval s) t = b * q.eval t)
    (zero : (∫ t in (-1:ℝ)..1, (p*q).eval t) = 0) : paired c p q := by
  obtain ⟨b, hb⟩ := hp
  obtain ⟨d, hd⟩ := hq
  unfold paired
  calc
    _ = ∫ t in (-1:ℝ)..1, d * (p*q).eval t := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro t ht
      dsimp only
      rw [hd t ht, eval_mul, mul_left_comm]
    _ = ∫ t in (-1:ℝ)..1, b * (p*q).eval t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, zero,
        mul_zero, mul_zero]
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      intro t ht
      dsimp only
      rw [hb t ht, eval_mul]
      ring

theorem polynomial_adjoint (dim : finrank ℝ V = 3) (a : UnitNode V)
    (hc : c ∈ Set.Icc (-1:ℝ) 1) (p q : ℝ[X]) :
    (∫ t in (-1:ℝ)..1, p.eval t * mean c (fun s => q.eval s) t) =
      ∫ t in (-1:ℝ)..1, q.eval t * mean c (fun s => p.eval s) t := by
  choose basis spec using exists_monic_layer dim a
  have ext (u : ℝ[X]) (one : paired c 1 u) (all : ∀ n, paired c (basis n) u)
      (v : ℝ[X]) : paired c v u :=
    monic_ext basis (fun n => ⟨(spec n).1, (spec n).2.1⟩)
      (F := integralMoment _ (mean_poly_cont c u).continuousOn)
      (G := averagedTest c u) one (fun n _ => all n) v le_rfl
  have eig (n : ℕ) : ∃ b, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      mean c (fun s => (basis n).eval s) t = b * (basis n).eval t := by
    obtain ⟨k, _, hk⟩ := exists_multiplier dim a n (basis n) (spec n).1 (spec n).2.2.1 hc
    exact ⟨k, hk⟩
  have unit (n : ℕ) : paired c (basis n) 1 :=
    paired_of_orthogonal (eig n) ⟨1, by simp [mean_one]⟩ (by simpa using (spec n).2.2.2)
  have lt (i j : ℕ) (h : i < j) : paired c (basis j) (basis i) := by
    apply paired_of_orthogonal (eig j) (eig i)
    rw [height_integral dim a]
    simp only [eval_mul]
    exact mul_eq_zero_of_right _ ((spec j).2.2.1.2 _ (mono h (spec i).2.2.1.1))
  have symm {u v : ℝ[X]} (h : paired c u v) : paired c v u := Eq.symm h
  refine ext q (symm (ext 1 rfl unit q)) (fun i => symm (ext _ (symm (unit i)) ?_ q)) p
  intro j
  rcases lt_trichotomy i j with h | rfl | h
  · exact lt i j h
  · rfl
  · exact symm (lt j i h)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle
