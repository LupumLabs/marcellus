import Max.Hypotheses.Electrostatics.KernelEnvelope
import Max.Hypotheses.Electrostatics.KernelGenerators
import Mathlib.Data.List.FinRange

/-! # Weighted rotation words on the sphere

The analytic family acts on point evaluations. Its mixed derivative
applies the last generator first, so reverse the requested word once.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

open MeasureTheory Module Real

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n d L : ℕ}

private def area (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  let σ := (volume : Measure V).toSphere
  (σ Set.univ)⁻¹ • σ

private def point (dim : finrank ℝ V = 3) (n : ℕ) (x : Metric.sphere (0 : V) 1) :
    restrictions V n →L[ℝ] ℝ := by
  haveI := (restrictions_dimension dim n).1
  exact ((LinearMap.proj ⟨x.val, by simp⟩).domRestrict (restrictions V n)).toContinuousLinearMap

private theorem norm_point (dim : finrank ℝ V = 3) (n : ℕ) (f : restrictions V n) :
    √(∫ x, (point dim n x f)^2 ∂area V) = ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg f), ← real_inner_self_eq_norm_sq]
  simp only [sq]
  rfl

private theorem point_L2 (dim : finrank ℝ V = 3) (n : ℕ) (f : restrictions V n) :
    MemLp (fun x => point dim n x f) 2 (area V) ∧
    √(∫ x, (point dim n x f)^2 ∂area V) ≤ ‖f‖ := by
  refine ⟨?_, (norm_point dim n f).le⟩
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  obtain ⟨_, a, ha, rfl⟩ := f
  apply MemLp.smul_measure _ (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)))
  exact ((continuous_of_mem ha).comp continuous_subtype_val).memLp_of_hasCompactSupport
    (.of_compactSpace _)

private theorem fold_word {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Fin 4 → E →L[ℝ] E) (w : List (Fin 4)) (h : E) :
    (List.finRange w.reverse.length).foldr (fun i u => A (w.reverse.get i) u) h =
      word (fun i => (A i).toLinearMap) w h := by
  rw [← List.foldr_map (f := w.reverse.get) (g := fun i v => A i v), List.map_get_finRange, List.foldr_reverse]
  induction w generalizing h with
  | nil => rfl
  | cons i l ih => exact ih _

private theorem attenuation (t : ℝ) (L : ℕ) :
    √(Real.exp (-t)^L) = Real.exp (-(t*L)/2) := by
  rw [← Real.exp_nat_mul, Real.sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  ring

/-- The scalar half-identity acts only on h. The rotations act on both
factors. Their complex product therefore has the growth of Fh. -/
theorem weighted_word (dim : finrank ℝ V = 3) {t : ℝ} (ht : 0 < t)
    (width : d + 3 ≤ 3*L) (F : restrictions V d) (h : restrictions V L)
    (bF : ∀ x, 0 ≤ F.val x ∧ F.val x ≤ 1) (bh : ‖h‖ ≤ 4)
    (small : ‖product F h‖ ≤ 3 * √(Real.exp (-t)^L))
    (w : List (Fin 4)) (hw : 0 < w.length) :
    ‖product F (word (fun i => (generator dim L i).toLinearMap) w h)‖ ≤
      4 * (100 * (w.length : ℝ) / t) ^ w.length * Real.exp (-(t*L)/8) := by
  let a := w.reverse.length
  let ρ := t / (100 * a)
  have ha : 0 < a := by simpa [a] using hw
  have hr : 0 < ρ := by unfold ρ; positivity
  let B (i : Fin a) := if w.reverse.get i = 0 then 0 else generator dim d (w.reverse.get i)
  let C (i : Fin a) := generator dim L (w.reverse.get i)
  let D (i : Fin a) := generator dim (d+L) (w.reverse.get i)
  obtain ⟨P, pmax, pmem, pnorm⟩ := family_envelope _ (point_L2 dim (d+L)) D
    (fun i => generator_bound dim _ _) (show 0 ≤ 2*ρ by positivity) (product F h)
  obtain ⟨M, mmax, mmem, mnorm⟩ := family_envelope _ (point_L2 dim L) C
    (fun i => generator_bound dim _ _) (show 0 ≤ 2*ρ by positivity) h
  have hg : (↑(d+L : ℕ) + 1 : ℝ) + 2*(L+1 : ℝ) ≤ 6*L := by
    have h' : (d : ℝ) + 3 ≤ 3*L := by exact_mod_cast width
    push_cast
    linarith
  have p : √(∫ x, P x ^ 2 ∂area V) ≤
      3 * Real.exp (2*a*ρ*(↑(d+L : ℕ)+1) - t*L/2) := by
    rw [attenuation] at small
    refine pnorm.trans ((mul_le_mul_of_nonneg_left small (exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, mul_comm _ (3:ℝ), mul_assoc, ← exp_add]
    congr 2
    ring
  have m : √(∫ x, M x ^ 2 ∂area V) ≤ 4 * Real.exp (2*a*ρ*(L+1)) := by
    refine mnorm.trans ((mul_le_mul_of_nonneg_left bh (exp_pos _).le).trans_eq ?_)
    rw [mul_comm _ (4:ℝ)]
    congr 2
    ring
  have e := weighted_word_of_growth ha ht hg (show ρ = _ from rfl)
    (fun x => analytic_family (point dim d x) B F)
    (fun x => analytic_family (point dim L x) C h)
    (fun x => by
      rw [family_zero, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_of_nonneg (bF ⟨x.val, by simp⟩).1).trans_le (bF _).2)
    (fun x z hz => by
      rw [← family_mul (point dim d x) (point dim L x) (point dim (d+L) x) B C D product
        (fun _ _ => rfl) (fun i => generator_product dim (w.reverse.get i))]
      exact pmax x z hz)
    mmax pmem mmem p m
    (family_measurable _ (fun f => (point_L2 dim d f).1.aestronglyMeasurable) B F 0)
    (family_measurable _ (fun f => (point_L2 dim L f).1.aestronglyMeasurable) C h)
  have est := e.2
  simp only [family_zero, wordDeriv_family, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at est
  rw [← fold_word (generator dim L) w h, ← norm_point dim]
  simpa only [a, List.length_reverse] using! est

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy
