import Max.Hypotheses.PolyMax.Splitting.Planar.Transverse
import Max.Hypotheses.PolyMax.Splitting.RegularSection
import Max.Hypotheses.PolyMax.Energy.RootTest.Dimension
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Critical normal directions have negligible image in the plane

The derivative in the normal direction is itself an analytic field
with symmetric trace-free derivative. If it is nonzero somewhere, its
zero set has Hausdorff dimension at most one. This accounts for the
points not covered by joint transversality.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Electrostatics Filter Topology MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x n : Space} {k : ℕ} {E : Submodule ℝ Space}

open Energy.RootTest

private theorem finite_jet {G : Space → Space} (an : ∀ y, AnalyticAt ℝ G y)
    (nonzero : ∃ v, G v ≠ 0) (y : Space) : ∃ j, iteratedFDeriv ℝ j G y ≠ 0 := by
  by_contra! flat
  obtain ⟨p,r,hp⟩ := an y
  have vanish : G =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Metric.eball_mem_nhds y hp.r_pos] with z hz
    have zero (j : ℕ) : p j (fun _ => z - y) = 0 := by
      have eq := hp.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin j => z - y)
      rw [flat,ContinuousMultilinearMap.zero_apply,Finset.sum_const, Finset.card_univ] at eq
      rw [← Nat.cast_smul_eq_nsmul ℝ] at eq
      exact (smul_eq_zero.mp eq.symm).resolve_left (by positivity)
    have h := hp.hasSum_sub hz
    simp only [zero] at h
    exact h.unique (hasSum_zero)
  obtain ⟨v,hv⟩ := nonzero
  have all : AnalyticOnNhd ℝ G Set.univ := fun z _ => an z
  exact hv (all.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ y) vanish (Set.mem_univ v))

private theorem thin (a : Principal f x H k) (hn : H n ≠ 0) :
    dimH {y | fderiv ℝ H y n = 0} ≤ 1 := by
  have an (y) : AnalyticAt ℝ (direction H n) y :=
    ((ContinuousLinearMap.apply ℝ Space n).analyticAt _).comp (a.analytic y).fderiv
  have nz : direction H n n ≠ 0 := by
    change fderiv ℝ H n n ≠ 0
    rw [a.euler]
    exact smul_ne_zero (show (k : ℝ) ≠ 0 by exact_mod_cast a.pos.ne') hn
  have con (y) : Constraints (fderiv ℝ (direction H n) y) :=
    inherit_constraints (a.analytic y) (Eventually.of_forall fun z => ⟨a.symm z,a.trace z⟩) n
  exact dimH_le_one (f := direction H n) (fun _ h => h) (fun y _ => an y)
    (fun _ _ => Eventually.of_forall fun z => (con z).symm)
    (fun _ _ => Eventually.of_forall fun z => (con z).tr)
    (fun y _ => finite_jet an ⟨n,nz⟩ y)

theorem regular (a : Principal f x H k) (plane : E = (ℝ ∙ n)ᗮ)
    (dim : Module.finrank ℝ E = 2) (hn : H n ≠ 0) :
    ∀ᵐ b : E, ∀ y, H y = b → Function.Bijective (fderiv ℝ H y) := by
  let G := E.orthogonalProjectionOnto ∘ H
  let S := {y | fderiv ℝ H y n = 0}
  have c : ContDiffOn ℝ 1 G Set.univ := fun y _ =>
    (E.orthogonalProjectionOnto.contDiff.contDiffAt.comp y (a.analytic y).contDiffAt).contDiffWithinAt
  have hd : dimH (G '' S) ≤ 1 :=
    (c.dimH_image_le convex_univ (Set.subset_univ S)).trans (thin a hn)
  have null : volume (G '' S) = 0 := by
    refine measure_zero_of_dimH_lt (d := (Module.finrank ℝ E : NNReal))
      ?_ (hd.trans_lt ?_)
    · rw [NNReal.coe_natCast]
      exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
    rw [dim]
    norm_num
  filter_upwards [transverse a plane,measure_eq_zero_iff_ae_notMem.mp null] with b reg outside y hit
  refine reg y hit (fun zero => outside ⟨y,zero,?_⟩)
  simp [G,hit]

end
end Max.Hypotheses.PolyMax.PlaneTarget
