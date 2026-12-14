import Max.BackwardEuler.ImplicitEulerLossRelative
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Finite Laplace mixture for backward Euler

For a nonnegative eigenvalue `μ`, the substitution `x = exp(-s)` gives the Laplace
moment `∫ x in 0..1, x^(h*μ) = (1+h*μ)⁻¹`. The vector of moments belongs to the
convex hull of the moment curve on the open unit interval. Carathéodory's theorem
supplies common nodes for all coordinates. Every node `x` gives the finite duration
`-h log x`, so the same positive weights realize the full operator on its eigenbasis.
-/

namespace Max.LossRelative

open Set Matrix MeasureTheory
open scoped Matrix NNReal

set_option autoImplicit false
noncomputable section

section Barycenter

variable {D E : Type*} [TopologicalSpace D] [MeasurableSpace D]
  {μ : Measure D} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A supporting functional for the mean of a full-support continuous curve must be
constant on the curve. When the curve contains zero and spans, that forces it to vanish. -/
private theorem integral_mem_interior_of_span {g : D → E} (hg : Continuous g)
    (hgi : Integrable g μ) (hzero : 0 ∈ range g) (hspan : Submodule.span ℝ (range g) = ⊤) :
    (∫ x, g x ∂μ) ∈ interior (convexHull ℝ (range g)) := by
  have hfull : affineSpan ℝ (range g) = ⊤ := by
    apply SetLike.coe_injective
    calc
      (affineSpan ℝ (range g) : Set E) = Submodule.span ℝ (range g) := by
        simpa only [insert_eq_of_mem hzero] using affineSpan_insert_zero (k := ℝ) (range g)
      _ = (⊤ : AffineSubspace ℝ E) := by rw [hspan]; rfl
  by_contra hn
  obtain ⟨ℓ, hne, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ (range g)) hn (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hfull)
  have hconst : (fun x => ℓ (g x)) = (fun _ : D => ℓ (∫ x, g x ∂μ)) := by
    apply Measure.eq_of_ae_eq (μ := μ) _ (ℓ.continuous.comp hg) continuous_const
    apply (integral_eq_iff_of_ae_le (ℓ.integrable_comp hgi) (integrable_const _)
      (Filter.Eventually.of_forall fun x => hle _ (subset_convexHull _ _ (mem_range_self x)))).mp
    simp [ℓ.integral_comp_comm hgi]
  obtain ⟨a, ha⟩ := hzero
  have hz : ℓ (∫ x, g x ∂μ) = 0 := by simpa only [ha, map_zero] using (congrFun hconst a).symm
  have hker : Submodule.span ℝ (range g) ≤ LinearMap.ker ℓ.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact (congrFun hconst x).trans hz
  rw [hspan, top_le_iff] at hker
  apply hne
  ext v
  exact LinearMap.mem_ker.mp (hker.ge (Submodule.mem_top : v ∈ ⊤))

variable [OpensMeasurableSpace D]

/-- Translation into the span of the curve differences also covers repeated or constant coordinates. -/
private theorem integral_mem_convexHull_range {f : D → E} (a : D) (hf : Continuous f)
    (hfi : Integrable f μ) : (∫ x, f x ∂μ) ∈ convexHull ℝ (range f) := by
  let V := Submodule.span ℝ (range fun x => f x - f a)
  have hV (x : D) : f x - f a ∈ V := Submodule.subset_span (mem_range_self x)
  let g (x : D) : V := ⟨f x - f a, hV x⟩
  have hg : Continuous g := (hf.sub continuous_const).subtype_mk _
  have hgi : Integrable g μ := (hfi.sub (integrable_const (f a))).mono hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => le_rfl)
  have hgzero : g a = 0 := Subtype.ext (sub_self _)
  have hgspan : Submodule.span ℝ (range g) = ⊤ := (V.span_range_subtype_eq_top_iff hV).mpr rfl
  have hm := interior_subset (integral_mem_interior_of_span hg hgi ⟨a, hgzero⟩ hgspan)
  let A : V →ᵃ[ℝ] E := (AffineEquiv.constVAdd ℝ E (f a)).toAffineMap.comp V.subtype.toAffineMap
  have hAg : A ∘ g = f := funext fun x => by change f a + (f x - f a) = f x; abel
  have hAmean : A (∫ x, g x ∂μ) = ∫ x, f x ∂μ := by
    change f a + V.subtypeL (∫ x, g x ∂μ) = _
    rw [← V.subtypeL.integral_comp_comm hgi]
    change f a + (∫ x, f x - f a ∂μ) = _
    rw [integral_sub hfi (integrable_const _)]
    simp
  have himage := mem_image_of_mem A hm
  rwa [A.image_convexHull, ← range_comp, hAg, hAmean] at himage

end Barycenter

section Moments

variable {ι : Type*} [Fintype ι]

/-- The Laplace change of variables `x = exp(-s)` makes the resolvent multipliers
moments of uniform measure on the open unit interval. Both endpoints have zero mass. -/
private theorem resolvent_moments_mem_convexHull (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (fun i => (1 + u i)⁻¹) ∈ convexHull ℝ
      (range fun (x : Ioo (0 : ℝ) 1) i => (x : ℝ) ^ u i) := by
  let D := Ioo (0 : ℝ) 1
  let ν := Measure.comap ((↑) : D → ℝ) volume
  letI : IsProbabilityMeasure ν := ⟨by
    change (Measure.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ) volume) univ = 1
    rw [comap_subtype_coe_apply measurableSet_Ioo, image_univ, Subtype.range_coe, Real.volume_Ioo]
    norm_num⟩
  letI : ν.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  let f (x : D) (i : ι) : ℝ := (x : ℝ) ^ u i
  have hf : Continuous f := continuous_pi fun i =>
    (Real.continuous_rpow_const (hu i)).comp continuous_subtype_val
  have hfi : Integrable f ν := by
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    refine Filter.Eventually.of_forall fun x => (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
    intro i
    change ‖(x : ℝ) ^ u i‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg x.property.1.le _)]
    exact Real.rpow_le_one x.property.1.le x.property.2.le (hu i)
  have hm : (∫ x, f x ∂ν) = (fun i => (1 + u i)⁻¹) := by
    funext i
    let π : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    calc
      (∫ x, f x ∂ν) i = ∫ x, π (f x) ∂ν := (π.integral_comp_comm hfi).symm
      _ = ∫ x in Ioo (0 : ℝ) 1, x ^ u i :=
        integral_subtype_comap measurableSet_Ioo (fun x : ℝ => x ^ u i)
      _ = ∫ x in (0 : ℝ)..1, x ^ u i :=
        (setIntegral_congr_set Ioo_ae_eq_Ioc).trans (intervalIntegral.integral_of_le zero_le_one).symm
      _ = (1 + u i)⁻¹ := by
        rw [integral_rpow (Or.inl (lt_of_lt_of_le neg_one_lt_zero (hu i))),
          Real.zero_rpow (by linarith [hu i])]
        simp [add_comm]
  rw [← hm]
  exact integral_mem_convexHull_range (⟨1/2, by constructor <;> norm_num⟩ : D) hf hfi

end Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}

/-- A backward Euler step for a real positive semidefinite matrix is an exact convex
combination of at most `Fintype.card ι + 1` finite-duration flows of the same generator. -/
theorem implicitEuler_eq_finite_mix_exactFlow (hL : L.PosSemidef) (h : ℝ≥0) :
    ∃ (k : ℕ) (t : Fin k → ℝ≥0) (w : Fin k → ℝ), 0 < k ∧ k ≤ Fintype.card ι + 1 ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ implicitEuler L h = ∑ j, w j • exactFlow L (t j) := by
  classical
  let rate := hL.isHermitian.eigenvalues
  have hm := resolvent_moments_mem_convexHull (fun i => (h : ℝ) * rate i)
    (fun i => mul_nonneg h.coe_nonneg (hL.eigenvalues_nonneg i))
  obtain ⟨J, inst, z, w, listed, independent, positive, unitSum, combined⟩ :=
    eq_pos_convex_span_of_mem_convexHull hm
  letI := inst
  choose node hnode using fun j => listed (mem_range_self j)
  change ∀ j, (fun i => (node j : ℝ) ^ ((h : ℝ) * rate i)) = z j at hnode
  let t (j : J) : ℝ≥0 := ⟨(-Real.log (node j)) * (h : ℝ),
    mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (node j).property.1.le (node j).property.2.le))
      h.coe_nonneg⟩
  have moment (i : ι) :
      ∑ j, w j * Real.exp (-((t j : ℝ) * rate i)) = (1 + (h : ℝ) * rate i)⁻¹ := by
    have flow (j : J) : Real.exp (-((t j : ℝ) * rate i)) = z j i := by
      calc
        _ = (node j : ℝ) ^ ((h : ℝ) * rate i) := by
          rw [Real.rpow_def_of_pos (node j).property.1]
          congr 1
          change -((-Real.log (node j) * (h : ℝ)) * rate i) = _
          ring
        _ = z j i := congrFun (hnode j) i
    simp_rw [flow]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun combined i
  have same : implicitEuler L h = ∑ j, w j • exactFlow L (t j) := by
    apply hL.isHermitian.eigenvectorBasis.toBasis.ext
    intro i
    have eig : L.toEuclideanLin (hL.isHermitian.eigenvectorBasis i) =
        rate i • hL.isHermitian.eigenvectorBasis i :=
      WithLp.ofLp_injective 2 (hL.isHermitian.mulVec_eigenvectorBasis i)
    simp only [OrthonormalBasis.coe_toBasis, implicitEuler_apply_of_eigen hL h
      (hL.eigenvalues_nonneg i) eig, LinearMap.sum_apply, LinearMap.smul_apply,
      exactFlow_apply_of_eigen _ eig, smul_smul, ← Finset.sum_smul, moment]
    rfl
  have nonempty : 0 < Fintype.card J := Fintype.card_pos_iff.mpr (by
    by_contra! empty
    letI := empty
    simp at unitSum)
  have size : Fintype.card J ≤ Fintype.card ι + 1 := by
    have ambient := Submodule.finrank_le (vectorSpan ℝ (range z))
    rw [Module.finrank_pi] at ambient
    exact independent.card_le_finrank_succ.trans (Nat.add_le_add_right ambient 1)
  let e := (Fintype.equivFin J).symm
  exact ⟨Fintype.card J, t ∘ e, w ∘ e, nonempty, size, fun j => positive (e j),
    (e.sum_comp w).trans unitSum, same.trans (e.sum_comp (fun j => w j • exactFlow L (t j))).symm⟩

/-- The exact flow family contains a finite convex representation of every backward Euler step. -/
theorem implicitEuler_mem_convexHull_exactFlow (hL : L.PosSemidef) (h : ℝ≥0) :
    implicitEuler L h ∈ convexHull ℝ (range (exactFlow L)) := by
  obtain ⟨k, t, w, _, _, pos, unitSum, same⟩ := implicitEuler_eq_finite_mix_exactFlow hL h
  exact mem_convexHull_of_exists_fintype w (fun j => exactFlow L (t j)) (fun j => (pos j).le)
    unitSum (fun j => mem_range_self (t j)) same.symm

end

end Max.LossRelative

/-- info: 'Max.LossRelative.implicitEuler_eq_finite_mix_exactFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LossRelative.implicitEuler_eq_finite_mix_exactFlow

/-- info: 'Max.LossRelative.implicitEuler_mem_convexHull_exactFlow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LossRelative.implicitEuler_mem_convexHull_exactFlow
