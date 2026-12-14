import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Critical parameters in a local zero chart

Extend coordinates on the kernel of the full derivative to a map L.
Then (L,F) is a local chart even if neither partial derivative is onto.
-/

namespace Max.Hypotheses.Electrostatics.ParameterRegularity

set_option autoImplicit false
open Filter Topology ContinuousLinearMap

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def Critical (g : P → P) (t : P) : Prop :=
  DifferentiableAt ℝ g t ∧ ¬ Function.Injective (fderiv ℝ g t)

private theorem chart_linear [FiniteDimensional ℝ P] [FiniteDimensional ℝ V]
    (D : P × V →L[ℝ] V) (onto : Function.Surjective D) :
    ∃ L : P × V →L[ℝ] P, Function.Injective (L.prod D) := by
  have rank := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_prod] at rank
  let e := LinearEquiv.ofFinrankEq (LinearMap.ker D.toLinearMap) P (R := ℝ) (by omega)
  obtain ⟨L, hL⟩ := e.toLinearMap.exists_extend
  refine ⟨L.toContinuousLinearMap, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro z hz
  let k : LinearMap.ker D.toLinearMap := ⟨z, congrArg Prod.snd hz⟩
  have he : L z = e k := LinearMap.congr_fun hL k
  have zero : e k = 0 := he.symm.trans (congrArg Prod.fst hz)
  exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp zero)

variable {F : P → V → V} {z : P × V}

private theorem project {L : P × V →L[ℝ] P} {g : P × V → P × V}
    (hc : DifferentiableAt ℝ (Function.uncurry F) z)
    (hg : DifferentiableAt ℝ g (L z, F z.1 z.2))
    (left : ∀ᶠ w in 𝓝 z, g (L w, F w.1 w.2) = w)
    (hz : F z.1 z.2 = 0) (bad : ¬ Function.Injective (fderiv ℝ (F z.1) z.2)) :
    let π := fun t => (g (t, 0)).1
    π (L z) = z.1 ∧ Critical π (L z) := by
  let D := fderiv ℝ (Function.uncurry F) z
  have hd : HasFDerivAt (fun w => (L w, F w.1 w.2)) (L.prod D) z :=
    L.hasFDerivAt.prodMk hc.hasFDerivAt
  have inverse := (hg.hasFDerivAt.comp z hd).congr_of_eventuallyEq
    (f₁ := id) (EventuallyEq.symm left)
  have hinv := inverse.unique (hasFDerivAt_id z)
  have hsp : fderiv ℝ (F z.1) z.2 = D.comp (inr ℝ P V) := by
    have hi := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact (hc.hasFDerivAt.comp z.2 hi).fderiv
  have base := left.self_of_nhds
  rw [hz] at base hg hinv
  have hπ := (hg.hasFDerivAt.comp (L z) ((hasFDerivAt_id (L z)).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (0 : V) (L z)))).fst
  refine ⟨congrArg Prod.fst base, hπ.differentiableAt, ?_⟩
  simp only [Function.comp_def, id_eq] at hπ
  rw [hπ.fderiv]
  intro inj
  apply bad
  rw [hsp]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have h : fderiv ℝ g (L z, 0) (L (0, v), D (0, v)) = (0, v) :=
    DFunLike.congr_fun hinv (0, v)
  change D (0, v) = 0 at hv
  rw [hv] at h
  have hl : L (0, v) = 0 := inj (by rw [map_zero]; exact congrArg Prod.fst h)
  rw [hl, show ((0 : P), (0 : V)) = 0 from rfl, map_zero] at h
  exact congrArg Prod.snd h.symm

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ V]

theorem local_chart (hc : ContDiffAt ℝ 1 (Function.uncurry F) z)
    (onto : Function.Surjective (fderiv ℝ (Function.uncurry F) z)) :
    ∃ π : P → P, ∀ᶠ w in 𝓝 z, F w.1 w.2 = 0 →
      ¬ Function.Injective (fderiv ℝ (F w.1) w.2) → w.1 ∈ π '' {t | Critical π t} := by
  haveI := FiniteDimensional.complete ℝ P
  haveI := FiniteDimensional.complete ℝ V
  let D := fderiv ℝ (Function.uncurry F) z
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨L, inj⟩ := chart_linear D onto
  let A := ContinuousLinearEquiv.ofBijective (L.prod D) (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  let ψ := fun w : P × V => (L w, F w.1 w.2)
  have smooth : ContDiffAt ℝ 1 ψ z := L.contDiff.contDiffAt.prodMk hc
  have deriv : HasFDerivAt ψ (A : P × V →L[ℝ] P × V) z := L.hasFDerivAt.prodMk hd
  let g := smooth.localInverse deriv one_ne_zero
  have left : ∀ᶠ w in 𝓝 z, g (ψ w) = w :=
    (smooth.hasStrictFDerivAt' deriv one_ne_zero).eventually_left_inverse
  refine ⟨fun t => (g (t, 0)).1, ?_⟩
  filter_upwards [hc.eventually (by simp), smooth.continuousAt.eventually
    ((smooth.to_localInverse deriv one_ne_zero).eventually (by simp)), left.eventually_nhds]
    with w hw hg hl hz bad
  have h := project (F := F) (L := L) (g := g) (hw.differentiableAt one_ne_zero)
    (hg.differentiableAt one_ne_zero) hl hz bad
  exact ⟨L w, h.2, h.1⟩

end Max.Hypotheses.Electrostatics.ParameterRegularity
