import Max.Hypotheses.PolyMax.Realization.AngularRank.Parameters
import Max.Hypotheses.PolyMax.NeutralStability
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Rational approximation at fixed neutral strengths

Move a single parameter to avoid a zero dipole. Then choose a regular
configuration in the open set of distinct sites with nonzero dipole.
Local constancy of the full equilibrium count allows a final approximation
by rational parameters on the same circles.
-/

namespace Max.Hypotheses.PolyMax.Realization.AngularRank

open Electrostatics ExteriorStability Filter Topology MeasureTheory

set_option autoImplicit false

variable {N : ℕ} [NeZero N] {j : Fin N → Fin 3} {q t : Fin N → ℝ}

private theorem frequently_dipole (hj : ∀ i, j i ≠ 1) (hq : ∀ i, q i ≠ 0) (t : Fin N → ℝ) :
    ∃ᶠ r in 𝓝 t, (∑ i, q i • sites j r i) ≠ 0 := by
  by_contra! zero
  let i : Fin N := 0
  let move (s : ℝ) := Function.update t i s
  have cont : Continuous move :=
    (continuous_update (A := fun _ : Fin N => ℝ) i).comp
      ((show Continuous (fun _ : ℝ => t) from continuous_const).prodMk continuous_id)
  have near : Tendsto move (𝓝[≠] (t i)) (𝓝 t) := by
    simpa only [move, Function.update_eq_self] using
      (cont.tendsto (t i)).mono_left (nhdsWithin_le_nhds (s := {t i}ᶜ))
  obtain ⟨s, hs, ne⟩ := ((near.eventually zero).and self_mem_nhdsWithin).exists
  have diff : ∑ l, (q l • sites j (move s) l - q l • sites j t l) = 0 := by
    rw [Finset.sum_sub_distrib, hs, zero.self_of_nhds, sub_self]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at diff
  · have eq := smul_right_injective Space (hq i) (sub_eq_zero.mp diff)
    exact ne (Modes.point_injective (hj i).symm
      (by simpa only [sites, move, Function.update_self] using eq))
  intro l _ hl
  simp only [sites, move, Function.update_of_ne hl, sub_self]

/-- Generic regularity in the circle parameters gives rational
approximations with the same strengths and only regular equilibria. -/
theorem frequently_regular (hj : ∀ i, j i ≠ 1) (hq : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i = 0) (inj : Function.Injective (sites j t))
    (ae : ∀ᵐ r : Fin N → ℝ, Function.Injective (sites j r) →
      ∀ x, Equilibrium (sites j r) q x → Nondegenerate (sites j r) q x) :
    ∃ᶠ u in 𝓝 t, (∃ v : Fin N → ℚ, (fun i => (v i : ℝ)) = u) ∧
      Function.Injective (sites j u) ∧ (∑ i, q i • sites j u i) ≠ 0 ∧
      {x | Equilibrium (sites j u) q x}.Finite ∧
      ∀ x, Equilibrium (sites j u) q x → Nondegenerate (sites j u) q x := by
  have cont := (sites_smooth (n := 1) j).continuous
  have site (i) : Continuous (fun r => sites j r i) := (continuous_apply i).comp cont
  have moment : Continuous (fun r => ∑ i, q i • sites j r i) :=
    continuous_finsetSum _ fun i _ => continuous_const.smul (site i)
  have distinct {r} (hr : Function.Injective (sites j r)) :
      ∀ᶠ u in 𝓝 r, Function.Injective (sites j u) :=
    separate (g := fun i u => sites j u i) (fun i => (site i).continuousAt) hr
  have dense : DenseRange (fun (v : Fin N → ℚ) i => (v i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin N => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  rw [← frequently_frequently_nhds]
  refine ((frequently_dipole hj hq t).and_eventually (distinct inj)).mono ?_
  rintro r ⟨dip, hr⟩
  rw [← frequently_frequently_nhds]
  refine ((mem_closure_iff_frequently.mp (Measure.dense_of_ae ae r)).and_eventually
    ((distinct hr).and (moment.continuousAt.eventually_ne dip))).mono ?_
  rintro s ⟨reg, hs, nz⟩
  have stable := cont.continuousAt.eventually (neutral_stability hs hq mass nz (reg hs)).2
  refine ((mem_closure_iff_frequently.mp (dense s)).and_eventually
    ((distinct hs).and ((moment.continuousAt.eventually_ne nz).and stable))).mono ?_
  rintro u ⟨rat, hu, good, fin, _, regular⟩
  exact ⟨rat, hu, good, fin, regular⟩

end Max.Hypotheses.PolyMax.Realization.AngularRank
