import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Initial energy growth for strong Bloch trajectories and the real conjugate pair. -/

namespace Navier.Stokes3Analytic.TransientGain

open Filter Set
open scoped Topology

/-- The ratio is unchanged by a constant physical factor in the kinetic energy. -/
noncomputable def energyRatio {E : Type*} [Norm E] (u w : E) : ℝ :=
  ‖u‖ ^ 2 / ‖w‖ ^ 2

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- The strong-domain part of the supplied positive-time evolution. -/
structure StrongEvolution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  domain : Submodule ℂ E
  generator : domain →ₗ[ℂ] E
  evolve : ℝ → E →L[ℂ] E
  initial : ∀ w : E, evolve 0 w = w
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ w : E, evolve (s + t) w = evolve s (evolve t w)
  strong : ∀ w : domain,
    HasDerivWithinAt (fun t => evolve t w) (generator w) (Ici (0 : ℝ)) 0

/-- Differentiating the normalized squared physical norm along a strong trajectory. -/
theorem energyRatio_hasDerivWithinAt {u : ℝ → E} {w v : E} (hu : u 0 = w)
    (hderiv : HasDerivWithinAt u v (Ici (0 : ℝ)) 0) :
    HasDerivWithinAt (fun t => energyRatio (u t) w)
      (2 * (inner ℂ w v).re / ‖w‖ ^ 2) (Ici (0 : ℝ)) 0 := by
  change HasDerivWithinAt (fun t => ‖u t‖ ^ 2 / ‖w‖ ^ 2)
    (2 * RCLike.re (inner ℂ w v) / ‖w‖ ^ 2) (Ici (0 : ℝ)) 0
  simpa only [hu, real_inner_eq_re_inner ℂ] using hderiv.norm_sq.div_const (‖w‖ ^ 2)

/-- A positive right derivative gives strict increase from the initial value for
    all sufficiently small positive times. -/
theorem eventually_gt_initial {f : ℝ → ℝ} {d : ℝ}
    (hderiv : HasDerivWithinAt f d (Ici (0 : ℝ)) 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have hright := hderiv.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hright
  filter_upwards [hslope (Ioi_mem_nhds hd), self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hs ht
  change 0 < slope f 0 t at hs
  rw [slope_def_field, sub_zero] at hs
  exact sub_pos.mp ((div_pos_iff_of_pos_right (mem_Ioi.mp ht)).mp hs)

/-- A strict positive form witness yields gain above one inside every positive horizon. -/
theorem exists_energyRatio_gt_one {u : ℝ → E} {w v : E} (hw : w ≠ 0) (hu : u 0 = w)
    (hderiv : HasDerivWithinAt u v (Ici (0 : ℝ)) 0)
    (hform : 0 < (inner ℂ w v).re) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T, 1 < energyRatio (u t) w := by
  have hnorm : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) _
  have hrate : 0 < 2 * (inner ℂ w v).re / ‖w‖ ^ 2 :=
    div_pos (mul_pos (by norm_num) hform) hnorm
  have hzero : energyRatio (u 0) w = 1 := by rw [hu, energyRatio, div_self hnorm.ne']
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T :=
    nhdsWithin_le_nhds (Iio_mem_nhds hT)
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) T ∧ 1 < energyRatio (u t) w := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall,
      eventually_gt_initial (energyRatio_hasDerivWithinAt hu hderiv) hrate] with t ht hlt hgrow
    exact ⟨⟨ht, hlt⟩, hzero ▸ hgrow⟩
  exact hevent.exists

end Evolution

section Pair

variable {EPlus EMinus F : Type*}
  [NormedAddCommGroup EPlus] [InnerProductSpace ℂ EPlus]
  [NormedAddCommGroup EMinus] [InnerProductSpace ℂ EMinus]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable (plus : EPlus →ₗᵢ[ℂ] F) (minus : EMinus →ₗᵢ[ℂ] F)
  (C : EPlus ≃ₛₗᵢ[starRingEnd ℂ] EMinus)

/-- Real-pair synthesis from two averaged orthogonal embeddings on the 1920-volume torus. -/
noncomputable def physicalPair (z : EPlus) : F :=
  ((Real.sqrt 1920 / 2 : ℝ) : ℂ) • (plus z + minus (C z))

theorem physicalPair_norm_sq
    (horth : ∀ x y, inner ℂ (plus x) (minus y) = 0) (z : EPlus) :
    ‖physicalPair plus minus C z‖ ^ 2 = 960 * ‖z‖ ^ 2 := by
  rw [physicalPair, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg 1920) (by norm_num)),
    norm_add_sq (𝕜 := ℂ), horth, map_zero,
    plus.norm_map, minus.norm_map, C.norm_map, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- The pair is real for ambient field conjugation that exchanges the two sectors. -/
theorem physicalPair_conj_fixed (K : F ≃ₛₗᵢ[starRingEnd ℂ] F)
    (hK : Function.Involutive K) (hexchange : ∀ z, K (plus z) = minus (C z)) (z : EPlus) :
    K (physicalPair plus minus C z) = physicalPair plus minus C z := by
  have hback : K (minus (C z)) = plus z := by rw [← hexchange, hK]
  rw [physicalPair, map_smulₛₗ, map_add, hexchange, hback, add_comm (minus (C z)),
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]

theorem conjugate_energyRatio (u w : EPlus) :
    energyRatio (C u) (C w) = energyRatio u w := by
  rw [energyRatio, energyRatio, C.norm_map, C.norm_map]

theorem physicalPair_energyRatio
    (horth : ∀ x y, inner ℂ (plus x) (minus y) = 0) (u w : EPlus) :
    energyRatio (physicalPair plus minus C u) (physicalPair plus minus C w) = energyRatio u w := by
  rw [energyRatio, energyRatio, physicalPair_norm_sq plus minus C horth u,
    physicalPair_norm_sq plus minus C horth w, mul_div_mul_left _ _ (by norm_num : (960 : ℝ) ≠ 0)]


noncomputable local instance : InnerProductSpace ℝ EPlus := InnerProductSpace.complexToReal

theorem physicalPair_energyRatio_hasDerivWithinAt
    (horth : ∀ x y, inner ℂ (plus x) (minus y) = 0)
    {u : ℝ → EPlus} {w v : EPlus} (hu : u 0 = w)
    (hderiv : HasDerivWithinAt u v (Ici (0 : ℝ)) 0) :
    HasDerivWithinAt
      (fun t => energyRatio (physicalPair plus minus C (u t)) (physicalPair plus minus C w))
      (2 * (inner ℂ w v).re / ‖w‖ ^ 2) (Ici (0 : ℝ)) 0 := by
  refine (energyRatio_hasDerivWithinAt hu hderiv).congr_of_mem (fun _ _ => ?_) (by simp)
  exact physicalPair_energyRatio plus minus C horth _ _

/-- Conjugate evolution preserves the positive-sector gain in both fibres and in their
    physical synthesis, at the same positive time. -/
theorem StrongEvolution.exists_paired_gain
    (flowPlus : StrongEvolution EPlus) (flowMinus : StrongEvolution EMinus)
    (horth : ∀ x y, inner ℂ (plus x) (minus y) = 0)
    (hconj : ∀ t, 0 ≤ t → ∀ z, flowMinus.evolve t (C z) = C (flowPlus.evolve t z))
    (w : flowPlus.domain) (hw : (w : EPlus) ≠ 0)
    (hform : 0 < (inner ℂ (w : EPlus) (flowPlus.generator w)).re)
    {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T,
      1 < energyRatio (flowPlus.evolve t w) (w : EPlus) ∧
      1 < energyRatio (flowMinus.evolve t (C w)) (C w) ∧
      1 < energyRatio (physicalPair plus minus C (flowPlus.evolve t w))
        (physicalPair plus minus C (w : EPlus)) := by
  obtain ⟨t, ht, hgain⟩ :=
    exists_energyRatio_gt_one hw (flowPlus.initial w) (flowPlus.strong w) hform hT
  refine ⟨t, ht, hgain, ?_, ?_⟩
  · rwa [hconj t ht.1.le, conjugate_energyRatio]
  · rwa [physicalPair_energyRatio plus minus C horth]

end Pair

end Navier.Stokes3Analytic.TransientGain
