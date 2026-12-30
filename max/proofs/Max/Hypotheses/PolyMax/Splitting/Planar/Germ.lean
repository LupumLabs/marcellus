import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Profile
import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Samples
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # A single horizontal translation scale for every planar germ

A shear removes one horizontal coefficient from the vertical component.
The remaining terms determine a separate vertical scale and a unique
mixed term. Its degree in the first coordinate differs from the two
degrees controlling the horizontal and central faces. All limits hold
jointly for moving test points, with arbitrary fixed weights.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {F B : ℝ × ℝ → ℝ} {k K : ℕ}

/-- The profile is chosen before the weights, the amplitude and the
continuous corrections. In particular a finite collection of germs
can all use the same physical translation scale. -/
theorem Prepared.profile (h : Prepared F B k K) : ∃ P : Profile k K, Limits F B P := by
  obtain ⟨O⟩ := h.orders
  obtain ⟨g,an,ne,factor⟩ :=
    (analytic_coef h.second O.r).analyticOrderAt_eq_natCast.mp O.finite
  simp only [sub_zero,smul_eq_mul] at factor
  let root (t : ℝ) := t ^ (O.u : ℝ)⁻¹
  have pos (t : ℝ) (ht : 0 < t) : 0 < root t := Real.rpow_pos_of_pos ht _
  have lim : Tendsto root (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).rpow_const_nhds_zero
        (inv_pos.mpr (by exact_mod_cast O.u_pos))
  have right : Tendsto root (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.mono self_mem_nhdsWithin pos⟩
  have cancel {t : ℝ} (ht : 0 < t) : root t ^ O.u = t :=
    Real.rpow_inv_natCast_pow ht.le O.u_pos.ne'
  let P : Profile k K :=
    ⟨O.L,O.r,O.s,coef F k 0,g 0,coef B O.L 0,fun t => root t ^ O.v,fun t => root t ^ O.d,
      O.k_lt,O.L_le,O.r_lt,O.r_ne,O.s_pos,h.leading,ne,O.last,
      fun t ht => pow_pos (pos t ht) _,fun t ht => pow_pos (pos t ht) _,
      by simpa only [zero_pow O.v_pos.ne'] using lim.pow O.v,
      by simpa only [zero_pow O.d_pos.ne'] using lim.pow O.d⟩
  have args {V : Type} [TopologicalSpace V] (x : V) :
      Tendsto (fun z : ℝ × V => root z.1) (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝[>] 0) :=
    right.comp tendsto_fst
  have positive {V : Type} [TopologicalSpace V] (x : V) :
      ∀ᶠ z : ℝ × V in 𝓝[>] 0 ×ˢ 𝓝 x, 0 < z.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  refine ⟨P,?_⟩
  constructor
  · intro w m C c X Y
    have coord : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (X,Y)) (𝓝 (X,Y)) := tendsto_snd
    apply (O.first_limit h w m c (args (X,Y))
      coord.fst_nhds coord.snd_nhds).congr'
    filter_upwards [positive (X,Y)] with z hz
    simp only [cancel hz,P]
  · intro w m C c X Y
    have coord : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (X,Y)) (𝓝 (X,Y)) := tendsto_snd
    apply (O.second_limit h an.continuousAt factor w m c (args (X,Y))
      coord.fst_nhds coord.snd_nhds).congr'
    filter_upwards [positive (X,Y)] with z hz
    simp only [cancel hz,P]
  · intro w m C c X
    have coord : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 X) (𝓝 X) := tendsto_snd
    apply (O.center_limit h w m c (args X) coord).congr'
    filter_upwards [positive X] with z hz
    simp only [cancel hz,P]

end
end Max.Hypotheses.PolyMax.Germ
