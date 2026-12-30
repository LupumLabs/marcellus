import Max.Hypotheses.PolyMax.Sheet.Selective.Support
import Max.Hypotheses.PolyMax.Realization.Pair
import Max.Hypotheses.PolyMax.Realization.Normalized

/-! # Transport of a cancelling background under inversion

The virtual support depends on the reciprocal cluster centers. A power
of the squared distance to the inner center clears each transformed
moment. The resulting physical weights tend to the original ones as
the centers approach zero and infinity.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Selective

open Electrostatics Realization Inversion Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {N D : ℕ} {p : Fin N → Space} {w : Fin N → ℝ} {a : ℝ}

private def denom (z y : Space) := 1 + ‖z‖^2 - 2 * ⟪z,y⟫

private def numerator (a : ℝ) (x y : Space) :=
  radius a ^ 2 * ⟪x,Inversion.flip (y - a • e)⟫ + ⟪x,a • e⟫ * denom (a • e) y

private theorem denom_affine (z : Space) : denom z ∈ SpherePolynomial.affine Space := by
  refine ⟨1 + ‖z‖^2, (-2 : ℝ) • (innerSL ℝ z).toLinearMap,fun y => ?_⟩
  simp [denom,sub_eq_add_neg]

private theorem numerator_affine (a : ℝ) (x : Space) :
    numerator a x ∈ SpherePolynomial.affine Space := by
  let l := (innerSL ℝ x).toLinearMap.comp Inversion.flip.toLinearEquiv.toLinearMap
  have h : (fun y => ⟪x,Inversion.flip (y - a • e)⟫) ∈ SpherePolynomial.affine Space := by
    refine ⟨-l (a • e),l,fun y => ?_⟩
    change l (y - a • e) = _
    rw [map_sub, sub_eq_neg_add]
  exact (SpherePolynomial.affine Space).add_mem
    ((SpherePolynomial.affine Space).smul_mem (radius a ^ 2) h)
    ((SpherePolynomial.affine Space).smul_mem ⟪x,a • e⟫ (denom_affine _))

private theorem denom_value {y : Space} (hy : ‖y‖ = 1) (z : Space) :
    denom z y = dist y z ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, hy, one_pow, real_inner_comm, denom]
  ring

private theorem numerator_value (ha : 0 < a) (h1 : a < 1) (x : Space)
    {y : Space} (hy : ‖y‖ = 1) :
    numerator a x y = dist y (a • e) ^ 2 * ⟪x,J a y⟫ := by
  have ne : y ≠ a • e := by
    intro eq
    rw [eq,norm_axis ha] at hy
    exact h1.ne hy
  rw [numerator,denom_value hy,← K_eq_J ha h1 hy, K_apply, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hK,div_pow]
  have nd := dist_ne_zero.mpr ne
  field_simp

/-- The virtual rule before the common chart factor is applied. -/
def transport (D : ℕ) (p : Fin N → Space) (w : Fin N → ℝ) (a : ℝ) (i : Fin N) :=
  w i * (dist (p i) (a • e)^2)^D

theorem Cancels.transformed (cancel : Cancels p w D) (unit : ∀ i, ‖p i‖ = 1)
    (ha : 0 < a) (h1 : a < 1) (x : Space) (k : ℕ) (hk : k ≤ D) :
    ∑ i, transport D p w a i * ⟪x,J a (p i)⟫^k = 0 := by
  rw [← cancel _ (denom_affine (a • e)) _ (numerator_affine a x) k hk]
  refine sum_congr rfl fun i _ => ?_
  rw [transport,denom_value (unit i), numerator_value ha h1 x (unit i), mul_pow,
    ← mul_assoc _ _ (⟪x,J a (p i)⟫^k), ← pow_add, Nat.sub_add_cancel hk,mul_assoc]

private theorem background_limit (unit : ∀ i, ‖p i‖ = 1) (D : ℕ) (w : Fin N → ℝ) :
    Tendsto (fun a => weights a p (transport D p w a)) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have limDist : Tendsto (fun a : ℝ => dist (p i) (a • e)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have c : ContinuousAt (fun a : ℝ => dist (p i) (a • e)) 0 := by fun_prop
    simpa [unit] using c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have rad : Tendsto radius (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have c : ContinuousAt radius 0 := by unfold radius; fun_prop
    simpa [radius] using c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have f : Tendsto (fun a => w i * (dist (p i) (a • e)^2)^D / hK a (p i))
      (𝓝[>] (0 : ℝ)) (𝓝 (w i)) := by
    simpa [hK,Pi.div_def] using (tendsto_const_nhds (x := w i) |>.mul ((limDist.pow 2).pow D)).div
      (rad.div limDist one_ne_zero) (by norm_num)
  apply f.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [weights,transport,hK_eq_hJ ha (unit i)]

/-- Clusters at both reciprocal centers can be obtained with strengths
in any open neighborhood of the prescribed background. -/
theorem Cancels.pair_near (cancel : Cancels p w D) (sites : RationalSites p)
    (cover : Covered p D) {W : Set (Fin N → ℝ)} (openW : IsOpen W) (base : w ∈ W) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ U V : Set Space, U ∈ 𝓝 (a • e) → V ∈ 𝓝 (a⁻¹ • e) →
      ∃ q ∈ W, Cluster p q D U ∧ Cluster p q D V := by
  obtain ⟨t,realize⟩ := pair_clusters D
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds, (background_limit sites.unit D w).eventually (openW.mem_nhds base)]
    with a ha h1 inside U V hu hv
  obtain ⟨F,eq,mass⟩ := (cover.invert ha h1).signed ((J_injective ha h1).comp sites.inj)
    (fun i => J_unit ha h1 (sites.unit i)) t
  let q (δ s : ℝ) := transport D p w a + δ • mix D t F.mass F.w F.v s
  have cont : Continuous (fun z : ℝ × ℝ => weights a p (q z.1 z.2)) := by
    refine continuous_pi fun i => ?_
    unfold weights q mix
    fun_prop
  have h : weights a p (q 0 0) ∈ W := by
    simp only [q, zero_smul, add_zero]
    exact inside
  obtain ⟨δ,hδ,good⟩ : ∃ δ : ℝ, 0 < δ ∧ weights a p (q δ 0) ∈ W := by
    have c : Continuous (fun δ => weights a p (q δ 0)) :=
      cont.comp (continuous_id.prodMk continuous_const)
    have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    exact (pos.and ((c.continuousAt.eventually (openW.mem_nhds h)).filter_mono
      nhdsWithin_le_nhds)).exists
  have smooth : ContDiffAt ℝ 2 (q δ) 0 := by unfold q mix; fun_prop
  have moments (s : ℝ) (x : Space) (k : ℕ) (hk : k ≤ D) :
      ∑ i, q δ s i * ⟪x,F.p i⟫^k =
        δ * ∑ i, mix D t F.mass F.w F.v s i * ⟪x,F.p i⟫^k := by
    simp only [eq, Function.comp_apply, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul,add_mul,
      sum_add_distrib,cancel.transformed sites.unit ha h1 x k hk,zero_add, mul_assoc,← mul_sum]
  obtain ⟨profile,zero⟩ := F.normalized (p := fun _ => F.p) hδ contDiffAt_const smooth
    (Eventually.of_forall fun _ => F.unit) (Eventually.of_forall moments)
  have pair := realize ha h1 (p := fun _ => p) (u := fun _ => F.p) continuousAt_const
    (Eventually.of_forall fun _ => sites.unit) profile (Eventually.of_forall fun _ => eq)
    (zero.trans mass) hu hv
  have c : Continuous (fun s => weights a p (q δ s)) :=
    cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨s,cl,qmem⟩ := (pair.and ((c.continuousAt.eventually (openW.mem_nhds good)).filter_mono
    nhdsWithin_le_nhds)).exists
  exact ⟨_,qmem,cl⟩

end
end Max.Hypotheses.PolyMax.Sheet.Selective
