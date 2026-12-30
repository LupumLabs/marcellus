import Max.Hypotheses.PolyMax.Splitting.Winding
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Splitting near a simple complex root of a limiting polynomial

The perturbing maps may be nonholomorphic. Only a moving-point limit
away from parameter zero and continuity on nearby disks are needed.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Splitting

open Filter Topology Metric Asymptotics

set_option autoImplicit false
noncomputable section

/-- The first coordinate is the scale. -/
def punctured (z : ℂ) : Filter (ℝ × ℂ) := 𝓝[{w | w.1 ≠ 0}] (0,z)

theorem first (z : ℂ) : Tendsto Prod.fst (punctured z) (𝓝[≠] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds,
    self_mem_nhdsWithin⟩

theorem second (z : ℂ) : Tendsto Prod.snd (punctured z) (𝓝 z) :=
  continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds

private theorem shift (z u : ℂ) :
    Tendsto (fun w : ℝ × ℂ => (w.1,z+w.2)) (punctured u) (punctured (z+u)) :=
  tendsto_nhdsWithin_iff.mpr ⟨((continuous_fst.prodMk
    (continuous_const.add continuous_snd)).tendsto _).mono_left nhdsWithin_le_nhds,
    self_mem_nhdsWithin⟩

variable {f : ℝ → ℂ → ℂ} {g : ℂ → ℂ} {A : ℝ → ℂ → Prop}

theorem simple (lim : ∀ z, Tendsto (Function.uncurry f) (punctured z) (𝓝 (g z)))
    (good : ∀ z, ∀ᶠ w : ℝ × ℂ in 𝓝 (0,z), A w.1 w.2 ∧ (w.1 ≠ 0 → ContinuousAt (f w.1) w.2))
    {z d : ℂ} (root : g z = 0) (der : HasDerivAt g d z) (nz : d ≠ 0)
    {U : Set ℂ} (near : U ∈ 𝓝 z) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ v ∈ U, A t v ∧ f t v = 0 := by
  have inU : ∀ᶠ u in 𝓝 (0 : ℂ), z+u ∈ U :=
    (continuous_const.add continuous_id).continuousAt.eventually (by simpa using near)
  have dp := norm_pos_iff.mpr nz
  obtain ⟨D,hD,sub⟩ := Metric.mem_nhds_iff.mp
    (inU.and ((hasDerivAt_iff_isLittleO_nhds_zero.mp der).bound (half_pos dp)))
  let r := D/2
  have hr : 0 < r := half_pos hD
  have lt : r < D := half_lt_self hD
  have close : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ sphere (0 : ℂ) r,
      t ≠ 0 → ‖f t (z+u) / d - u‖ < r := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro u hu
    have bd := (sub (sphere_subset_ball lt hu)).2
    change ‖g (z+u) - g z - u • d‖ ≤ ‖d‖ / 2 * ‖u‖ at bd
    rw [root,sub_zero,smul_eq_mul,mem_sphere_zero_iff_norm.mp hu] at bd
    have strict : ‖g (z+u) / d - u‖ < r := by
      rw [div_sub' nz, norm_div, div_lt_iff₀ dp, mul_comm d u]
      have h : ‖d‖ / 2 * r < r * ‖d‖ := by nlinarith [mul_pos dp hr]
      exact bd.trans_lt h
    apply (eventually_nhdsWithin_iff (s := {w : ℝ × ℂ | w.1 ≠ 0})
      (p := fun w => ‖f w.1 (z+w.2) / d - w.2‖ < r)).mp
    exact ((((lim _).comp (shift z u)).div_const d).sub (second u)).norm.eventually
      (gt_mem_nhds strict)
  have keep : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ closedBall (0 : ℂ) D,
      A t (z+u) ∧ (t ≠ 0 → ContinuousAt (f t) (z+u)) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro u _
    exact ((continuous_fst.prodMk (continuous_const.add continuous_snd)).tendsto
      (0,u)).eventually (good (z+u))
  filter_upwards [close.filter_mono nhdsWithin_le_nhds, keep.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hc hk ht
  have cont : ContinuousOn (fun u => f t (z+u) / d) (ball (0 : ℂ) D) := by
    intro u hu
    exact ((((hk u (ball_subset_closedBall hu)).2 ht).comp
      (f := fun u => z+u) (continuousAt_const.add continuousAt_id)).div_const d).continuousWithinAt
  obtain ⟨u,hu,zero⟩ := exists_zero_near_power zero_lt_one hr lt cont
    (fun v hv => by simpa using hc v hv ht)
  exact ⟨z+u, (sub hu).1, (hk u (ball_subset_closedBall hu)).1,
    (div_eq_zero_iff.mp zero).resolve_right nz⟩

private theorem roots {k : ℕ} (hk : 0 < k) {c : ℂ} (hc : c ≠ 0) :
    ∃ v : Fin k → ℂ, Function.Injective v ∧ ∀ i, v i ^ k + c = 0 ∧ v i ≠ 0 := by
  let T := Polynomial.nthRootsFinset k (1 : ℂ)
  let E : Fin k ≃ T := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact (Complex.isPrimitiveRoot_exp k hk.ne').card_nthRootsFinset)).symm
  let b := (-c) ^ ((k : ℂ)⁻¹)
  have power : b ^ k = -c := by
    unfold b
    rw [← Complex.cpow_mul_nat, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),
      Complex.cpow_one]
  have bn : b ≠ 0 := fun e => (neg_ne_zero.mpr hc)
    (power.symm.trans (by rw [e,zero_pow hk.ne']))
  refine ⟨fun i => b * (E i).val, fun _ _ h => E.injective
    (Subtype.ext (mul_left_cancel₀ bn h)), fun i => ?_⟩
  have eq : (E i).val ^ k = 1 := (Polynomial.mem_nthRootsFinset hk 1).mp (E i).property
  refine ⟨by rw [mul_pow, power, eq, mul_one, neg_add_cancel], mul_ne_zero bn ?_⟩
  intro e
  rw [e,zero_pow hk.ne'] at eq
  exact zero_ne_one eq

theorem many {k : ℕ} (hk : 0 < k) {c : ℂ} (hc : c ≠ 0)
    (lim : ∀ z, Tendsto (Function.uncurry f) (punctured z) (𝓝 (z^k+c)))
    (good : ∀ z, ∀ᶠ w : ℝ × ℂ in 𝓝 (0,z), A w.1 w.2 ∧ (w.1 ≠ 0 → ContinuousAt (f w.1) w.2)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ v : Fin k → ℂ,
      Function.Injective v ∧ ∀ i, A t (v i) ∧ f t (v i) = 0 := by
  obtain ⟨z,inj,hz⟩ := roots hk hc
  obtain ⟨U,hu,sep⟩ := (Set.finite_range z).t2_separation
  have one (i) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ v ∈ U (z i), A t v ∧ f t v = 0 :=
    simple (g := fun u => u^k+c) lim good (hz i).1 ((hasDerivAt_pow k (z i)).add_const c)
      (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ (hz i).2))
      ((hu _).2.mem_nhds (hu _).1)
  filter_upwards [eventually_all.mpr one] with t ht
  choose v mem valid using ht
  refine ⟨v,fun i j eq => ?_,valid⟩
  by_contra ne
  exact Set.disjoint_left.mp
    (sep (Set.mem_range_self i) (Set.mem_range_self j) (inj.ne ne))
    (mem i) (eq.symm ▸ mem j)

end
end Max.Hypotheses.PolyMax.Meridian.Splitting
