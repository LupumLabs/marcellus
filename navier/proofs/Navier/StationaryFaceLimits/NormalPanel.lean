import Navier.JunctionContinuation.TraceCalculus
import Mathlib.Topology.Order.IntermediateValue

/-! Normal motion within one physical panel, derived without assuming a side word. -/

namespace Navier.StationaryFaceLimits.NormalPanel

open Set Filter MeasureTheory
open Navier.FirstGateTransferSource (AffineFlow)
open Navier.FirstGateTransferSource.AffineFlow (directed)
open scoped Topology

noncomputable section

/-- The intercept is shared across the face. The time-dependent slope may jump or be
chosen measurably; integrability on the panel suffices. -/
structure Solution (z slope : ℝ → ℝ) (flux a b : ℝ) : Prop where
  ordered : a ≤ b
  ac : AbsolutelyContinuousOnInterval z a b
  slope_integrable : IntervalIntegrable slope volume a b
  ode : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt z (flux + slope t * z t) t

/-- Either slope is equivalent on the face because it multiplies zero. -/
def sideSlope (z : ℝ → ℝ) (below above : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ z t then above else below

variable {z slope : ℝ → ℝ} {flux a b : ℝ}

theorem Solution.of_deriv (ordered : a ≤ b) (ac : AbsolutelyContinuousOnInterval z a b)
    (slope_integrable : IntervalIntegrable slope volume a b)
    (ode : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv z t = flux + slope t * z t) :
    Solution z slope flux a b := by
  refine ⟨ordered, ac, slope_integrable, ?_⟩
  filter_upwards [ode, ae_restrict_of_ae ac.ae_differentiableAt,
    ae_restrict_mem measurableSet_Ioo] with t heq hd ht
  rw [← heq]
  exact (hd (by simpa [uIcc_of_le ordered] using Ioo_subset_Icc_self ht)).hasDerivAt

/-- The two fixed slopes produce an interval-integrable time coefficient even before
any result about the number of crossings. -/
theorem sideSlope_intervalIntegrable (ordered : a ≤ b)
    (ac : AbsolutelyContinuousOnInterval z a b) (below above : ℝ) :
    IntervalIntegrable (sideSlope z below above) volume a b := by
  classical
  let aboveTimes : Set ℝ := {t ∈ Icc a b | 0 ≤ z t}
  have cont : ContinuousOn z (Icc a b) := by
    simpa [uIcc_of_le ordered] using ac.continuousOn
  have measurable : MeasurableSet aboveTimes :=
    (isClosed_Icc.isClosed_le continuousOn_const cont).measurableSet
  have constant (c : ℝ) : Integrable (fun _ : ℝ => c) (volume.restrict (uIoc a b)) :=
    intervalIntegrable_iff.mp intervalIntegrable_const
  have integrable : IntervalIntegrable
      (aboveTimes.piecewise (fun _ => above) (fun _ => below)) volume a b :=
    intervalIntegrable_iff.mpr (Integrable.piecewise measurable (constant above).integrableOn (constant below).integrableOn)
  apply integrable.congr
  intro t ht
  have inside := uIoc_subset_uIcc ht
  rw [uIcc_of_le ordered] at inside
  simp [aboveTimes, sideSlope, Set.piecewise, inside.1, inside.2]


theorem Solution.of_switch {below above : ℝ} (ordered : a ≤ b)
    (ac : AbsolutelyContinuousOnInterval z a b)
    (ode : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt z (flux + sideSlope z below above t * z t) t) :
    Solution z (sideSlope z below above) flux a b :=
  ⟨ordered, ac, sideSlope_intervalIntegrable ordered ac below above, ode⟩

theorem Solution.of_switch_deriv {below above : ℝ} (ordered : a ≤ b)
    (ac : AbsolutelyContinuousOnInterval z a b)
    (ode : ∀ᵐ t ∂volume.restrict (Ioo a b),
      deriv z t = flux + sideSlope z below above t * z t) :
    Solution z (sideSlope z below above) flux a b :=
  of_deriv ordered ac (sideSlope_intervalIntegrable ordered ac below above) ode

theorem Solution.continuousOn (solution : Solution z slope flux a b) :
    ContinuousOn z (Icc a b) := by
  simpa [uIcc_of_le solution.ordered] using solution.ac.continuousOn

theorem Solution.subinterval (solution : Solution z slope flux a b) {u v : ℝ}
    (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) : Solution z slope flux u v := by
  have contained : uIcc u v ⊆ uIcc a b := by
    rw [uIcc_of_le uv, uIcc_of_le solution.ordered]
    exact Icc_subset_Icc au vb
  exact ⟨uv, solution.ac.mono contained, solution.slope_integrable.mono_set contained,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo au vb) solution.ode⟩

theorem Solution.scale (solution : Solution z slope flux a b) (c : ℝ) :
    Solution (fun t => c * z t) slope (c * flux) a b := by
  refine ⟨solution.ordered, solution.ac.const_mul c, solution.slope_integrable, ?_⟩
  filter_upwards [solution.ode] with t ht
  have value : c * (flux + slope t * z t) = c * flux + slope t * (c * z t) := by ring
  simpa only [value] using ht.const_mul c

/-- Positive normal rescaling preserves the two selected slopes. -/
theorem Solution.scale_switch {below above c : ℝ} (positive : 0 < c)
    (solution : Solution z (sideSlope z below above) flux a b) :
    Solution (fun t => c * z t) (sideSlope (fun t => c * z t) below above) (c * flux) a b := by
  have same : sideSlope (fun t => c * z t) below above = sideSlope z below above := by
    funext t
    simp [sideSlope, mul_nonneg_iff_of_pos_left positive]
  rw [same]
  exact solution.scale c

/-- Normalize physical distance and flux by the same positive scale. -/
theorem Solution.normalize_switch {above below ε : ℝ} (positive : 0 < ε)
    (solution : Solution z (sideSlope z below above) flux a b) :
    Solution (fun t => z t / ε) (sideSlope (fun t => z t / ε) below above) (flux / ε) a b := by
  simpa only [div_eq_mul_inv, mul_comm] using solution.scale_switch (inv_pos.mpr positive)

def weight (a : ℝ) (slope : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ u in a..t, slope u))

def weighted (a : ℝ) (slope z : ℝ → ℝ) (t : ℝ) : ℝ := weight a slope t * z t

theorem weight_pos (a : ℝ) (slope : ℝ → ℝ) (t : ℝ) : 0 < weight a slope t := Real.exp_pos _

private theorem weight_ac (integrable : IntervalIntegrable slope volume a b) :
    AbsolutelyContinuousOnInterval (weight a slope) a b := by
  have primitive := integrable.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  obtain ⟨bound, bounded⟩ := primitive.exists_bound
  have smooth : ContDiff ℝ 1 (fun s : ℝ => Real.exp (-s)) := by fun_prop
  obtain ⟨L, lipschitz⟩ := smooth.contDiffOn.exists_lipschitzOnWith (s := Icc (-bound) bound)
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  unfold AbsolutelyContinuousOnInterval at primitive ⊢
  apply squeeze_zero' (Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)))
    ?_ (by simpa using primitive.const_mul (L : ℝ))
  rw [eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have belongs (t : ℝ) (ht : t ∈ uIcc a b) : (∫ u in a..t, slope u) ∈ Icc (-bound) bound :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using bounded t ht)
  exact lipschitz.dist_le_mul _ (belongs _ (hE.1 i hi).1) _ (belongs _ (hE.1 i hi).2)

theorem Solution.weighted_ac (solution : Solution z slope flux a b) :
    AbsolutelyContinuousOnInterval (weighted a slope z) a b :=
  (weight_ac solution.slope_integrable).fun_mul solution.ac

/-- Across a zero or a slope change, the weighted derivative has the same sign as
that of the shared intercept. -/
theorem Solution.weighted_ode (solution : Solution z slope flux a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (weighted a slope z) (flux * weight a slope t) t := by
  have primitive := ae_restrict_of_ae (s := Ioo a b) solution.slope_integrable.ae_hasDerivAt_integral
  filter_upwards [solution.ode, primitive, ae_restrict_mem measurableSet_Ioo] with t dz dp ht
  have member : t ∈ uIcc a b := by
    simpa [uIcc_of_le solution.ordered] using Ioo_subset_Icc_self ht
  have dw : HasDerivAt (weight a slope) (weight a slope t * -slope t) t :=
    (dp member a (by simp)).neg.exp
  have value : weight a slope t * -slope t * z t +
      weight a slope t * (flux + slope t * z t) = flux * weight a slope t := by ring
  rw [← value]
  exact dw.fun_mul dz

/-- The identity holds on every closed subinterval of this panel, including the
launch and terminal face contacts. -/
theorem Solution.weighted_difference (solution : Solution z slope flux a b)
    {u v : ℝ} (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) :
    weighted a slope z v - weighted a slope z u = flux * ∫ t in u..v, weight a slope t := by
  have ac := solution.weighted_ac.mono (by
    rw [uIcc_of_le uv, uIcc_of_le solution.ordered]
    exact Icc_subset_Icc au vb)
  rw [← ac.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le uv, ← restrict_Ioo_eq_restrict_Ioc]
  exact (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo au vb)
    solution.weighted_ode).mono fun _ h => h.deriv

/-- Multiplication by the intercept reverses a decreasing weighted normal, so this
single strictly increasing quantity treats both crossing directions. -/
theorem Solution.strictMonoOn_flux_weighted (solution : Solution z slope flux a b)
    (nonzero : flux ≠ 0) : StrictMonoOn (fun t => flux * weighted a slope z t) (Icc a b) := by
  intro u hu v hv huv
  have contained : uIcc u v ⊆ uIcc a b := by
    rw [uIcc_of_le huv.le, uIcc_of_le solution.ordered]
    exact Icc_subset_Icc hu.1 hv.2
  apply JunctionContinuation.ac_strict_add huv ((solution.weighted_ac.const_mul flux).mono contained)
  have ode := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hu.1 hv.2) solution.weighted_ode
  filter_upwards [ode] with t h
  rw [(h.const_mul flux).deriv, ← mul_assoc]
  exact mul_pos (mul_self_pos.mpr nonzero) (weight_pos _ _ _)

/-- With nonzero flux, a zero determines the strict signs everywhere before and
after it in this panel. The intervals also handle zeros at either endpoint. -/
theorem Solution.forced_of_zero (solution : Solution z slope flux a b) (nonzero : flux ≠ 0)
    {zero : ℝ} (inside : zero ∈ Icc a b) (value : z zero = 0) :
    (∀ t ∈ Ico a zero, flux * z t < 0) ∧ (∀ t ∈ Ioc zero b, 0 < flux * z t) := by
  have monotone := solution.strictMonoOn_flux_weighted nonzero
  have weighted_zero : flux * weighted a slope z zero = 0 := by simp [weighted, value]
  constructor
  · intro t ht
    have lt : flux * weighted a slope z t < flux * weighted a slope z zero :=
      monotone ⟨ht.1, ht.2.le.trans inside.2⟩ inside ht.2
    rw [weighted_zero] at lt
    apply (mul_lt_mul_iff_of_pos_left (weight_pos a slope t)).mp
    simpa only [mul_zero, weighted, mul_left_comm] using lt
  · intro t ht
    have lt : flux * weighted a slope z zero < flux * weighted a slope z t :=
      monotone inside ⟨inside.1.trans ht.1.le, ht.2⟩ ht.1
    rw [weighted_zero] at lt
    apply (mul_lt_mul_iff_of_pos_left (weight_pos a slope t)).mp
    simpa only [mul_zero, weighted, mul_left_comm] using lt

theorem Solution.unique_zero (solution : Solution z slope flux a b) (nonzero : flux ≠ 0) :
    {t ∈ Icc a b | z t = 0}.Subsingleton := by
  intro u hu v hv
  have eq : flux * weighted a slope z u = flux * weighted a slope z v := by
    simp [weighted, hu.2, hv.2]
  exact (solution.strictMonoOn_flux_weighted nonzero).injOn hu.1 hv.1 eq

/-- With zero flux a nonzero launch keeps its sign, and a zero launch stays at
zero throughout the panel. -/
theorem Solution.zero_flux_signs (solution : Solution z slope 0 a b) {t : ℝ} (ht : t ∈ Icc a b) :
    (z t = 0 ↔ z a = 0) ∧ (0 < z t ↔ 0 < z a) ∧ (z t < 0 ↔ z a < 0) := by
  have same := solution.weighted_difference le_rfl ht.1 ht.2
  simp only [zero_mul, sub_eq_zero] at same
  have same' : weight a slope t * z t = z a := by
    simpa [weighted, weight] using same
  have pos := weight_pos a slope t
  rw [← same']
  refine ⟨by simp [pos.ne'], (mul_pos_iff_of_pos_left pos).symm, ?_⟩
  simpa only [mul_zero] using (mul_lt_mul_iff_of_pos_left pos :
    weight a slope t * z t < weight a slope t * 0 ↔ z t < 0).symm

/-- Strict side membership over the open segment; either endpoint may be a zero. -/
def OnSide (z : ℝ → ℝ) (above : Bool) (a b : ℝ) : Prop :=
  ∀ t ∈ Ioo a b, 0 < directed above (z t)


/-- Two paths with the same time coefficient and launch coincide on the whole panel. -/
theorem Solution.eqOn_of_initial {other : ℝ → ℝ} (solution : Solution z slope flux a b)
    (comparison : Solution other slope flux a b) (initial : z a = other a) :
    EqOn z other (Icc a b) := by
  have difference : Solution (fun t => z t - other t) slope 0 a b := by
    refine ⟨solution.ordered, solution.ac.sub comparison.ac, solution.slope_integrable, ?_⟩
    filter_upwards [solution.ode, comparison.ode] with t hz ho
    have value : (flux + slope t * z t) - (flux + slope t * other t) =
        0 + slope t * (z t - other t) := by ring
    rw [← value]
    exact hz.fun_sub ho
  intro t ht
  exact sub_eq_zero.mp ((difference.zero_flux_signs ht).1.mpr (sub_eq_zero.mpr initial))

/-- On a certified live side, the normal path agrees with the existing affine
flow evaluated in elapsed time. The endpoint normal values follow as well. -/
theorem Solution.evolve_on_side {below above : ℝ} {side : Bool}
    (solution : Solution z (sideSlope z below above) flux a b) (live : OnSide z side a b) :
    EqOn z (fun t => (AffineFlow.mk flux (if side then above else below)).evolve (z a) (t - a))
      (Icc a b) := by
  let k := if side then above else below
  let flow : AffineFlow := ⟨flux, k⟩
  let evolve := fun t => flow.evolve (z a) (t - a)
  have fixed : Solution z (fun _ => k) flux a b := by
    refine ⟨solution.ordered, solution.ac, intervalIntegrable_const, ?_⟩
    filter_upwards [solution.ode, ae_restrict_mem measurableSet_Ioo] with t ode inside
    have selected : sideSlope z below above t = k := by
      cases side
      · have negative : z t < 0 := by simpa [directed] using live t inside
        simp [sideSlope, k, negative.not_ge]
      · have positive : 0 < z t := by simpa [directed] using live t inside
        simp [sideSlope, k, positive.le]
    simpa only [selected] using ode
  have smooth : ContDiff ℝ 1 evolve := by
    by_cases zero : flow.slope = 0
    · simp only [evolve, AffineFlow.evolve, zero, if_true]
      fun_prop
    · simp only [evolve, AffineFlow.evolve, zero, if_false]
      fun_prop
  have reference : Solution evolve (fun _ => k) flux a b := by
    refine ⟨solution.ordered, smooth.contDiffOn.absolutelyContinuousOnInterval,
      intervalIntegrable_const, ae_of_all _ fun t => ?_⟩
    simpa only [evolve, flow, AffineFlow.rate, Function.comp_def, id_eq, mul_one] using
      (flow.hasDerivAt_evolve_rate (z a) (t - a)).comp t ((hasDerivAt_id t).sub_const a)
  exact fixed.eqOn_of_initial reference (by simp)

private theorem Solution.oriented (solution : Solution z slope flux a b) (above : Bool) :
    Solution (fun t => directed above (z t)) slope (directed above flux) a b := by
  cases above
  · simpa [directed] using solution.scale (-1)
  · simpa [directed] using solution

private theorem Solution.positive_iff_endpoints (solution : Solution z slope flux a b)
    (duration : a < b) : (∀ t ∈ Ioo a b, 0 < z t) ↔
      0 ≤ z a ∧ 0 ≤ z b ∧ (z a ≠ 0 ∨ z b ≠ 0) := by
  constructor
  · intro positive
    have weak (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ z t := by
      apply ContinuousWithinAt.closure_le (by rwa [closure_Ioo duration.ne]) continuousWithinAt_const
        ((solution.continuousOn t ht).mono Ioo_subset_Icc_self)
      exact fun x hx => (positive x hx).le
    have left := left_mem_Icc.mpr duration.le
    have right := right_mem_Icc.mpr duration.le
    refine ⟨weak a left, weak b right, ?_⟩
    by_contra both_zero
    have za : z a = 0 := not_ne_iff.mp (not_or.mp both_zero).1
    have zb : z b = 0 := not_ne_iff.mp (not_or.mp both_zero).2
    by_cases zero : flux = 0
    · obtain ⟨t, ht⟩ := exists_between duration
      have preserved := (zero ▸ solution).zero_flux_signs (Ioo_subset_Icc_self ht)
      exact (positive t ht).ne' (preserved.1.mpr za)
    · exact duration.ne (solution.unique_zero zero ⟨left, za⟩ ⟨right, zb⟩)
  · rintro ⟨left, right, off⟩ t ht
    have inside := Ioo_subset_Icc_self ht
    rcases lt_trichotomy flux 0 with negative | zero | positive
    · have comparison : flux * weighted a slope z t < flux * weighted a slope z b :=
        solution.strictMonoOn_flux_weighted negative.ne inside (right_mem_Icc.mpr duration.le) ht.2
      have ordering := (mul_lt_mul_left_of_neg negative).mp comparison
      exact (mul_pos_iff_of_pos_left (weight_pos a slope t)).mp
        ((mul_nonneg (weight_pos a slope b).le right).trans_lt ordering)
    · have zeroSolution : Solution z slope 0 a b := zero ▸ solution
      have startPositive : 0 < z a := by
        rcases off with za | zb
        · exact lt_of_le_of_ne' left za
        · exact (zeroSolution.zero_flux_signs (right_mem_Icc.mpr duration.le)).2.1.mp
            (lt_of_le_of_ne' right zb)
      exact (zeroSolution.zero_flux_signs inside).2.1.mpr startPositive
    · have comparison : flux * weighted a slope z a < flux * weighted a slope z t :=
        solution.strictMonoOn_flux_weighted positive.ne' (left_mem_Icc.mpr duration.le) inside ht.1
      have ordering := (mul_lt_mul_iff_of_pos_left positive).mp comparison
      exact (mul_pos_iff_of_pos_left (weight_pos a slope t)).mp
        ((mul_nonneg (weight_pos a slope a).le left).trans_lt ordering)

/-- The two weak endpoint signs need one nonzero endpoint. The open segment then
lies strictly on the specified side, even if a face contact is an endpoint. -/
theorem Solution.side_iff_endpoints (solution : Solution z slope flux a b) (duration : a < b)
    (above : Bool) : OnSide z above a b ↔
      0 ≤ directed above (z a) ∧ 0 ≤ directed above (z b) ∧ (z a ≠ 0 ∨ z b ≠ 0) := by
  simpa only [OnSide, ne_eq, FirstGateTransferSource.AffineFlow.directed_eq_zero_iff] using
    (solution.oriented above).positive_iff_endpoints duration

private theorem directed_flip (above : Bool) (x : ℝ) : directed (!above) x = -directed above x := by
  cases above <;> simp [directed]

/-- An off-face launch has one live segment when the terminal weak side agrees.
An opposite terminal side forces exactly one interior crossing and the outgoing
side is the sign of the shared intercept. -/
theorem Solution.split (solution : Solution z slope flux a b) (duration : a < b) {above : Bool}
    (entry : 0 < directed above (z a)) :
    (0 ≤ directed above (z b) ∧ OnSide z above a b) ∨
      ∃ c ∈ Ioo a b, z c = 0 ∧ 0 < directed (!above) flux ∧
        OnSide z above a c ∧ OnSide z (!above) c b := by
  let u : ℝ → ℝ := fun t => directed above (z t)
  have signed : Solution u slope (directed above flux) a b := solution.oriented above
  by_cases same : 0 ≤ directed above (z b)
  · have off : z a ≠ 0 := by
      intro h
      exact entry.ne' ((FirstGateTransferSource.AffineFlow.directed_eq_zero_iff _ _).mpr h)
    exact Or.inl ⟨same, (solution.side_iff_endpoints duration above).mpr ⟨entry.le, same, Or.inl off⟩⟩
  · have opposite : u b < 0 := lt_of_not_ge same
    obtain ⟨c, hc, zc⟩ := intermediate_value_Icc' duration.le signed.continuousOn
      (show 0 ∈ Icc (u b) (u a) from ⟨opposite.le, entry.le⟩)
    have interior : c ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩
      · intro h
        exact entry.ne' (h ▸ zc)
      · intro h
        exact opposite.ne (h ▸ zc)
    have flux_nonzero : directed above flux ≠ 0 := by
      intro h
      have homogeneous : Solution u slope 0 a b := h ▸ signed
      exact entry.ne' ((homogeneous.zero_flux_signs hc).1.mp zc)
    obtain ⟨before, after⟩ := signed.forced_of_zero flux_nonzero hc zc
    have negative : directed above flux < 0 := by
      rcases mul_neg_iff.mp (before a ⟨le_rfl, interior.1⟩) with bad | good
      · exact (bad.2.not_gt entry).elim
      · exact good.1
    refine Or.inr ⟨c, interior,
      (FirstGateTransferSource.AffineFlow.directed_eq_zero_iff _ _).mp zc,
      by rwa [directed_flip, neg_pos], ?_, ?_⟩
    · intro t ht
      rcases mul_neg_iff.mp (before t ⟨ht.1.le, ht.2⟩) with bad | good
      · exact (bad.1.not_gt negative).elim
      · exact good.2
    · intro t ht
      rw [directed_flip, neg_pos]
      rcases mul_pos_iff.mp (after t ⟨ht.1, ht.2.le⟩) with bad | good
      · exact (bad.1.not_gt negative).elim
      · exact good.2

/-- A word with positive-duration segments and a strict side on each open piece.
The proof carries the common segment endpoints. -/
inductive SideWord (z : ℝ → ℝ) : ℝ → ℝ → List Bool → Prop where
  | nil (a : ℝ) : SideWord z a a []
  | cons {a c b : ℝ} {above : Bool} {tail : List Bool} (duration : a < c)
      (live : OnSide z above a c) (rest : SideWord z c b tail) : SideWord z a b (above :: tail)

theorem SideWord.append {u v : List Bool} {c : ℝ} (left : SideWord z a c u)
    (right : SideWord z c b v) : SideWord z a b (u ++ v) := by
  induction left with
  | nil => exact right
  | cons duration live _ IH => exact .cons duration live (IH right)

theorem Solution.exists_word (solution : Solution z slope flux a b) (duration : a < b)
    (entry : z a ≠ 0) : ∃ w, SideWord z a b w ∧ w.length ≤ 2 := by
  have chooseSide : ∃ above : Bool, 0 < directed above (z a) := by
    rcases lt_or_gt_of_ne entry with below | above
    · exact ⟨false, by simpa [directed] using neg_pos.mpr below⟩
    · exact ⟨true, by simpa [directed] using above⟩
  obtain ⟨above, sign⟩ := chooseSide
  rcases solution.split duration sign with ⟨_, live⟩ | ⟨c, hc, _, _, first, last⟩
  · exact ⟨[above], .cons duration live (.nil b), by simp⟩
  · exact ⟨[above, !above], .cons hc.1 first (.cons hc.2 last (.nil b)), by simp⟩

/-- Every panel starts off the face. The final endpoint may be a face contact.
No side choices or segment count are assumed for the original path. -/
theorem exists_word_of_panels {n : ℕ} {clock : ℕ → ℝ}
    (panel : ∀ i < n, ∃ slope flux, clock i < clock (i + 1) ∧
      Solution z slope flux (clock i) (clock (i + 1)) ∧ z (clock i) ≠ 0) :
    ∃ w, SideWord z (clock 0) (clock n) w ∧ w.length ≤ 2 * n := by
  induction n with
  | zero => exact ⟨[], .nil _, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, hlen⟩ := ih fun i hi => panel i (Nat.lt_succ_of_lt hi)
    obtain ⟨_, _, duration, head, off⟩ := panel n (Nat.lt_succ_self n)
    obtain ⟨v, hv, vlen⟩ := head.exists_word duration off
    refine ⟨u ++ v, hu.append hv, ?_⟩
    simpa only [List.length_append, Nat.mul_succ] using Nat.add_le_add hlen vlen

/-- Both weak signs hold during zero residence, which is not a live side segment. -/
theorem weak_endpoints_counterexample :
    ∃ z : ℝ → ℝ, Solution z (fun _ => 0) 0 0 1 ∧
      0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ¬ OnSide z true 0 1 := by
  refine ⟨fun _ => 0, ⟨zero_le_one, contDiff_const.contDiffOn.absolutelyContinuousOnInterval,
    intervalIntegrable_const, ?_⟩, le_rfl, le_rfl, ?_⟩
  · exact ae_of_all _ fun t => by simpa using hasDerivAt_const t (0 : ℝ)
  · intro live
    have bad := live (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    simp [directed] at bad

end
end Navier.StationaryFaceLimits.NormalPanel
