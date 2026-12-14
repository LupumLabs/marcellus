import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Gap

/-! # The clamped momentum system as exact evidence

Evidence is read off a route `r` with velocity `u`: each cell takes `z_i = u/m_i(r)`. The slope
is `∑ 2 S_i z_i + n`, the momentum `2 G(r) u` plus a rate normal `n` that pairs nonpositively
with every allowed rate and to zero with `u` (the normal cone of a rate cone at `u`). The slope
evolves by `P' = ∇ₓ f(r, u) + μ`, the state gradient of the action (`action_hasDerivAt`) plus a
state normal `μ` in the normal cone of the state set at `r`; on a face-free stretch `μ = 0`. The
offset is normalized so that the state test is tight on the route. Then the evidence satisfies
the landed rule and its price equals the action of the route: the route is a minimizer on the
slab among allowed competitors with the same endpoints and integrable action. With `μ = 0` the
state slack is zero at every state, so its maximizers are the whole plane.

The landed state test reads Lean's `deriv` (two-sided, zero where not differentiable) at both
closed ends of the slab, so the costate equation is checked at the ends too. A costate smooth
across the ends supplies the two-sided derivative; the equation must still hold there with the
supplied velocity `u` and state normal. Where a route coordinate is not differentiable Lean's
`rate` returns zero in that coordinate (in both at the diagonal stop), so there the equation is
checked against the supplied `u`, for instance the slab's one-sided velocity.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained

open PotentialLower (Coord dot Cell action Potential Verified rate AC)

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The read-off test of each cell: route velocity over the cell mass at the route state. -/
def readTest (cells : ι → Cell) (r u : ℝ → Coord) (t : ℝ) (i : ι) : Coord :=
  ((cells i).mass (r t))⁻¹ • u t

/-- The state gradient of the action at a wet state is `-∑ q_i(v/m_i) ∇m_i`. -/
theorem action_hasDerivAt (cells : ι → Cell) {x : Coord} (wet : ∀ i, 0 < (cells i).mass x)
    (v h : Coord) :
    HasDerivAt (fun e : ℝ => action cells (x + e • h) v)
      (dot (-∑ i, (cells i).quadratic (((cells i).mass x)⁻¹ • v) • gradient (cells i)) h) 0 := by
  have shift (e : ℝ) (i : ι) :
      (cells i).mass (x + e • h) = (cells i).mass x + e * dot (gradient (cells i)) h := by
    rw [mass_shift (cells i) x, add_sub_cancel_left, dot_smul_right]
  have each (i : ι) : HasDerivAt (fun e : ℝ => (cells i).quadratic v /
      ((cells i).mass x + e * dot (gradient (cells i)) h))
      (-((cells i).quadratic (((cells i).mass x)⁻¹ • v) * dot (gradient (cells i)) h)) 0 := by
    have d := ((hasDerivAt_id' (0 : ℝ)).mul_const (dot (gradient (cells i)) h)).const_add
      ((cells i).mass x)
    have hm : (cells i).mass x + 0 * dot (gradient (cells i)) h ≠ 0 := by
      simpa using (wet i).ne'
    refine ((hasDerivAt_const (0 : ℝ) ((cells i).quadratic v)).div d hm).congr_deriv ?_
    rw [quadratic_smul]
    have := (wet i).ne'
    field_simp
    ring
  have hf : (fun e : ℝ => action cells (x + e • h) v) = fun e => ∑ i, (cells i).quadratic v /
      ((cells i).mass x + e * dot (gradient (cells i)) h) := by
    funext e
    simp only [action, shift]
  rw [hf]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => each i).congr_deriv ?_
  have neg (p w : Coord) : dot (-p) w = -dot p w := by
    simp only [dot, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [neg, dot_sum_left]
  simp only [dot_smul_left, Finset.sum_neg_distrib]

/-- The read-off evidence satisfies the landed rule. -/
theorem readOff_verified {cells : ι → Cell} {states rates : Set Coord} {P : Potential}
    {r u n μ : ℝ → Coord} {a b : ℝ}
    (reg : P.RegularOn a b) (wet : ∀ x ∈ states, ∀ i, 0 < (cells i).mass x)
    (momentum : ∀ t ∈ Icc a b, P.slope t = ∑ i, (cells i).tangent (readTest cells r u t i) + n t)
    (polar : ∀ t ∈ Icc a b, ∀ v ∈ rates, dot (n t) v ≤ 0)
    (costate : ∀ t ∈ Icc a b, (deriv P.first t, deriv P.second t) =
      μ t - ∑ i, (cells i).quadratic (readTest cells r u t i) • gradient (cells i))
    (face : ∀ t ∈ Icc a b, ∀ y ∈ states, dot (μ t) (y - r t) ≤ 0)
    (tight : ∀ t ∈ Icc a b, stateSlack cells P (readTest cells r u) t (r t) = 0) :
    Verified cells states rates P (readTest cells r u) a b where
  regular := reg
  wet := wet
  rate_test t ht v hv := by
    rw [momentum t ht, dot_add_left, dot_sum_left]
    linarith [polar t ht v hv]
  state_test t ht x hx := by
    have hx' := stateSlack_affine cells P (readTest cells r u) t x
    have hr' := stateSlack_affine cells P (readTest cells r u) t (r t)
    rw [costate t ht, sub_add_cancel] at hx' hr'
    have hf := face t ht x hx
    rw [dot_sub_right] at hf
    have hs : 0 ≤ stateSlack cells P (readTest cells r u) t x := by
      linarith [tight t ht]
    simp only [stateSlack] at hs
    linarith

/-- Zero gap: the price of the read-off evidence equals the action of the route. The action is
integrable because it agrees almost everywhere with the derivative of the potential. -/
theorem readOff_exact {cells : ι → Cell} {states : Set Coord} {P : Potential}
    {r u n : ℝ → Coord} {a b : ℝ}
    (reg : P.RegularOn a b) (wet : ∀ x ∈ states, ∀ i, 0 < (cells i).mass x)
    (momentum : ∀ t ∈ Icc a b, P.slope t = ∑ i, (cells i).tangent (readTest cells r u t i) + n t)
    (complementary : ∀ t ∈ Icc a b, dot (n t) (u t) = 0)
    (tight : ∀ t ∈ Icc a b, stateSlack cells P (readTest cells r u) t (r t) = 0)
    (inside : ∀ t ∈ Icc a b, r t ∈ states) (hab : a ≤ b) (hr : AC r a b)
    (velocity : ∀ᵐ t ∂volume.restrict (Ioc a b), rate r t = u t) :
    IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc a b) ∧
      P.eval b (r b) - P.eval a (r a) = ∫ t in a..b, action cells (r t) (rate r t) := by
  obtain ⟨ac, chain⟩ := Potential.chain reg hr hab
  have same : ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv (fun s => P.eval s (r s)) t = action cells (r t) (rate r t) := by
    filter_upwards [chain, velocity,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
      with t hd hv ht
    have hI := Ioc_subset_Icc_self ht
    have hw := wet _ (inside t hI)
    have hs := tight t hI
    simp only [stateSlack] at hs
    rw [hd, hv, momentum t hI, dot_add_left, complementary t hI, add_zero, dot_sum_left]
    have each (i : ι) := tangent_readOff (cells i) (hw i) (u t)
    simp only [readTest] at hs ⊢
    simp only [action, ← each, Finset.sum_sub_distrib]
    linarith
  refine ⟨ac.intervalIntegrable_deriv.1.congr_fun_ae same, ?_⟩
  rw [← ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hab]
  exact (ae_restrict_iff' measurableSet_Ioc).mp same

/-- The read-off evidence certifies global optimality on the slab: the route, with its rates
allowed, is itself an allowed competitor with integrable action, and every allowed competitor
with integrable action and the same endpoints costs at least as much. -/
theorem readOff_minimizer {cells : ι → Cell} {states rates : Set Coord} {P : Potential}
    {r u n μ : ℝ → Coord} {a b : ℝ}
    (reg : P.RegularOn a b) (wet : ∀ x ∈ states, ∀ i, 0 < (cells i).mass x)
    (momentum : ∀ t ∈ Icc a b, P.slope t = ∑ i, (cells i).tangent (readTest cells r u t i) + n t)
    (polar : ∀ t ∈ Icc a b, ∀ v ∈ rates, dot (n t) v ≤ 0)
    (complementary : ∀ t ∈ Icc a b, dot (n t) (u t) = 0)
    (costate : ∀ t ∈ Icc a b, (deriv P.first t, deriv P.second t) =
      μ t - ∑ i, (cells i).quadratic (readTest cells r u t i) • gradient (cells i))
    (face : ∀ t ∈ Icc a b, ∀ y ∈ states, dot (μ t) (y - r t) ≤ 0)
    (tight : ∀ t ∈ Icc a b, stateSlack cells P (readTest cells r u) t (r t) = 0)
    (inside : ∀ t ∈ Icc a b, r t ∈ states) (hab : a ≤ b) (hr : AC r a b)
    (velocity : ∀ᵐ t ∂volume.restrict (Ioc a b), rate r t = u t)
    (routeRates : ∀ᵐ t ∂volume.restrict (Ioc a b), rate r t ∈ rates)
    {s : ℝ → Coord} (hs : AC s a b)
    (allowed : ∀ᵐ t ∂volume.restrict (Ioc a b), s t ∈ states ∧ rate s t ∈ rates)
    (finite : IntegrableOn (fun t => action cells (s t) (rate s t)) (Ioc a b))
    (start : s a = r a) (finish : s b = r b) :
    (∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ states ∧ rate r t ∈ rates) ∧
    IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc a b) ∧
    ∫ t in a..b, action cells (r t) (rate r t) ≤ ∫ t in a..b, action cells (s t) (rate s t) := by
  have V := readOff_verified reg wet momentum polar costate face tight
  have h := V.lower hab hs allowed finite
  obtain ⟨hi, he⟩ := readOff_exact reg wet momentum complementary tight inside hab hr velocity
  refine ⟨?_, hi, ?_⟩
  · filter_upwards [routeRates,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t hv ht
    exact ⟨inside t (Ioc_subset_Icc_self ht), hv⟩
  · rw [start, finish, he] at h
    exact h

/-- Face-free stretch: with `μ = 0` the state slack of the read-off evidence is zero at every
state, so every state maximizes the inner state problem. -/
theorem readOff_flat {cells : ι → Cell} {P : Potential} {r u : ℝ → Coord} {t : ℝ}
    (costate : (deriv P.first t, deriv P.second t) =
      -∑ i, (cells i).quadratic (readTest cells r u t i) • gradient (cells i))
    (tight : stateSlack cells P (readTest cells r u) t (r t) = 0) (x : Coord) :
    stateSlack cells P (readTest cells r u) t x = 0 := by
  have hx' := stateSlack_affine cells P (readTest cells r u) t x
  have hr' := stateSlack_affine cells P (readTest cells r u) t (r t)
  rw [costate, neg_add_cancel, dot_zero_left, sub_zero] at hx' hr'
  rw [hx', ← hr', tight]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained
