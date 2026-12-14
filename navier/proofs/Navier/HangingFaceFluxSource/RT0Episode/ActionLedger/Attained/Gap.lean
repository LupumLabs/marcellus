import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PotentialLower

/-! # Where the per-cell dual bound loses value

At a wet state the landed pointwise bound `timePart + slope·v ≤ action` splits exactly into
three nonnegative parts: the perspective defect `q_i(v - m_i z_i)/m_i` of each cell, the slack
of the rate test at `v`, and the slack of the state test at `x`. A certificate whose price
reaches the action of an allowed route therefore has all three parts zero almost everywhere
along it: each test vector is the rate over the cell mass where the cell form is definite, the
rate test is tight on the route rate, and the state test is tight on the route state. The state
slack is affine in the state, so it vanishes on a whole polygon once it vanishes at an interior
point where it is minimal.
-/

open MeasureTheory Set
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained

open PotentialLower (Coord dot Cell action Potential Verified rate AC)

noncomputable section

/-! ## Linear algebra of the pairing -/

theorem dot_add_left (p q v : Coord) : dot (p + q) v = dot p v + dot q v := by
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_sub_left (p q v : Coord) : dot (p - q) v = dot p v - dot q v := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dot_sub_right (p v w : Coord) : dot p (v - w) = dot p v - dot p w := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dot_smul_left (s : ℝ) (p v : Coord) : dot (s • p) v = s * dot p v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_smul_right (s : ℝ) (p v : Coord) : dot p (s • v) = s * dot p v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_zero_left (v : Coord) : dot 0 v = 0 := by simp [dot]

theorem dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Coord) (v : Coord) :
    dot (∑ i ∈ s, f i) v = ∑ i ∈ s, dot (f i) v := by
  simp only [dot, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, ← Finset.sum_add_distrib]

/-! ## Cell facts -/

/-- State gradient of the affine cell mass. -/
def gradient (K : Cell) : Coord :=
  (-(K.square.side * K.first.net), -(K.square.side * K.second.net))

theorem mass_shift (K : Cell) (x y : Coord) : K.mass y = K.mass x + dot (gradient K) (y - x) := by
  simp only [Cell.mass, Cell.faces, Faces.net, gradient, dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem quadratic_smul (K : Cell) (s : ℝ) (v : Coord) :
    K.quadratic (s • v) = s ^ 2 * K.quadratic v := by
  simp only [Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem quadratic_zero (K : Cell) : K.quadratic 0 = 0 := by
  simpa using quadratic_smul K 0 0

theorem tangent_smul (K : Cell) (s : ℝ) (z : Coord) : K.tangent (s • z) = s • K.tangent z := by
  simp only [Cell.tangent, Cell.twiceGram, Cell.faces, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.smul_mk]
  ext <;> ring

theorem tangent_zero (K : Cell) : K.tangent 0 = 0 := by
  simpa using tangent_smul K 0 0

/-- At the read-off test `z = v/m` the per-cell inequality is an equality. -/
theorem tangent_readOff (K : Cell) {m : ℝ} (hm : 0 < m) (v : Coord) :
    dot (K.tangent (m⁻¹ • v)) v - m * K.quadratic (m⁻¹ • v) = K.quadratic v / m := by
  have h := K.perspective_gap (m⁻¹ • v) v hm
  rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, sub_self, quadratic_zero, zero_div] at h
  linarith

/-! ## The three slacks -/

variable {ι : Type*} [Fintype ι]

/-- Slack of the state test at time `t` and state `x`. -/
def stateSlack (cells : ι → Cell) (P : Potential) (z : ℝ → ι → Coord) (t : ℝ) (x : Coord) : ℝ :=
  -(∑ i, (cells i).mass x * (cells i).quadratic (z t i)) - P.timePart t x

/-- Slack of the rate test at time `t` and rate `v`. -/
def rateSlack (cells : ι → Cell) (P : Potential) (z : ℝ → ι → Coord) (t : ℝ) (v : Coord) : ℝ :=
  ∑ i, dot ((cells i).tangent (z t i)) v - dot (P.slope t) v

/-- Perspective defect of one cell. -/
def defect (K : Cell) (z x v : Coord) : ℝ := K.quadratic (v - K.mass x • z) / K.mass x

theorem defect_nonneg (K : Cell) (z : Coord) {x : Coord} (wet : 0 < K.mass x) (v : Coord) :
    0 ≤ defect K z x v :=
  div_nonneg (K.quadratic_nonneg _) wet.le

/-- The pointwise gap of the landed bound, split exactly. -/
theorem gap_split (cells : ι → Cell) (P : Potential) (z : ℝ → ι → Coord) (t : ℝ) {x : Coord}
    (wet : ∀ i, 0 < (cells i).mass x) (v : Coord) :
    action cells x v - (P.timePart t x + dot (P.slope t) v) =
      ∑ i, defect (cells i) (z t i) x v + rateSlack cells P z t v + stateSlack cells P z t x := by
  have h (i : ι) := (cells i).perspective_gap (z t i) v (wet i)
  simp only [defect, ← h, Finset.sum_add_distrib, Finset.sum_sub_distrib, rateSlack, stateSlack,
    action]
  ring

theorem rateSlack_nonneg {cells : ι → Cell} {states rates : Set Coord} {P : Potential}
    {z : ℝ → ι → Coord} {a b : ℝ} (V : Verified cells states rates P z a b) {t : ℝ}
    (ht : t ∈ Icc a b) {v : Coord} (hv : v ∈ rates) : 0 ≤ rateSlack cells P z t v :=
  sub_nonneg.mpr (V.rate_test t ht v hv)

theorem stateSlack_nonneg {cells : ι → Cell} {states rates : Set Coord} {P : Potential}
    {z : ℝ → ι → Coord} {a b : ℝ} (V : Verified cells states rates P z a b) {t : ℝ}
    (ht : t ∈ Icc a b) {x : Coord} (hx : x ∈ states) : 0 ≤ stateSlack cells P z t x :=
  sub_nonneg.mpr (by simpa only [stateSlack, neg_sub_left] using V.state_test t ht x hx)

/-- The state slack is affine: its value at `x` is its value at the origin minus a pairing. -/
theorem stateSlack_affine (cells : ι → Cell) (P : Potential) (z : ℝ → ι → Coord) (t : ℝ)
    (x : Coord) :
    stateSlack cells P z t x = stateSlack cells P z t 0 -
      dot ((deriv P.first t, deriv P.second t) +
        ∑ i, (cells i).quadratic (z t i) • gradient (cells i)) x := by
  have hm (i : ι) := mass_shift (cells i) 0 x
  simp only [sub_zero] at hm
  have h1 : ∑ i, (cells i).mass x * (cells i).quadratic (z t i) =
      ∑ i, (cells i).mass 0 * (cells i).quadratic (z t i) +
        dot (∑ i, (cells i).quadratic (z t i) • gradient (cells i)) x := by
    rw [dot_sum_left, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hm i, dot_smul_left]; ring
  simp only [stateSlack, Potential.timePart, h1, dot_add_left]
  simp only [dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  ring

theorem stateSlack_line (cells : ι → Cell) (P : Potential) (z : ℝ → ι → Coord) (t : ℝ)
    (x y : Coord) (s : ℝ) :
    stateSlack cells P z t (x + s • (y - x)) =
      stateSlack cells P z t x + s * (stateSlack cells P z t y - stateSlack cells P z t x) := by
  rw [stateSlack_affine cells P z t (x + s • (y - x)), stateSlack_affine cells P z t x,
    stateSlack_affine cells P z t y]
  set B := (deriv P.first t, deriv P.second t) +
    ∑ i, (cells i).quadratic (z t i) • gradient (cells i)
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

/-- A function affine along lines, nonnegative on a set and zero at `p`, vanishes at every `x`
of the set for which a point beyond `p` on the line from `x` lies in the set. -/
theorem zero_of_beyond {S : Set Coord} {f : Coord → ℝ}
    (line : ∀ x y : Coord, ∀ s : ℝ, f (x + s • (y - x)) = f x + s * (f y - f x))
    (nonneg : ∀ x ∈ S, 0 ≤ f x) {p : Coord} (hp : f p = 0) {x : Coord} (hx : x ∈ S) {ε : ℝ}
    (hε : 0 < ε) (beyond : p + (-ε) • (x - p) ∈ S) : f x = 0 := by
  have h := nonneg _ beyond
  rw [line, hp] at h
  have hx' := nonneg x hx
  nlinarith

/-! ## A certificate that reaches the action of a route -/

/-- If a verified price reaches the action of an allowed route, then almost everywhere on the
slab every perspective defect, the rate slack at the route rate and the state slack at the
route state vanish. -/
theorem exact_ae {cells : ι → Cell} {states rates : Set Coord} {P : Potential}
    {z : ℝ → ι → Coord} {r : ℝ → Coord} {a b : ℝ}
    (V : Verified cells states rates P z a b) (hab : a ≤ b) (hr : AC r a b)
    (allowed : ∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ states ∧ rate r t ∈ rates)
    (finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc a b))
    (reach : ∫ t in a..b, action cells (r t) (rate r t) ≤ P.eval b (r b) - P.eval a (r a)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      (∀ i, (cells i).quadratic (rate r t - (cells i).mass (r t) • z t i) = 0) ∧
      rateSlack cells P z t (rate r t) = 0 ∧ stateSlack cells P z t (r t) = 0 := by
  obtain ⟨ac, chain⟩ := Potential.chain V.regular hr hab
  set g := fun t => action cells (r t) (rate r t) - deriv (fun u => P.eval u (r u)) t
  have gi : IntegrableOn g (Ioc a b) := finite.sub ac.intervalIntegrable_deriv.1
  have split : ∀ᵐ t ∂volume.restrict (Ioc a b),
      g t = ∑ i, defect (cells i) (z t i) (r t) (rate r t) +
      rateSlack cells P z t (rate r t) + stateSlack cells P z t (r t) ∧
      (∀ i, 0 ≤ defect (cells i) (z t i) (r t) (rate r t)) ∧ (∀ i, 0 < (cells i).mass (r t)) ∧
      0 ≤ rateSlack cells P z t (rate r t) ∧ 0 ≤ stateSlack cells P z t (r t) := by
    filter_upwards [chain, allowed,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
      with t hd hv ht
    have wet := V.wet _ hv.1
    refine ⟨?_, fun i => defect_nonneg _ _ (wet i) _, wet,
      rateSlack_nonneg V (Ioc_subset_Icc_self ht) hv.2,
      stateSlack_nonneg V (Ioc_subset_Icc_self ht) hv.1⟩
    simp only [g, hd]
    exact gap_split cells P z t wet (rate r t)
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] g := by
    filter_upwards [split] with t ht
    obtain ⟨h, hd, -, hrs, hss⟩ := ht
    rw [h]
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hd i) hrs) hss
  have total : ∫ t in Ioc a b, g t = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae nonneg)
    have e := ac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hab] at e reach
    rw [integral_sub finite ac.intervalIntegrable_deriv.1, e]
    linarith
  have zero := (integral_eq_zero_iff_of_nonneg_ae nonneg gi).mp total
  filter_upwards [zero, split] with t h0 ht
  obtain ⟨h, hd, wet, hrs, hss⟩ := ht
  rw [h0, Pi.zero_apply] at h
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hd i
  have hdef : ∑ i, defect (cells i) (z t i) (r t) (rate r t) = 0 := by linarith
  refine ⟨fun i => ?_, by linarith, by linarith⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd i).mp hdef i (Finset.mem_univ i)
  rw [defect, div_eq_zero_iff] at hi
  exact hi.resolve_right (wet i).ne'

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained
