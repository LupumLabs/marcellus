import Mathlib.Algebra.Order.Chebyshev
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap.Legendre

/-!
Quadratic velocity panels with arbitrary real seams pay the Legendre misfit on each panel.
Convexity of `l ↦ l⁷` turns the panel sum into an inverse sixth-power bound in the panel
count. An action gap and a panel count for a budget follow when action stability controls
the squared velocity error, as in `CurvatureGap`.
-/

open MeasureTheory Set
open scoped BigOperators

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap

noncomputable section

/-- Explicit derivatives `d1 d2 d3` of `f` on the open interval `(a, b)`. The function and
its first two derivatives are continuous up to the ends; the third is integrable and at
least `m`. -/
structure Bend (f : ℝ → ℝ) (m a b : ℝ) where
  d1 : ℝ → ℝ
  d2 : ℝ → ℝ
  d3 : ℝ → ℝ
  continuous : ContinuousOn f (Icc a b)
  continuous1 : ContinuousOn d1 (Icc a b)
  continuous2 : ContinuousOn d2 (Icc a b)
  deriv1 : ∀ t ∈ Ioo a b, HasDerivAt f (d1 t) t
  deriv2 : ∀ t ∈ Ioo a b, HasDerivAt d1 (d2 t) t
  deriv3 : ∀ t ∈ Ioo a b, HasDerivAt d2 (d3 t) t
  integrable3 : IntervalIntegrable d3 volume a b
  lower : ∀ t ∈ Ioo a b, m ≤ d3 t

variable {P : ℕ} {f : ℝ → ℝ} {m τ : ℝ}

/-- Restriction to a closed subinterval. -/
def Bend.restrict {a b : ℝ} (B : Bend f m a b) {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) : Bend f m c d where
  d1 := B.d1
  d2 := B.d2
  d3 := B.d3
  continuous := B.continuous.mono (Icc_subset_Icc hac hdb)
  continuous1 := B.continuous1.mono (Icc_subset_Icc hac hdb)
  continuous2 := B.continuous2.mono (Icc_subset_Icc hac hdb)
  deriv1 t ht := B.deriv1 t (Ioo_subset_Ioo hac hdb ht)
  deriv2 t ht := B.deriv2 t (Ioo_subset_Ioo hac hdb ht)
  deriv3 t ht := B.deriv3 t (Ioo_subset_Ioo hac hdb ht)
  integrable3 := B.integrable3.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le ((hac.trans hcd).trans hdb)]
    exact Icc_subset_Icc hac hdb)
  lower t ht := B.lower t (Ioo_subset_Ioo hac hdb ht)

/-- L2 in terms of `Bend`, on a panel `[c, d]` of any nonnegative length. -/
theorem Bend.misfit {c d : ℝ} (B : Bend f m c d) (hcd : c ≤ d) (hm : 0 ≤ m)
    {r : Polynomial ℝ} (hr : r.natDegree ≤ 2) :
    m ^ 2 * (d - c) ^ 7 / 100800 ≤ ∫ t in c..d, (r.eval t - f t) ^ 2 := by
  rcases hcd.eq_or_lt with rfl | hlt
  · simp
  have hd : d = c + (d - c) := by ring
  rw [hd] at B ⊢
  simp only [add_sub_cancel_left]
  exact quadratic_misfit_lower (sub_pos.mpr hlt) hm B.continuous B.continuous1 B.continuous2
    B.deriv1 B.deriv2 B.deriv3 B.integrable3 B.lower hr

/-- Knots `0 = knot 0 ≤ knot 1 ≤ ⋯ ≤ knot P` at arbitrary real positions. Equal knots
are allowed. -/
structure Seams (P : ℕ) where
  knot : ℕ → ℝ
  start : knot 0 = 0
  ordered : MonotoneOn knot (Iic P)

/-- On each open panel `v` agrees with a polynomial of degree at most two. -/
def QuadraticOn (s : Seams P) (v : ℝ → ℝ) : Prop :=
  ∀ i < P, ∃ r : Polynomial ℝ, r.natDegree ≤ 2 ∧
    ∀ t ∈ Ioo (s.knot i) (s.knot (i + 1)), v t = r.eval t

/-- On each closed panel `q` agrees with a polynomial of degree at most three. -/
def CubicOn (s : Seams P) (q : ℝ → ℝ) : Prop :=
  ∀ i < P, ∃ r : Polynomial ℝ, r.natDegree ≤ 3 ∧
    EqOn q (fun t => r.eval t) (Icc (s.knot i) (s.knot (i + 1)))

/-- The velocity of a piecewise cubic position is piecewise quadratic on the same seams. -/
theorem CubicOn.deriv {s : Seams P} {q : ℝ → ℝ} (hq : CubicOn s q) :
    QuadraticOn s (deriv q) := by
  intro i hi
  obtain ⟨r, hr, heq⟩ := hq i hi
  refine ⟨Polynomial.derivative r, (Polynomial.natDegree_derivative_le r).trans (by omega),
    fun t ht => ?_⟩
  have local_eq : q =ᶠ[nhds t] fun u => r.eval u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using heq (Ioo_subset_Icc_self hu)
  rw [local_eq.deriv_eq, Polynomial.deriv]

/-- Averaging two positions with the same seams keeps them cubic. -/
theorem CubicOn.average {s : Seams P} {x y : ℝ → ℝ} (hx : CubicOn s x) (hy : CubicOn s y) :
    CubicOn s (fun t => (x t + y t) / 2) := by
  intro i hi
  obtain ⟨r, hr, hre⟩ := hx i hi
  obtain ⟨u, hu, hue⟩ := hy i hi
  refine ⟨Polynomial.C (1 / 2) * (r + u), ?_, fun t ht => ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hr hu)
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, hre ht, hue ht]
    ring

/-- The knot clipped to the prefix `[0, τ]`. -/
def Seams.clipped (s : Seams P) (τ : ℝ) (i : ℕ) : ℝ := min (s.knot i) τ

/-- Length of a listed panel after clipping. -/
def Seams.duration (s : Seams P) (τ : ℝ) (i : ℕ) : ℝ := s.clipped τ (i + 1) - s.clipped τ i

private theorem clipped_step (s : Seams P) (τ : ℝ) {i : ℕ} (hi : i < P) :
    s.clipped τ i ≤ s.clipped τ (i + 1) :=
  min_le_min_right τ (s.ordered hi.le hi (Nat.le_succ i))

private theorem clipped_nonneg (s : Seams P) (hτ : 0 ≤ τ) {i : ℕ} (hi : i ≤ P) :
    0 ≤ s.clipped τ i :=
  le_min (s.start ▸ s.ordered (Nat.zero_le P) hi (Nat.zero_le i)) hτ

private theorem clipped_Ioo_subset (s : Seams P) (τ : ℝ) (i : ℕ) :
    Ioo (s.clipped τ i) (s.clipped τ (i + 1)) ⊆ Ioo (s.knot i) (s.knot (i + 1)) := by
  intro t ht
  have htτ : t < τ := ht.2.trans_le (min_le_right ..)
  exact ⟨lt_of_not_ge fun h => ht.1.not_ge (le_min h htτ.le), ht.2.trans_le (min_le_left ..)⟩

theorem Seams.sum_durations (s : Seams P) (hτ : 0 ≤ τ) (hcover : τ ≤ s.knot P) :
    ∑ i ∈ Finset.range P, s.duration τ i = τ := by
  calc
    _ = s.clipped τ P - s.clipped τ 0 := Finset.sum_range_sub (s.clipped τ) P
    _ = τ := by simp [clipped, s.start, hτ, hcover]

/-- **L3.** Power mean: nonnegative lengths with sum `L` over a finite index set of size
`n` have seventh powers summing to at least `L⁷ / n⁶`. -/
theorem seventh_power_sum {ι : Type*} (S : Finset ι) {l : ι → ℝ} (h : ∀ i ∈ S, 0 ≤ l i) :
    (∑ i ∈ S, l i) ^ 7 / (S.card : ℝ) ^ 6 ≤ ∑ i ∈ S, l i ^ 7 :=
  pow_sum_div_card_le_sum_pow h 6

theorem Seams.seventh_power_durations (s : Seams P) (hτ : 0 ≤ τ) (hcover : τ ≤ s.knot P) :
    τ ^ 7 / (P : ℝ) ^ 6 ≤ ∑ i ∈ Finset.range P, s.duration τ i ^ 7 := by
  have hd (i : ℕ) (hi : i ∈ Finset.range P) : 0 ≤ s.duration τ i :=
    sub_nonneg.mpr (clipped_step s τ (Finset.mem_range.mp hi))
  simpa only [s.sum_durations hτ hcover, Finset.card_range] using
    seventh_power_sum (Finset.range P) hd

/-- **L4.** Let `P` panels from `0` cover `[0, τ]` with arbitrary real seams. A velocity
that is quadratic on each open panel misses a function with third derivative at least
`m ≥ 0` on `[0, τ]` by `m² τ⁷ / (100800 P⁶)` in squared `L²` norm. Panels are clipped to
the prefix, so `τ` may lie inside a panel. The misfit is integrable without further
assumptions. -/
theorem piecewise_quadratic_misfit (B : Bend f m 0 τ) (hm : 0 ≤ m) (hτ : 0 ≤ τ) (s : Seams P)
    (hcover : τ ≤ s.knot P) {v : ℝ → ℝ} (hv : QuadraticOn s v) :
    IntervalIntegrable (fun t => (v t - f t) ^ 2) volume 0 τ ∧
      m ^ 2 * τ ^ 7 / (100800 * (P : ℝ) ^ 6) ≤ ∫ t in (0 : ℝ)..τ, (v t - f t) ^ 2 := by
  have piece (i : ℕ) (hi : i < P) :
      IntervalIntegrable (fun t => (v t - f t) ^ 2) volume (s.clipped τ i)
        (s.clipped τ (i + 1)) ∧
      m ^ 2 * s.duration τ i ^ 7 / 100800 ≤
        ∫ t in s.clipped τ i..s.clipped τ (i + 1), (v t - f t) ^ 2 := by
    obtain ⟨r, hr, heq⟩ := hv i hi
    have hlu := clipped_step s τ hi
    have hB := B.restrict (clipped_nonneg s hτ hi.le) hlu (min_le_right ..)
    have eqOn : EqOn (fun t => (r.eval t - f t) ^ 2) (fun t => (v t - f t) ^ 2)
        (uIoo (s.clipped τ i) (s.clipped τ (i + 1))) := by
      intro t ht
      rw [uIoo_of_le hlu] at ht
      simp only [heq t (clipped_Ioo_subset s τ i ht)]
    have hint : IntervalIntegrable (fun t => (r.eval t - f t) ^ 2) volume (s.clipped τ i)
        (s.clipped τ (i + 1)) :=
      ((r.continuous.continuousOn.sub hB.continuous).pow 2).intervalIntegrable_of_Icc hlu
    refine ⟨hint.congr_uIoo eqOn, ?_⟩
    rw [← intervalIntegral.integral_congr_uIoo eqOn]
    exact hB.misfit hlu hm hr
  have hends : s.clipped τ 0 = 0 ∧ s.clipped τ P = τ := by
    simp [Seams.clipped, s.start, hτ, hcover]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals fun i hi => (piece i hi).1
  have hall := IntervalIntegrable.trans_iterate fun i hi => (piece i hi).1
  rw [hends.1, hends.2] at hsum hall
  refine ⟨hall, ?_⟩
  calc
    _ = m ^ 2 / 100800 * (τ ^ 7 / (P : ℝ) ^ 6) := by ring
    _ ≤ m ^ 2 / 100800 * ∑ i ∈ Finset.range P, s.duration τ i ^ 7 :=
      mul_le_mul_of_nonneg_left (s.seventh_power_durations hτ hcover) (by positivity)
    _ = ∑ i ∈ Finset.range P, m ^ 2 * s.duration τ i ^ 7 / 100800 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.range P, ∫ t in s.clipped τ i..s.clipped τ (i + 1), (v t - f t) ^ 2 :=
      Finset.sum_le_sum fun i hi => (piece i (Finset.mem_range.mp hi)).2
    _ = _ := hsum

/-- The cubic panel constant: `m² / (100800 · 2⁷)` at `m = 16/225`. -/
theorem cubic_constant : (16 / 225 : ℝ) ^ 2 / (100800 * 128) = 1 / 2551500000 := by norm_num

/-- **L5**, conditional on stability. A competitor whose action controls its squared
velocity error against the reference velocity `f` on the first slab, where `f` bends at
rate `16/225`, pays `1 / (2551500000 P⁶)` for `P` cubic panels with arbitrary seams. -/
theorem action_gap_of_stability (B : Bend f (16 / 225) 0 (1 / 2)) (s : Seams P)
    (hcover : 1 / 2 ≤ s.knot P) {q : ℝ → ℝ} (hq : CubicOn s q) {action referenceAction : ℝ}
    (stability : (∫ t in (0 : ℝ)..1 / 2, (deriv q t - f t) ^ 2) ≤ action - referenceAction) :
    referenceAction + 1 / (2551500000 * (P : ℝ) ^ 6) ≤ action := by
  have h := (piecewise_quadratic_misfit B (by norm_num) (by norm_num) s hcover hq.deriv).2
  have e : (16 / 225 : ℝ) ^ 2 * (1 / 2) ^ 7 / (100800 * (P : ℝ) ^ 6) =
      1 / (2551500000 * (P : ℝ) ^ 6) := by ring
  linarith

/-- The same gap when stability is stated on the whole unit horizon. The second slab
contributes a nonnegative squared error. -/
theorem action_gap_of_unit_stability (B : Bend f (16 / 225) 0 (1 / 2)) (s : Seams P)
    (hcover : 1 / 2 ≤ s.knot P) {q : ℝ → ℝ} (hq : CubicOn s q) {action referenceAction : ℝ}
    (hint : IntervalIntegrable (fun t => (deriv q t - f t) ^ 2) volume (1 / 2) 1)
    (stability : (∫ t in (0 : ℝ)..1, (deriv q t - f t) ^ 2) ≤ action - referenceAction) :
    referenceAction + 1 / (2551500000 * (P : ℝ) ^ 6) ≤ action := by
  have h₀ := (piecewise_quadratic_misfit B (by norm_num) (by norm_num) s hcover hq.deriv).1
  have h₁ : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, (deriv q t - f t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  rw [← intervalIntegral.integral_add_adjacent_intervals h₀ hint] at stability
  exact action_gap_of_stability B s hcover hq (by linarith)

/-- Arithmetic of the budget: a gap `1 / (2551500000 P⁶)` below a budget within `3 · 2^-Q`
of the reference action forces `2^Q < 7654500000 P⁶`. -/
theorem panel_count_of_gap {action referenceAction H : ℝ} {Q : ℕ} (hP : P ≠ 0)
    (hgap : referenceAction + 1 / (2551500000 * (P : ℝ) ^ 6) ≤ action) (hbudget : action ≤ H)
    (hH : H - referenceAction < 3 / 2 ^ Q) : 2 ^ Q < 7654500000 * P ^ 6 := by
  have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP
  have hlt : 1 / (2551500000 * (P : ℝ) ^ 6) < 3 / 2 ^ Q := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  exact_mod_cast (by linarith : (2 : ℝ) ^ Q < 7654500000 * (P : ℝ) ^ 6)

theorem Seams.ne_zero (s : Seams P) (hτ : 0 < τ) (hcover : τ ≤ s.knot P) : P ≠ 0 := by
  rintro rfl
  rw [s.start] at hcover
  exact hτ.not_ge hcover

/-- A budget `H` within `3 · 2^-Q` of the reference action forces `2^Q < 7654500000 P⁶`. -/
theorem panel_count_of_budget (B : Bend f (16 / 225) 0 (1 / 2)) (s : Seams P)
    (hcover : 1 / 2 ≤ s.knot P) {q : ℝ → ℝ} (hq : CubicOn s q) {action referenceAction H : ℝ}
    {Q : ℕ}
    (stability : (∫ t in (0 : ℝ)..1 / 2, (deriv q t - f t) ^ 2) ≤ action - referenceAction)
    (hbudget : action ≤ H) (hH : H - referenceAction < 3 / 2 ^ Q) :
    2 ^ Q < 7654500000 * P ^ 6 :=
  panel_count_of_gap (s.ne_zero (by norm_num) hcover)
    (action_gap_of_stability B s hcover hq stability) hbudget hH

/-- The least panel count compatible with `2^Q < 7654500000 P⁶` is at least `N` once
`N - 1` panels fail it. -/
theorem panels_of_precision {Q P N : ℕ} (hN : 7654500000 * (N - 1) ^ 6 ≤ 2 ^ Q)
    (h : 2 ^ Q < 7654500000 * P ^ 6) : N ≤ P := by
  by_contra hlt
  have hle : 7654500000 * P ^ 6 ≤ 7654500000 * (N - 1) ^ 6 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
  exact lt_irrefl _ (h.trans_le (hle.trans hN))

/-- Exact instances: `Q = 64, 128, 256` need at least `37`, `59519` and `157263164501`
panels, and these counts satisfy the inequality, so the integer consequence is sharp. -/
theorem panels_at_precisions :
    (∀ P : ℕ, 2 ^ 64 < 7654500000 * P ^ 6 → 37 ≤ P) ∧ 2 ^ 64 < 7654500000 * 37 ^ 6 ∧
    (∀ P : ℕ, 2 ^ 128 < 7654500000 * P ^ 6 → 59519 ≤ P) ∧
      2 ^ 128 < 7654500000 * 59519 ^ 6 ∧
    (∀ P : ℕ, 2 ^ 256 < 7654500000 * P ^ 6 → 157263164501 ≤ P) ∧
      2 ^ 256 < 7654500000 * 157263164501 ^ 6 := by
  refine ⟨fun P => panels_of_precision (by norm_num), by norm_num,
    fun P => panels_of_precision (by norm_num), by norm_num,
    fun P => panels_of_precision (by norm_num), by norm_num⟩

/-- The count constraint is vacuous through `Q = 32`, forces a second panel from `Q = 33`
and a third from `Q = 39`. -/
theorem panel_count_thresholds :
    (∀ Q ≤ 32, 2 ^ Q < 7654500000 * 1 ^ 6) ∧
    (∀ P : ℕ, 2 ^ 33 < 7654500000 * P ^ 6 → 2 ≤ P) ∧ 2 ^ 38 < 7654500000 * 2 ^ 6 ∧
    (∀ P : ℕ, 2 ^ 39 < 7654500000 * P ^ 6 → 3 ≤ P) := by
  refine ⟨fun Q hQ => ?_, fun P => panels_of_precision (by norm_num), by norm_num,
    fun P => panels_of_precision (by norm_num)⟩
  calc
    2 ^ Q ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hQ
    _ < _ := by norm_num

namespace Control

/-- The third-derivative premise alone gives no positive misfit bound for quartic positions.
The quartic position `m t⁴ / 24` has velocity `m t³ / 6`, whose third derivative is `m`
everywhere, yet its misfit against that velocity is zero while the cubic panel bound is
positive. This says nothing about quartic competitors in the fixed model. -/
theorem quartic_misfit_unforced {m l : ℝ} (hm : 0 < m) (hl : 0 < l) :
    (∀ t, HasDerivAt (fun t => m * t ^ 4 / 24) (m * t ^ 3 / 6) t) ∧
      Nonempty (Bend (fun t => m * t ^ 3 / 6) m 0 l) ∧
      (∫ t in (0 : ℝ)..l, (deriv (fun t => m * t ^ 4 / 24) t - m * t ^ 3 / 6) ^ 2) = 0 ∧
      0 < m ^ 2 * l ^ 7 / 100800 := by
  have x (t : ℝ) := hasDerivAt_id' t
  have position (t : ℝ) : HasDerivAt (fun t => m * t ^ 4 / 24) (m * t ^ 3 / 6) t :=
    (((x t).fun_pow 4).const_mul m).div_const 24 |>.congr_deriv (by norm_num; ring)
  refine ⟨position, ⟨{
    d1 := fun t => m * t ^ 2 / 2
    d2 := fun t => m * t
    d3 := fun _ => m
    continuous := by fun_prop
    continuous1 := by fun_prop
    continuous2 := by fun_prop
    deriv1 := fun t _ => (((x t).fun_pow 3).const_mul m).div_const 6 |>.congr_deriv
      (by norm_num; ring)
    deriv2 := fun t _ => (((x t).fun_pow 2).const_mul m).div_const 2 |>.congr_deriv
      (by norm_num; ring)
    deriv3 := fun t _ => ((x t).const_mul m).congr_deriv (by ring)
    integrable3 := intervalIntegrable_const
    lower := fun _ _ => le_rfl }⟩, ?_, by positivity⟩
  simp [(position _).deriv]

end Control

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap
