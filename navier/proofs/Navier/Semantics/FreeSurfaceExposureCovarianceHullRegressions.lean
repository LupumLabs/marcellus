import Navier.Semantics.FreeSurfaceExposureCovarianceHullJoint
import Mathlib.NumberTheory.Real.Irrational

/-! Ladder D, refutations and comparisons. Each tempting claim is refuted by its exact
witness: the box formula without `t ≥ 0` (D1), the ends of `B'` without `± √d₀` and the
uncut `B` (D2), the closed hull read as attained (D3), rational endpoints (D5), the two-stage
interval evaluation (D6), the substitution `u = a + b` (D7), vertex sufficiency (D10), and
the existing joint tests read as exact (D19). D9: the hull and the decision are monotone
under widening. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions

open Set FreeSurfaceExposureCovariance FreeSurfaceExposureCovarianceHull
open FreeSurfaceExposureCovarianceHull.Witness

set_option autoImplicit false

noncomputable section

/-! ### Helpers -/

theorem sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 :=
  ⟨Real.one_lt_sqrt_two, Real.sqrt_two_lt_three_halves⟩

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

theorem freeLower_eq_of {w : Witness} {L : ℝ} (hn : w.Nondegenerate)
    (hlb : ∀ x ∈ w.range, L ≤ x) {a b c d : ℝ} (hc : w.Closed a b c d)
    (he : change a b c d = L) : w.freeLower = L :=
  le_antisymm (he ▸ hc.lower_le_change) ((free_hull hn).2.2.1.2 hlb)

theorem freeUpper_eq_of {w : Witness} {U : ℝ} (hn : w.Nondegenerate)
    (hub : ∀ x ∈ w.range, x ≤ U) {a b c d : ℝ} (hc : w.Closed a b c d)
    (he : change a b c d = U) : w.freeUpper = U :=
  le_antisymm ((free_hull hn).2.2.2.2 hub) (he ▸ hc.change_le_upper)

theorem mem_range_of_pos {w : Witness} {a b c d : ℝ} (hc : w.Closed a b c d) (ht : b ^ 2 < d) :
    change a b c d ∈ w.range :=
  ⟨_, _, _, _, _, hc.consistent_of_pos ht, rfl⟩

/-! ### The relaxed bounds off `Nondegenerate` -/

/-- `A = B = D = [0, 0]`, `C = [-1, 1]`: the zero stratum with a wide cross interval. -/
def zeroWitness : Witness := ⟨0, 0, 0, 0, -1, 1, 0, 0⟩

theorem zero_range : zeroWitness.range = {0} := by
  ext x
  constructor
  · rintro ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
    simp only [zeroWitness, mem_Icc] at ha hb hd
    have ha0 : a = 0 := le_antisymm ha.2 ha.1
    have hb0 : b = 0 := le_antisymm hb.2 hb.1
    have hd0 : d = 0 := le_antisymm hd.2 hd.1
    subst ha0 hb0 hd0
    have hm := cross_eq_zero_of_omitted_zero hadm (by ring)
    simp only [mem_singleton_iff, change]
    linarith
  · rintro rfl
    have hc : zeroWitness.Closed 0 0 0 0 := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [zeroWitness]
    exact ⟨_, _, _, _, _, hc.consistent_of_cross (by ring), by norm_num [change]⟩

theorem zero_relaxed : zeroWitness.freeLower = -2 ∧ zeroWitness.freeUpper = 2 := by
  constructor
  · norm_num [Witness.freeLower, Witness.lowerAt, Witness.phi, Witness.clampCut, clampTo,
      Witness.cutLo, Witness.cutHi, zeroWitness]
  · norm_num [Witness.freeUpper, Witness.upperAt, Witness.clampCut, clampTo, Witness.cutLo,
      Witness.cutHi, zeroWitness, g]

/-- Refutes reading `Closed` as the closure of `K`: every point of `K` has `c = 0`, a closed
condition, yet `(a, b, c, d) = (0, 0, 1, 0)` lies in `Closed`. -/
theorem closed_is_relaxation :
    zeroWitness.Closed 0 0 1 0 ∧ ∀ a b c d v, zeroWitness.Consistent a b c d v → c = 0 := by
  refine ⟨by refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [zeroWitness], ?_⟩
  rintro a b c d v ⟨⟨ha, hb, -, hd⟩, hadm⟩
  simp only [zeroWitness, mem_Icc] at ha hb hd
  have ha0 : a = 0 := le_antisymm ha.2 ha.1
  have hb0 : b = 0 := le_antisymm hb.2 hb.1
  have hd0 : d = 0 := le_antisymm hd.2 hd.1
  subst ha0 hb0 hd0
  have hm := cross_eq_zero_of_omitted_zero hadm (by ring)
  linarith

/-- Refutes reading the threshold predicates as source comparisons off `Nondegenerate`: they
compare with the relaxed bounds `[-2, 2]`, the source corrections are all `0`, and
`rootFreeDecision` still accepts at `eps = 0`. -/
theorem threshold_predicates_need_nondegenerate :
    ¬ zeroWitness.Nondegenerate ∧ zeroWitness.sourceChanges = {0} ∧
      ¬ zeroWitness.UpperLe 0 ∧ ¬ zeroWitness.LowerGe 0 ∧
      zeroWitness.rootFreeDecision 0 = .accept := by
  have hO : zeroWitness.Ordered := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [zeroWitness]
  have hn : zeroWitness.bNear ^ 2 ≤ zeroWitness.dHi := by norm_num [zeroWitness, Witness.bNear]
  have hs : zeroWitness.sourceChanges = {0} := by rw [sourceChanges_eq_range, zero_range]
  refine ⟨?_, hs, ?_, ?_, ?_⟩
  · rintro ⟨-, h⟩
    norm_num [zeroWitness, Witness.bNear] at h
  · rw [← freeUpper_le_iff hO hn, zero_relaxed.2]; norm_num
  · rw [← le_freeLower_iff hO hn, zero_relaxed.1]; norm_num
  · rw [← freeHullDecision_eq_rootFree, freeHullDecision_accept_iff le_rfl, hs]
    exact ⟨⟨0, rfl⟩, fun x hx => by rw [hx]; simp⟩

open Classical in
/-- `rootFreeDecision` with the zero-stratum branch dropped. -/
def rootFreeWithoutStratum (w : Witness) (eps : ℝ) : Verdict :=
  if w.FreeEmpty ∨ eps < 0 then .rejected
  else if w.LowerGe (-eps) ∧ w.UpperLe eps then .accept
  else if w.UpperLt (-eps) ∨ w.LowerGt eps then .violation
  else .unresolved

/-- Kills dropping the zero-stratum branch of `rootFreeDecision`: the mutated decision is
unresolved where the decision accepts, and every source has correction `0`. -/
theorem stratum_branch_needed :
    rootFreeWithoutStratum zeroWitness 0 = .unresolved ∧ zeroWitness.rootFreeDecision 0 = .accept ∧
      zeroWitness.sourceChanges = {0} := by
  obtain ⟨-, hs, hU, hL, hacc⟩ := threshold_predicates_need_nondegenerate
  have hO : zeroWitness.Ordered := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [zeroWitness]
  have hn : zeroWitness.bNear ^ 2 ≤ zeroWitness.dHi := by norm_num [zeroWitness, Witness.bNear]
  have hne : ¬ zeroWitness.FreeEmpty := by
    rw [← exists_consistent_iff, ← range_nonempty_iff, ← sourceChanges_eq_range, hs]
    exact ⟨0, rfl⟩
  have hUt : ¬ zeroWitness.UpperLt 0 := by
    rw [← freeUpper_lt_iff hO hn, zero_relaxed.2]; norm_num
  have hLt : ¬ zeroWitness.LowerGt 0 := by
    rw [← lt_freeLower_iff hO hn, zero_relaxed.1]; norm_num
  refine ⟨?_, hacc, hs⟩
  unfold rootFreeWithoutStratum
  rw [neg_zero, if_neg (by push Not; exact ⟨hne, le_rfl⟩), if_neg (by tauto),
    if_neg (by tauto)]

/-! ### D1: the rectangle formula needs `t ≥ 0` -/

/-- D1 applied to the full rectangle `A × B`, with `t ≥ 0` and the zero stratum dropped. -/
def boxLower (w : Witness) : ℝ :=
  2 * w.cLo + w.dLo + min (min (g w.aLo w.bLo) (g w.aLo w.bHi)) (min (g w.aHi w.bLo) (g w.aHi w.bHi))

def boxUpper (w : Witness) : ℝ :=
  2 * w.cHi + w.dHi +
    max (g w.aLo (clampTo w.bLo w.bHi (-w.aLo))) (g w.aHi (clampTo w.bLo w.bHi (-w.aHi)))

theorem box_formula_sound (w : Witness) : w.range ⊆ Icc (boxLower w) (boxUpper w) := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, _⟩, rfl⟩
  have e : change a b c d = 2 * c + d + g a b := by rw [change_eq_square_form]; unfold g; ring
  rw [e]
  have h1 := min_vertices_le_g ha hb
  have h2 := g_le_max (hb.1.trans hb.2) ha hb
  exact ⟨by unfold boxLower; linarith [hc.1, hd.1], by unfold boxUpper; linarith [hc.2, hd.2]⟩

def d1Witness : Witness := ⟨0, 0, 0, 1, 0, 0, 0, 1⟩

theorem d1_box : boxLower d1Witness = -1 ∧ boxUpper d1Witness = 1 := by
  norm_num [boxLower, boxUpper, d1Witness, g, clampTo]

theorem d1_range : d1Witness.range = Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
    simp only [d1Witness, mem_Icc] at ha hb hc hd
    have ha0 : a = 0 := le_antisymm ha.2 ha.1
    have hc0 : c = 0 := le_antisymm hc.2 hc.1
    have ht := hadm.omitted
    subst ha0 hc0
    unfold change
    constructor <;> nlinarith
  · rintro ⟨h0, h1⟩
    have hc : d1Witness.Closed 0 0 0 x := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [d1Witness, h0, h1]
    exact ⟨_, _, _, _, _, hc.consistent_of_cross (by ring), by unfold change; ring⟩

/-- D1 is false for `K`. Kills the rectangle formula as the lower end: D1 over `A × B`, with
`t ≥ 0` and the cut dropped, is not the infimum of the source corrections. -/
theorem box_formula_is_not_hull : ¬ IsGLB d1Witness.sourceChanges (boxLower d1Witness) := by
  rw [sourceChanges_eq_range, d1_range]
  intro h
  have := h.unique (isGLB_Icc (by norm_num : (0 : ℝ) ≤ 1))
  rw [d1_box.1] at this
  norm_num at this

/-! ### D2: both candidate kinds are needed -/

def d2Low : Witness := ⟨-1 / 2, -1 / 2, 0, 2, 0, 0, 2, 4⟩

/-- The lower end from the ends of `B'` only, without `± √d₀`. -/
def endsLower (w : Witness) : ℝ :=
  2 * w.cLo + min (min (w.phi w.aLo w.cutLo) (w.phi w.aLo w.cutHi))
    (min (w.phi w.aHi w.cutLo) (w.phi w.aHi w.cutHi))

theorem d2Low_cut : d2Low.cutLo = 0 ∧ d2Low.cutHi = 2 := by
  simp only [Witness.cutLo, Witness.cutHi, d2Low, sqrt_four]
  norm_num

theorem d2Low_endsLower : endsLower d2Low = 2 := by
  rw [endsLower, d2Low_cut.1, d2Low_cut.2]
  norm_num [Witness.phi, d2Low]

theorem d2Low_nondegenerate : d2Low.Nondegenerate := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d2Low, Witness.bNear]

theorem d2Low_change {a b c d v : ℝ} (h : d2Low.Consistent a b c d v) :
    a = -1 / 2 ∧ c = 0 ∧ 0 ≤ b ∧ b ≤ 2 ∧ 2 ≤ d ∧ d ≤ 4 ∧ b ^ 2 ≤ d ∧
      change a b c d = b + d - b ^ 2 := by
  obtain ⟨⟨ha, hb, hc, hd⟩, hadm⟩ := h
  simp only [d2Low, mem_Icc] at ha hb hc hd
  have ha0 : a = -1 / 2 := le_antisymm ha.2 ha.1
  have hc0 : c = 0 := le_antisymm hc.2 hc.1
  have ht := hadm.omitted
  subst ha0 hc0
  exact ⟨rfl, rfl, hb.1, hb.2, hd.1, hd.2, by linarith, by unfold change; ring⟩

theorem d2Low_lower_bound : ∀ x ∈ d2Low.range, Real.sqrt 2 ≤ x := by
  rintro _ ⟨a, b, c, d, v, h, rfl⟩
  obtain ⟨-, -, hb0, hb2, hd2, -, hbd, e⟩ := d2Low_change h
  rw [e]
  have hs := sq_sqrt_two
  have ⟨hs1, hs2⟩ := sqrt_two_bounds
  rcases le_total b (Real.sqrt 2) with hb | hb
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ b + Real.sqrt 2 - 1)]
  · nlinarith

/-- D2: the infimum is `√2`, reached only in the closure. -/
theorem d2Low_freeLower : d2Low.freeLower = Real.sqrt 2 := by
  have ⟨hs1, hs2⟩ := sqrt_two_bounds
  refine freeLower_eq_of d2Low_nondegenerate d2Low_lower_bound
    (a := -1 / 2) (b := Real.sqrt 2) (c := 0) (d := 2) ?_ ?_
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [d2Low, mem_Icc]) <;>
      first | (constructor <;> linarith) | (rw [sq_sqrt_two])
  · unfold change; rw [sq_sqrt_two]; ring

/-- A consistent source with correction `7/4`, below the ends-only bound `2`. -/
theorem d2Low_seven_quarters : (7 / 4 : ℝ) ∈ d2Low.range := by
  have hc : d2Low.Closed (-1 / 2) (3 / 2) 0 (5 / 2) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d2Low]
  have := mem_range_of_pos hc (by norm_num)
  rwa [show change (-1 / 2) (3 / 2) 0 (5 / 2) = 7 / 4 by norm_num [change]] at this

/-- Kills dropping the `± √d₀` candidates from `lowerAt`: the ends-only lower end exceeds the
correction of a fitting source. -/
theorem ends_only_is_not_lower_bound : ¬ ∀ x ∈ d2Low.sourceChanges, endsLower d2Low ≤ x := by
  rw [sourceChanges_eq_range]
  intro h
  have := h _ d2Low_seven_quarters
  rw [d2Low_endsLower] at this
  norm_num at this

/-- Refutes reading the lower end as attained: no source reaches `freeLower = √2`. -/
theorem d2Low_inf_not_attained : Real.sqrt 2 ∉ d2Low.range := by
  rintro ⟨a, b, c, d, v, h, he⟩
  obtain ⟨ha, hc, hb0, hb2, hd2, -, hbd, e⟩ := d2Low_change h
  have hs := sq_sqrt_two
  have ⟨hs1, hs2⟩ := sqrt_two_bounds
  rw [e] at he
  have hb : b ≤ Real.sqrt 2 := by nlinarith
  have hb' : Real.sqrt 2 ≤ b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ b + Real.sqrt 2 - 1)]
  have hbe : b = Real.sqrt 2 := le_antisymm hb hb'
  have hdd : d = b ^ 2 := by rw [hbe] at he ⊢; nlinarith
  have hm := cross_eq_zero_of_omitted_zero h.2 (by rw [hdd]; ring)
  rw [ha, hc, hbe] at hm
  linarith

def d2High : Witness := ⟨-1, -1, 0, 1, 0, 0, 0, 1 / 2⟩

theorem d2High_boxUpper : boxUpper d2High = 3 / 2 := by
  norm_num [boxUpper, d2High, g, clampTo]

theorem d2High_nondegenerate : d2High.Nondegenerate := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d2High, Witness.bNear]

theorem d2High_upper_bound : ∀ x ∈ d2High.range, x ≤ Real.sqrt 2 := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
  simp only [d2High, mem_Icc] at ha hb hc hd
  have ha0 : a = -1 := le_antisymm ha.2 ha.1
  have hc0 : c = 0 := le_antisymm hc.2 hc.1
  have ht := hadm.omitted
  subst ha0 hc0
  have hs := sq_sqrt_two
  have ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hbs : b ≤ Real.sqrt 2 / 2 := by nlinarith
  unfold change
  nlinarith [mul_nonneg (sub_nonneg.mpr hbs) (by linarith : 0 ≤ 2 - Real.sqrt 2 / 2 - b)]

/-- D2: the cut at `√d₁` is needed; the uncut formula gives `3/2`, the supremum is `√2`. -/
theorem d2High_freeUpper : d2High.freeUpper = Real.sqrt 2 := by
  have ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hs := sq_sqrt_two
  refine freeUpper_eq_of d2High_nondegenerate d2High_upper_bound
    (a := -1) (b := Real.sqrt 2 / 2) (c := 0) (d := 1 / 2) ?_ ?_
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [d2High, mem_Icc]) <;>
      first | (constructor <;> linarith) | (nlinarith)
  · unfold change; nlinarith

/-- Kills clamping into `B` instead of `B'` (dropping the cut at `± √d₁`) in the upper end:
the uncut value is not the supremum of the source corrections. -/
theorem uncut_upper_is_not_hull : ¬ IsLUB d2High.sourceChanges (boxUpper d2High) := by
  rw [sourceChanges_eq_range]
  intro h
  have := h.unique (free_hull d2High_nondegenerate).2.2.2
  rw [d2High_freeUpper, d2High_boxUpper] at this
  linarith [sqrt_two_bounds.2]

/-! ### D3: an open end, and what Violation misses -/

def d3Witness : Witness := ⟨0, 0, 0, 0, 1 / 2, 1 / 2, 0, 1⟩

theorem d3_range : d3Witness.range = Ioc 1 2 := by
  ext x
  constructor
  · rintro ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
    simp only [d3Witness, mem_Icc] at ha hb hc hd
    have ha0 : a = 0 := le_antisymm ha.2 ha.1
    have hb0 : b = 0 := le_antisymm hb.2 hb.1
    have hc0 : c = 1 / 2 := le_antisymm hc.2 hc.1
    subst ha0 hb0 hc0
    have hpos : 0 < d := by
      rcases hd.1.lt_or_eq with h | h
      · exact h
      · have := cross_eq_zero_of_omitted_zero hadm (by rw [← h]; ring)
        norm_num at this
    unfold change
    constructor <;> nlinarith [hd.2]
  · rintro ⟨h1, h2⟩
    have hc : d3Witness.Closed 0 0 (1 / 2) (x - 1) := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [d3Witness, mem_Icc]) <;>
        first | (constructor <;> linarith) | (norm_num; linarith)
    have := mem_range_of_pos hc (by norm_num; linarith)
    rwa [show change 0 0 (1 / 2) (x - 1) = x by unfold change; ring] at this

theorem d3_nonempty : ¬ d3Witness.FreeEmpty := by
  rw [← exists_consistent_iff, ← range_nonempty_iff, d3_range]
  exact ⟨2, by norm_num⟩

theorem d3_hull : d3Witness.hullLower = 1 ∧ d3Witness.hullUpper = 2 := by
  obtain ⟨hL, hU⟩ := hull_bounds d3_nonempty
  rw [d3_range] at hL hU
  exact ⟨hL.unique (isGLB_Ioc (by norm_num)), hU.unique (isLUB_Ioc (by norm_num))⟩

theorem d3_every_source_violates : ∀ x ∈ d3Witness.sourceChanges, 1 < |x| := by
  rw [sourceChanges_eq_range, d3_range]
  rintro x ⟨h1, -⟩
  rw [abs_of_pos (by linarith)]; exact h1

theorem d3_decision_unresolved : d3Witness.freeHullDecision 1 = .unresolved := by
  rw [freeHullDecision_of_nonempty d3_nonempty, d3_hull.1, d3_hull.2]
  refine verdict_unresolved_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨-, h⟩; norm_num at h
  · rintro (h | h) <;> norm_num at h

theorem d3_open_end : d3Witness.hullLower = 1 ∧ d3Witness.hullLower ∉ d3Witness.sourceChanges := by
  refine ⟨d3_hull.1, ?_⟩
  rw [d3_hull.1, sourceChanges_eq_range, d3_range]
  simp

/-- Refutes reading Violation as complete: every source violates, the verdict is
unresolved, because the lower end `1` is not attained. -/
theorem free_violation_is_not_complete :
    ¬ ∀ (w : Witness) (eps : ℝ), 0 ≤ eps → w.sourceChanges.Nonempty →
      (∀ x ∈ w.sourceChanges, eps < |x|) → w.freeHullDecision eps = .violation := by
  intro h
  have hne : d3Witness.sourceChanges.Nonempty := by
    rw [sourceChanges_eq_range, d3_range]; exact ⟨2, by norm_num⟩
  have := h d3Witness 1 zero_le_one hne d3_every_source_violates
  rw [d3_decision_unresolved] at this
  exact Verdict.noConfusion this

/-! ### D5: an irrational end without `V` -/

def d5Witness : Witness := ⟨-1, -1, -2, -1, 0, 0, 2, 2⟩

theorem d5_nondegenerate : d5Witness.Nondegenerate := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d5Witness, Witness.bNear]

theorem d5_subset : d5Witness.range ⊆ Ioc (-2 * Real.sqrt 2) (-1) := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
  simp only [d5Witness, mem_Icc] at ha hb hc hd
  have ha0 : a = -1 := le_antisymm ha.2 ha.1
  have hc0 : c = 0 := le_antisymm hc.2 hc.1
  have hd0 : d = 2 := le_antisymm hd.2 hd.1
  subst ha0 hc0 hd0
  have hpos : b ^ 2 < 2 := by
    rcases hadm.omitted.lt_or_eq with h | h
    · linarith
    · have := cross_eq_zero_of_omitted_zero hadm h.symm
      linarith [hb.2]
  have hs := sq_sqrt_two
  have ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hbs : -Real.sqrt 2 < b := by nlinarith [hb.2]
  unfold change
  constructor
  · nlinarith [mul_pos (by linarith : 0 < b + Real.sqrt 2) (by linarith [hb.2] : 0 < Real.sqrt 2 + 2 - b)]
  · nlinarith [hb.2]

theorem d5_free : d5Witness.freeLower = -2 * Real.sqrt 2 ∧ d5Witness.freeUpper = -1 := by
  have ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hs := sq_sqrt_two
  constructor
  · refine freeLower_eq_of d5_nondegenerate (fun x hx => (d5_subset hx).1.le)
      (a := -1) (b := -Real.sqrt 2) (c := 0) (d := 2) ?_ ?_
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [d5Witness, mem_Icc]) <;>
        first | (constructor <;> linarith) | (nlinarith)
    · unfold change; nlinarith
  · refine freeUpper_eq_of d5_nondegenerate (fun x hx => (d5_subset hx).2)
      (a := -1) (b := -1) (c := 0) (d := 2) ?_ ?_
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d5Witness]
    · norm_num [change]

/-- D5: the range is `(-2√2, -1]`. -/
theorem d5_range : d5Witness.range = Ioc (-2 * Real.sqrt 2) (-1) := by
  refine Subset.antisymm d5_subset fun x hx => ?_
  rcases hx.2.lt_or_eq with h | h
  · have := (free_hull d5_nondegenerate).1
    rw [d5_free.1, d5_free.2] at this
    exact this ⟨hx.1, h⟩
  · rw [h]
    have hc : d5Witness.Closed (-1) (-1) 0 2 := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d5Witness]
    have := mem_range_of_pos hc (by norm_num)
    rwa [show change (-1) (-1) 0 2 = -1 by norm_num [change]] at this

/-- Refutes rational ends without `V`: the lower end `-2√2` is irrational. -/
theorem d5_lower_irrational : Irrational d5Witness.freeLower := by
  rw [d5_free.1]
  have := irrational_sqrt_two.intCast_mul (m := -2) (by norm_num)
  simpa using this

/-! ### D6: the two-stage evaluation is not the hull -/

def witnessBox (w : Witness) : MomentBox :=
  ⟨w.aLo, w.aHi, w.bLo, w.bHi, w.cLo, w.cHi, w.dLo, w.dHi⟩

theorem two_stage_sound (w : Witness) : w.range ⊆ Icc (witnessBox w).lower (witnessBox w).upper := by
  rintro _ ⟨a, b, c, d, v, ⟨hbox, hadm⟩, rfl⟩
  have ht : b ^ 2 ≤ d := by linarith [hadm.omitted]
  exact MomentBox.change_mem (w := witnessBox w) hbox ht

def s6Witness : Witness := ⟨1, 1, -5 / 4, -3 / 4, -25 / 16, -25 / 16, 17 / 8, 17 / 8⟩

theorem s6_two_stage : (witnessBox s6Witness).lower = -17 / 16 ∧ (witnessBox s6Witness).upper = 15 / 16 := by
  norm_num [witnessBox, s6Witness, MomentBox.lower, MomentBox.upper, MomentBox.crossLower,
    MomentBox.crossUpper, MomentBox.omittedLower, MomentBox.omittedUpper, productLower,
    productUpper, squareLower, squareUpper, max_def, min_def]

theorem s6_nondegenerate : s6Witness.Nondegenerate := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [s6Witness, Witness.bNear]

theorem s6_bounds : ∀ x ∈ s6Witness.range, -1 / 16 ≤ x ∧ x ≤ 0 := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, -⟩, rfl⟩
  simp only [s6Witness, mem_Icc] at ha hb hc hd
  have ha0 : a = 1 := le_antisymm ha.2 ha.1
  have hc0 : c = -25 / 16 := le_antisymm hc.2 hc.1
  have hd0 : d = 17 / 8 := le_antisymm hd.2 hd.1
  subst ha0 hc0 hd0
  unfold change
  constructor <;> nlinarith [hb.1, hb.2, sq_nonneg (1 + b)]

theorem s6_free : s6Witness.freeLower = -1 / 16 ∧ s6Witness.freeUpper = 0 := by
  constructor
  · refine freeLower_eq_of s6_nondegenerate (fun x hx => (s6_bounds x hx).1)
      (a := 1) (b := -5 / 4) (c := -25 / 16) (d := 17 / 8) ?_ (by norm_num [change])
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [s6Witness]
  · refine freeUpper_eq_of s6_nondegenerate (fun x hx => (s6_bounds x hx).2)
      (a := 1) (b := -1) (c := -25 / 16) (d := 17 / 8) ?_ (by norm_num [change])
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [s6Witness]

/-- D6. Kills replacing the hull by the two-stage interval evaluation: on S6 both ends differ,
`[-17/16, 15/16]` against `[-1/16, 0]`. -/
theorem two_stage_is_not_hull :
    (witnessBox s6Witness).lower < s6Witness.freeLower ∧ s6Witness.freeUpper < (witnessBox s6Witness).upper := by
  rw [s6_two_stage.1, s6_two_stage.2, s6_free.1, s6_free.2]
  norm_num

/-- The ratio family: `a = 1`, `B = [-1 - ε/2, -1 + ε/2]`, `C = {0}`, `D = {3}`. -/
def ratioWitness (ε : ℝ) : Witness := ⟨1, 1, -1 - ε / 2, -1 + ε / 2, 0, 0, 3, 3⟩

theorem ratio_two_stage {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (witnessBox (ratioWitness ε)).upper - (witnessBox (ratioWitness ε)).lower = 4 * ε := by
  have hpu : productUpper 1 1 (-1 - ε / 2) (-1 + ε / 2) = -1 + ε / 2 := by
    simp only [productUpper, one_mul, max_self]; exact max_eq_right (by linarith)
  have hpl : productLower 1 1 (-1 - ε / 2) (-1 + ε / 2) = -1 - ε / 2 := by
    simp only [productLower, one_mul, min_self]; exact min_eq_left (by linarith)
  have hsu : squareUpper (-1 - ε / 2) (-1 + ε / 2) = (-1 - ε / 2) ^ 2 := by
    unfold squareUpper; exact max_eq_left (by nlinarith)
  have hsl : squareLower (-1 - ε / 2) (-1 + ε / 2) = (-1 + ε / 2) ^ 2 := by
    unfold squareLower
    rw [if_neg (by intro h; linarith [h.2])]
    exact min_eq_right (by nlinarith)
  simp only [witnessBox, ratioWitness, MomentBox.lower, MomentBox.upper, MomentBox.crossLower,
    MomentBox.crossUpper, MomentBox.omittedLower, MomentBox.omittedUpper, hpu, hpl, hsu, hsl]
  rw [max_eq_right (by nlinarith)]
  ring

theorem ratio_nondegenerate {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : (ratioWitness ε).Nondegenerate := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [ratioWitness, Witness.bNear] <;> try linarith
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  nlinarith

theorem ratio_bounds {ε : ℝ} : ∀ x ∈ (ratioWitness ε).range, 4 - ε ^ 2 / 4 ≤ x ∧ x ≤ 4 := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, -⟩, rfl⟩
  simp only [ratioWitness, mem_Icc] at ha hb hc hd
  have ha0 : a = 1 := le_antisymm ha.2 ha.1
  have hc0 : c = 0 := le_antisymm hc.2 hc.1
  have hd0 : d = 3 := le_antisymm hd.2 hd.1
  subst ha0 hc0 hd0
  unfold change
  constructor
  · nlinarith [mul_nonneg (by linarith [hb.1] : 0 ≤ 1 + b + ε / 2) (by linarith [hb.2] : 0 ≤ ε / 2 - (1 + b))]
  · nlinarith [sq_nonneg (1 + b)]

/-- The hull of the ratio family is `[4 - ε²/4, 4]`, width `ε²/4`. -/
theorem ratio_range {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (ratioWitness ε).freeLower = 4 - ε ^ 2 / 4 ∧ (ratioWitness ε).freeUpper = 4 ∧
      (ratioWitness ε).range = Icc (4 - ε ^ 2 / 4) 4 := by
  have hn := ratio_nondegenerate h0.le h1
  have hlo : (ratioWitness ε).Closed 1 (-1 - ε / 2) 0 3 := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [ratioWitness, mem_Icc]) <;>
      first | (constructor <;> linarith) | nlinarith
  have hhi : (ratioWitness ε).Closed 1 (-1) 0 3 := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [ratioWitness, mem_Icc]) <;>
      first | (constructor <;> linarith) | norm_num
  have elo : change 1 (-1 - ε / 2) 0 3 = 4 - ε ^ 2 / 4 := by unfold change; ring
  have ehi : change 1 (-1) 0 3 = 4 := by norm_num [change]
  have hL := freeLower_eq_of hn (fun x hx => (ratio_bounds x hx).1) hlo elo
  have hU := freeUpper_eq_of hn (fun x hx => (ratio_bounds x hx).2) hhi ehi
  refine ⟨hL, hU, Subset.antisymm (fun x hx => ratio_bounds x hx) fun x hx => ?_⟩
  rcases hx.1.lt_or_eq with h | h
  · rcases hx.2.lt_or_eq with h' | h'
    · have := (free_hull hn).1
      rw [hL, hU] at this
      exact this ⟨h, h'⟩
    · rw [h', ← ehi]; exact mem_range_of_pos hhi (by norm_num)
  · rw [← h, ← elo]; exact mem_range_of_pos hlo (by nlinarith)

/-- D6. Refutes a bounded overestimate of the two-stage evaluation: the ratio of its width to
the hull width is `16/ε`, unbounded. -/
theorem two_stage_ratio_unbounded (N : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      N * ((ratioWitness ε).freeUpper - (ratioWitness ε).freeLower) <
        (witnessBox (ratioWitness ε)).upper - (witnessBox (ratioWitness ε)).lower := by
  set ε : ℝ := 1 / (|N| + 1)
  have hN : 0 < |N| + 1 := by positivity
  have h0 : 0 < ε := by positivity
  have h1 : ε ≤ 1 := by
    rw [div_le_one hN]; linarith [abs_nonneg N]
  refine ⟨ε, h0, h1, ?_⟩
  obtain ⟨hL, hU, -⟩ := ratio_range h0 h1
  rw [hL, hU, ratio_two_stage h0.le h1]
  have hεN : ε * (|N| + 1) = 1 := one_div_mul_cancel hN.ne'
  have : N * (4 - (4 - ε ^ 2 / 4)) = ε * (N * ε) / 4 := by ring
  rw [this]
  have hNε : N * ε ≤ |N| * ε := mul_le_mul_of_nonneg_right (le_abs_self N) h0.le
  have : |N| * ε < 1 := by nlinarith
  nlinarith

/-! ### D7: the substitution `u = a + b` with independent intervals -/

def substitutionLower (w : Witness) : ℝ :=
  2 * w.cLo + w.dLo + squareLower w.aLo w.aHi - squareUpper (w.aLo + w.bLo) (w.aHi + w.bHi)

def substitutionUpper (w : Witness) : ℝ :=
  2 * w.cHi + w.dHi + squareUpper w.aLo w.aHi - squareLower (w.aLo + w.bLo) (w.aHi + w.bHi)

theorem substitution_sound (w : Witness) :
    w.range ⊆ Icc (substitutionLower w) (substitutionUpper w) := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, -⟩, rfl⟩
  have hu : a + b ∈ Icc (w.aLo + w.bLo) (w.aHi + w.bHi) :=
    ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩
  have h1 := square_mem ha
  have h2 := square_mem hu
  rw [change_eq_square_form]
  exact ⟨by unfold substitutionLower; linarith [hc.1, hd.1, h1.1, h2.2],
    by unfold substitutionUpper; linarith [hc.2, hd.2, h1.2, h2.1]⟩

def d7Witness : Witness := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

theorem d7_substitution : substitutionLower d7Witness = -1 ∧ substitutionUpper d7Witness = 1 := by
  norm_num [substitutionLower, substitutionUpper, d7Witness, squareLower, squareUpper]

theorem d7_range : d7Witness.range = {0} := by
  ext x
  constructor
  · rintro ⟨a, b, c, d, v, ⟨⟨-, hb, hc, hd⟩, -⟩, rfl⟩
    simp only [d7Witness, mem_Icc] at hb hc hd
    have hb0 : b = 0 := le_antisymm hb.2 hb.1
    have hc0 : c = 0 := le_antisymm hc.2 hc.1
    have hd0 : d = 0 := le_antisymm hd.2 hd.1
    subst hb0 hc0 hd0
    simp [change]
  · rintro rfl
    have hc : d7Witness.Closed 0 0 0 0 := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d7Witness]
    exact ⟨_, _, _, _, _, hc.consistent_of_cross (by ring), by norm_num [change]⟩

/-- D7. Kills the substitution `u = a + b` with independent intervals: it gives `[-1, 1]`
against the decision's hull `[0, 0]`, and every source gives `0`. -/
theorem substitution_is_not_hull :
    substitutionLower d7Witness < d7Witness.hullLower ∧
      d7Witness.hullUpper < substitutionUpper d7Witness ∧ d7Witness.sourceChanges = {0} := by
  have hdeg : ¬ d7Witness.bNear ^ 2 < d7Witness.dHi := by norm_num [d7Witness, Witness.bNear]
  simp only [Witness.hullLower, Witness.hullUpper, if_neg hdeg]
  rw [d7_substitution.1, d7_substitution.2, sourceChanges_eq_range]
  exact ⟨by norm_num, by norm_num, d7_range⟩

/-! ### D10: vertex values are not enough -/

def vertexValues (w : Witness) : Set ℝ :=
  {x | ∃ a ∈ ({w.aLo, w.aHi} : Set ℝ), ∃ b ∈ ({w.bLo, w.bHi} : Set ℝ),
    ∃ c ∈ ({w.cLo, w.cHi} : Set ℝ), ∃ d ∈ ({w.dLo, w.dHi} : Set ℝ), change a b c d = x}

def d10Witness : Witness := ⟨1, 1, -5 / 4, -3 / 4, -17 / 16, -17 / 16, 17 / 8, 17 / 8⟩

theorem d10_vertices : ∀ x ∈ vertexValues d10Witness, x = 15 / 16 := by
  rintro _ ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
  simp only [d10Witness, mem_insert_iff, mem_singleton_iff, or_self] at ha hb hc hd
  subst ha hc hd
  rcases hb with rfl | rfl <;> norm_num [change]

theorem d10_source : (1 : ℝ) ∈ d10Witness.sourceChanges := by
  rw [sourceChanges_eq_range]
  have hc : d10Witness.Closed 1 (-1) (-17 / 16) (17 / 8) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [d10Witness]
  have := mem_range_of_pos hc (by norm_num)
  rwa [show change 1 (-1) (-17 / 16) (17 / 8) = 1 by norm_num [change]] at this

/-- D10. Kills evaluating `ΔV` at the box vertices only: every vertex gives `15/16`, a fitting
source gives `1`. -/
theorem vertex_sufficiency_is_false :
    ¬ ∀ (w : Witness) (eps : ℝ), (∀ x ∈ vertexValues w, |x| ≤ eps) →
      ∀ x ∈ w.sourceChanges, |x| ≤ eps := by
  intro h
  have := h d10Witness (15 / 16) (fun x hx => by rw [d10_vertices x hx]; norm_num) 1 d10_source
  norm_num at this

/-! ### D9: monotone under widening -/

def Within (w w' : Witness) : Prop :=
  w'.aLo ≤ w.aLo ∧ w.aHi ≤ w'.aHi ∧ w'.bLo ≤ w.bLo ∧ w.bHi ≤ w'.bHi ∧
    w'.cLo ≤ w.cLo ∧ w.cHi ≤ w'.cHi ∧ w'.dLo ≤ w.dLo ∧ w.dHi ≤ w'.dHi

theorem range_mono {w w' : Witness} (h : Within w w') : w.range ⊆ w'.range := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨ha, hb, hc, hd⟩, hadm⟩, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨a, b, c, d, v, ⟨⟨⟨h1.trans ha.1, ha.2.trans h2⟩, ⟨h3.trans hb.1, hb.2.trans h4⟩,
    ⟨h5.trans hc.1, hc.2.trans h6⟩, ⟨h7.trans hd.1, hd.2.trans h8⟩⟩, hadm⟩, rfl⟩

theorem nonempty_mono {w w' : Witness} (h : Within w w') (hne : ¬ w.FreeEmpty) :
    ¬ w'.FreeEmpty := by
  rw [← exists_consistent_iff, ← range_nonempty_iff] at hne ⊢
  exact hne.mono (range_mono h)

/-- D9: the hull widens with the witness. -/
theorem hull_mono {w w' : Witness} (h : Within w w') (hne : ¬ w.FreeEmpty) :
    w'.hullLower ≤ w.hullLower ∧ w.hullUpper ≤ w'.hullUpper := by
  obtain ⟨hL, hU⟩ := hull_bounds hne
  obtain ⟨hL', hU'⟩ := hull_bounds (nonempty_mono h hne)
  exact ⟨hL.mono hL' (range_mono h), hU.mono hU' (range_mono h)⟩

theorem accept_mono {w w' : Witness} {eps : ℝ} (h : Within w w') (hne : ¬ w.FreeEmpty)
    (ha : w'.freeHullDecision eps = .accept) : w.freeHullDecision eps = .accept := by
  have he : 0 ≤ eps := by
    rw [freeHullDecision_of_nonempty (nonempty_mono h hne)] at ha
    exact (verdict_accept_iff.mp ha).1.2
  rw [freeHullDecision_accept_iff he] at ha ⊢
  rw [sourceChanges_eq_range] at ha ⊢
  exact ⟨(range_nonempty_iff w).mpr ((exists_consistent_iff w).mpr hne),
    fun x hx => ha.2 x (range_mono h hx)⟩

theorem violation_mono {w w' : Witness} {eps : ℝ} (h : Within w w') (hne : ¬ w.FreeEmpty)
    (hv : w'.freeHullDecision eps = .violation) : w.freeHullDecision eps = .violation := by
  have hne' := nonempty_mono h hne
  rw [freeHullDecision_of_nonempty hne'] at hv
  rw [freeHullDecision_of_nonempty hne]
  obtain ⟨⟨-, he⟩, hc⟩ := verdict_violation_iff.mp hv
  obtain ⟨h1, h2⟩ := hull_mono h hne
  refine verdict_violation_iff.mpr ⟨⟨hullLower_le_hullUpper hne, he⟩, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl (lt_of_le_of_lt h2 hc)
  · exact Or.inr (lt_of_lt_of_le hc h1)

/-! ### D19: the existing joint tests are strictly weaker than the exact ones -/

theorem d19_lower_star : jointStar 1 (-2) 2 0 (1 / 100) = 1 / 100 := by
  norm_num [jointStar, jointFloor, jointTurn, max_def, min_def]

theorem d19_lower_value : jointLower 1 (-2) 2 0 (1 / 100) = -19 / 100 := by
  have : Real.sqrt (1 * (1 / 100)) = 1 / 10 := by
    rw [show (1 : ℝ) * (1 / 100) = (1 / 10) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [jointLower, d19_lower_star, jointG, this]
  norm_num [max_def]

/-- D19. Kills using `JointLowerAccept` as the exact lower acceptance test: at `eps = 1/4` the
exact test passes (`jointLower = -19/100`) and `JointLowerAccept` fails. -/
theorem jointLowerAccept_is_not_exact :
    ¬ ∀ V mlo mhi tlo thi eps : ℝ, 0 < V → mlo ≤ mhi → jointFloor V mlo mhi tlo ≤ thi →
      0 ≤ eps → -eps ≤ jointLower V mlo mhi tlo thi → JointLowerAccept V mlo tlo eps := by
  intro h
  have hF : jointFloor 1 (-2) 2 0 ≤ 1 / 100 := by
    norm_num [jointFloor, max_def, min_def]
  have := h 1 (-2) 2 0 (1 / 100) (1 / 4) one_pos (by norm_num) hF (by norm_num)
    (by rw [le_jointLower_iff, d19_lower_star]; right; norm_num)
  unfold JointLowerAccept at this
  norm_num at this

theorem d19_high_star (thi : ℝ) (h9 : 9 ≤ thi) : jointStar 1 (-10) 10 9 thi = 9 := by
  have hf : jointFloor 1 (-10) 10 9 = 9 := by norm_num [jointFloor, max_def, min_def]
  have ht : jointTurn 1 (-10) = 1 := by norm_num [jointTurn, min_def]
  rw [jointStar, hf, ht, min_eq_left (by linarith), max_eq_left (by norm_num)]

theorem d19_high_value : jointLower 1 (-10) 10 9 9 = 3 := by
  have : Real.sqrt (1 * 9) = 3 := by
    rw [show (1 : ℝ) * 9 = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [jointLower, d19_high_star 9 le_rfl, jointG, this]
  norm_num [max_def]

/-- D19. Kills using `JointHighViolation` as the exact high violation test: at `eps = 2` the
exact test fires (`jointLower = 3`) and `JointHighViolation` fails. -/
theorem jointHighViolation_is_not_exact :
    ¬ ∀ V mlo mhi tlo thi eps : ℝ, 0 < V → mlo ≤ mhi → jointFloor V mlo mhi tlo ≤ thi →
      eps < jointLower V mlo mhi tlo thi → JointHighViolation V mlo tlo eps := by
  intro h
  have hF : jointFloor 1 (-10) 10 9 ≤ 9 := by
    norm_num [jointFloor, max_def, min_def]
  have := h 1 (-10) 10 9 9 2 one_pos (by norm_num) hF
    (by rw [lt_jointLower_iff, d19_high_star 9 le_rfl]; right; norm_num)
  unfold JointHighViolation at this
  norm_num at this

/-- D19, the second instance with `t ∈ [9, 16]`: the exact test fires at `t* = 9`,
`JointHighViolation` does not. -/
theorem d19_high_wide : 2 < jointLower 1 (-10) 10 9 16 ∧ ¬ JointHighViolation 1 (-10) 9 2 := by
  refine ⟨by rw [lt_jointLower_iff, d19_high_star 16 (by norm_num)]; right; norm_num, ?_⟩
  unfold JointHighViolation
  norm_num

end
end Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions

-- axiom guards (generated)

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.sq_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.sq_sqrt_two

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.sqrt_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.sqrt_two_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.sqrt_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.sqrt_four

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.freeLower_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.freeLower_eq_of

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.freeUpper_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.freeUpper_eq_of

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.mem_range_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.mem_range_of_pos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.zero_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.zero_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.zero_relaxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.zero_relaxed

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.closed_is_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.closed_is_relaxation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.threshold_predicates_need_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.threshold_predicates_need_nondegenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.stratum_branch_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.stratum_branch_needed

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.box_formula_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.box_formula_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d1_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d1_box

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d1_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d1_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.box_formula_is_not_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.box_formula_is_not_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_cut

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_endsLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_endsLower

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_nondegenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_lower_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_freeLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_freeLower

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_seven_quarters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_seven_quarters

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ends_only_is_not_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ends_only_is_not_lower_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_inf_not_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2Low_inf_not_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2High_boxUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2High_boxUpper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2High_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2High_nondegenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2High_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2High_upper_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2High_freeUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d2High_freeUpper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.uncut_upper_is_not_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.uncut_upper_is_not_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_nonempty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_every_source_violates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_every_source_violates

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_decision_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_decision_unresolved

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_open_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d3_open_end

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.free_violation_is_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.free_violation_is_not_complete

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_nondegenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_subset

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_free

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_lower_irrational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d5_lower_irrational

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.two_stage_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.two_stage_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.s6_two_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.s6_two_stage

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.s6_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.s6_nondegenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.s6_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.s6_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.s6_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.s6_free

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.two_stage_is_not_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.two_stage_is_not_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ratio_two_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ratio_two_stage

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ratio_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ratio_nondegenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ratio_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ratio_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ratio_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.ratio_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.two_stage_ratio_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.two_stage_ratio_unbounded

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.substitution_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.substitution_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d7_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d7_substitution

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d7_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d7_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.substitution_is_not_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.substitution_is_not_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d10_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d10_vertices

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d10_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d10_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.vertex_sufficiency_is_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.vertex_sufficiency_is_false

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.range_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.range_mono

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.nonempty_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.nonempty_mono

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.hull_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.hull_mono

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.accept_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.accept_mono

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.violation_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.violation_mono

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_lower_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_lower_star

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_lower_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_lower_value

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.jointLowerAccept_is_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.jointLowerAccept_is_not_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_high_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_high_star

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_high_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_high_value

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.jointHighViolation_is_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.jointHighViolation_is_not_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_high_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHullRegressions.d19_high_wide
