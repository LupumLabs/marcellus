import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A bound-only affine dual certificate over the normalized shared-prior fibres.
The input rows describe an admitted homogeneous law and its two paid readouts.
Relating the supplied rows and share limits to the original law is an application
premise. The certificate only needs dual prices, interval coverage and an upper
bound on their values. -/

namespace Navier.SharedPriorContrast

open scoped BigOperators

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure AffineScalar (R : Type*) where
  intercept : R
  slope : R

def AffineScalar.eval (f : AffineScalar R) (u : R) : R :=
  f.intercept + f.slope * u

/-- An affine scalar inequality on a closed interval follows from its endpoints,
including when both endpoints coincide. -/
theorem AffineScalar.nonneg_on_interval (f : AffineScalar R) {lo hi u : R}
    (hu : u ∈ Set.Icc lo hi) (hl : 0 ≤ f.eval lo) (hh : 0 ≤ f.eval hi) : 0 ≤ f.eval u := by
  by_cases hs : 0 ≤ f.slope
  · unfold eval at *
    exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.1 hs))
  · unfold eval at *
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left hu.2 (le_of_not_ge hs)))

structure ScalarQuadratic (R : Type*) where
  constant : R
  linear : R
  quadratic : R

namespace ScalarQuadratic

def eval (q : ScalarQuadratic R) (u : R) : R :=
  q.constant + q.linear * u + q.quadratic * u ^ 2

def stationary (q : ScalarQuadratic R) : R :=
  -q.linear / (2 * q.quadratic)

/-- Exact nonnegativity test for a nonempty closed interval. The stationary
value is needed when the quadratic opens upward and the point is interior. -/
def check (q : ScalarQuadratic R) (lo hi : R) : Bool :=
  decide (lo ≤ hi ∧ 0 ≤ q.eval lo ∧ 0 ≤ q.eval hi ∧
    (0 < q.quadratic → lo < q.stationary → q.stationary < hi → 0 ≤ q.eval q.stationary))

private theorem eval_sub_eval (q : ScalarQuadratic R) (hq : 0 < q.quadratic) (u t : R) :
    q.eval u - q.eval t =
      q.quadratic * ((u - q.stationary)^2 - (t - q.stationary)^2) := by
  have hv : 2 * q.quadratic * q.stationary = -q.linear := by
    unfold stationary
    field_simp [ne_of_gt hq]
  unfold eval
  linear_combination (u - t) * hv

theorem check_eq_true_iff (q : ScalarQuadratic R) (lo hi : R) :
    q.check lo hi = true ↔ lo ≤ hi ∧ ∀ u ∈ Set.Icc lo hi, 0 ≤ q.eval u := by
  simp only [check, decide_eq_true_eq]
  constructor
  · rintro ⟨hinterval, hl, hh, hv⟩
    refine ⟨hinterval, ?_⟩
    intro u hu
    by_cases hq : 0 < q.quadratic
    · have hcompare (t : R) (ht : 0 ≤ q.eval t)
          (hsq : (t - q.stationary)^2 ≤ (u - q.stationary)^2) : 0 ≤ q.eval u := by
        have hd := mul_nonneg hq.le (sub_nonneg.mpr hsq)
        rw [← q.eval_sub_eval hq u t] at hd
        exact ht.trans (sub_nonneg.mp hd)
      by_cases hleft : q.stationary ≤ lo
      · apply hcompare lo hl
        exact sq_le_sq' (by linarith [hu.1]) (by linarith [hu.1])
      by_cases hright : hi ≤ q.stationary
      · apply hcompare hi hh
        calc
          (hi - q.stationary)^2 ≤ (q.stationary - u)^2 :=
            sq_le_sq' (by linarith [hu.2]) (by linarith [hu.2])
          _ = (u - q.stationary)^2 := by ring
      · exact hcompare q.stationary (hv hq (lt_of_not_ge hleft) (lt_of_not_ge hright))
          (by simpa using sq_nonneg (u - q.stationary))
    · rcases hinterval.eq_or_lt with heq | hwidth
      · have hpoint : u = lo := le_antisymm (heq.symm ▸ hu.2) hu.1
        simpa [hpoint] using hl
      · have hsecant :
            (hi - lo) * q.eval u =
              ((hi - u) * q.eval lo + (u - lo) * q.eval hi) +
                (-q.quadratic) * (hi - lo) * (u - lo) * (hi - u) := by
          unfold eval
          ring
        have hl' : 0 ≤ (hi - u) * q.eval lo := mul_nonneg (sub_nonneg.mpr hu.2) hl
        have hh' : 0 ≤ (u - lo) * q.eval hi := mul_nonneg (sub_nonneg.mpr hu.1) hh
        have hgap : 0 ≤ (-q.quadratic) * (hi - lo) * (u - lo) * (hi - u) :=
          mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr (le_of_not_gt hq))
            (sub_nonneg.mpr hinterval)) (sub_nonneg.mpr hu.1)) (sub_nonneg.mpr hu.2)
        have hprod : 0 ≤ (hi - lo) * q.eval u := by
          rw [hsecant]
          exact add_nonneg (add_nonneg hl' hh') hgap
        exact nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hwidth)
  · rintro ⟨hinterval, h⟩
    exact ⟨hinterval, h lo ⟨le_rfl, hinterval⟩, h hi ⟨hinterval, le_rfl⟩,
      fun _ hl hh => h _ ⟨hl.le, hh.le⟩⟩

end ScalarQuadratic

structure ShareInterval (R : Type*) where
  lo : R
  hi : R

namespace ShareInterval

def contains (i : ShareInterval R) (u : R) : Prop := u ∈ Set.Icc i.lo i.hi

private def reach (start : R) : List (ShareInterval R) → R
  | [] => start
  | i :: rest => reach (if i.lo ≤ start ∧ start ≤ i.hi then i.hi else start) rest

/-- The supplied order must start with a chart containing `lo` and extend
its covered range to `hi`. Charts that do not extend the range can be skipped. -/
def checkCover (intervals : List (ShareInterval R)) (lo hi : R) : Bool :=
  match intervals with
  | [] => false
  | i :: rest => decide (lo ≤ hi ∧ i.lo ≤ lo ∧ lo ≤ i.hi ∧ hi ≤ reach i.hi rest)

omit [Field R] [IsStrictOrderedRing R] in
private theorem covered_of_le_reach (intervals : List (ShareInterval R)) {start u : R}
    (hstart : start < u) (hend : u ≤ reach start intervals) :
    ∃ i ∈ intervals, i.contains u := by
  induction intervals generalizing start with
  | nil => exact False.elim ((not_le_of_gt hstart) hend)
  | cons i rest ih =>
    by_cases ht : i.lo ≤ start ∧ start ≤ i.hi
    · simp only [reach, if_pos ht] at hend
      by_cases hu : u ≤ i.hi
      · exact ⟨i, List.mem_cons_self, ht.1.trans hstart.le, hu⟩
      · obtain ⟨j, hj, hju⟩ := ih (lt_of_not_ge hu) hend
        exact ⟨j, List.mem_cons_of_mem _ hj, hju⟩
    · simp only [reach, if_neg ht] at hend
      obtain ⟨j, hj, hju⟩ := ih hstart hend
      exact ⟨j, List.mem_cons_of_mem _ hj, hju⟩

omit [Field R] [IsStrictOrderedRing R] in
theorem exists_mem_of_checkCover {intervals : List (ShareInterval R)} {lo hi u : R}
    (h : checkCover intervals lo hi = true) (hu : u ∈ Set.Icc lo hi) :
    ∃ i ∈ intervals, i.contains u := by
  cases intervals with
  | nil => simp [checkCover] at h
  | cons i rest =>
    simp only [checkCover, decide_eq_true_eq] at h
    by_cases hit : u ≤ i.hi
    · exact ⟨i, List.mem_cons_self, h.2.1.trans hu.1, hit⟩
    · obtain ⟨j, hj, hju⟩ := covered_of_le_reach rest (lt_of_not_ge hit) (hu.2.trans h.2.2.2)
      exact ⟨j, List.mem_cons_of_mem _ hj, hju⟩

end ShareInterval

structure FixedShareRows (R : Type*) (ι I J : Type*) where
  inequality : I → ι → R
  equality : J → ι → R
  reportSum : ι → R
  report : ι → R
  hit : ι → R
  otherHit : ι → R

structure AffineDualChart (R : Type*) (I J : Type*) where
  interval : ShareInterval R
  inequalityPrice : I → AffineScalar R
  equalityPrice : J → AffineScalar R
  sumPrice : AffineScalar R
  sharePrice : AffineScalar R

variable {ι I J : Type*} [Fintype ι] [Fintype I] [Fintype J]

def rowValue (r x : ι → R) : R := ∑ j, r j * x j

/-- One nonnegative lift supplies all four readouts and both normalized
equations. Shared-null directions can remain unbounded. -/
def FixedShareRows.feasible (rows : FixedShareRows R ι I J) (u : R) (x : ι → R) : Prop :=
  (∀ j, 0 ≤ x j) ∧ (∀ i, rowValue (rows.inequality i) x ≤ 0) ∧
    (∀ i, rowValue (rows.equality i) x = 0) ∧
    rowValue rows.reportSum x = 1 ∧ rowValue rows.report x = u

def FixedShareRows.objectiveRow (rows : FixedShareRows R ι I J) (u : R) (j : ι) : R :=
  (1 - u) * rows.hit j - u * rows.otherHit j

namespace AffineDualChart

def dualRow (chart : AffineDualChart R I J) (rows : FixedShareRows R ι I J)
    (u : R) (j : ι) : R :=
  (∑ i, (chart.inequalityPrice i).eval u * rows.inequality i j) +
    (∑ i, (chart.equalityPrice i).eval u * rows.equality i j) +
    chart.sumPrice.eval u * rows.reportSum j + chart.sharePrice.eval u * rows.report j

private def slack (chart : AffineDualChart R I J) (rows : FixedShareRows R ι I J) (j : ι) :
    AffineScalar R :=
  let coefficient (take : AffineScalar R → R) :=
    (∑ i, take (chart.inequalityPrice i) * rows.inequality i j) +
      (∑ i, take (chart.equalityPrice i) * rows.equality i j) +
      take chart.sumPrice * rows.reportSum j + take chart.sharePrice * rows.report j
  ⟨coefficient AffineScalar.intercept - rows.hit j,
    coefficient AffineScalar.slope + rows.hit j + rows.otherHit j⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_eval_mul {κ : Type*} [Fintype κ] (f : κ → AffineScalar R)
    (r : κ → R) (u : R) :
    (∑ i, (f i).eval u * r i) =
      (∑ i, (f i).intercept * r i) + (∑ i, (f i).slope * r i) * u := by
  simp only [AffineScalar.eval, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι] in
private theorem eval_slack (chart : AffineDualChart R I J) (rows : FixedShareRows R ι I J)
    (u : R) (j : ι) :
    (chart.slack rows j).eval u = chart.dualRow rows u j - rows.objectiveRow u j := by
  rw [dualRow, sum_eval_mul, sum_eval_mul]
  simp only [slack, AffineScalar.eval, FixedShareRows.objectiveRow]
  ring

def validAt (chart : AffineDualChart R I J) (rows : FixedShareRows R ι I J) (u : R) : Prop :=
  (∀ i, 0 ≤ (chart.inequalityPrice i).eval u) ∧
    (∀ j, rows.objectiveRow u j ≤ chart.dualRow rows u j)

def checkAt (chart : AffineDualChart R I J) (rows : FixedShareRows R ι I J) (u : R) : Bool := by
  letI : Decidable (chart.validAt rows u) := by unfold validAt; infer_instance
  exact decide (chart.validAt rows u)

omit [IsStrictOrderedRing R] in
theorem checkAt_eq_true (chart : AffineDualChart R I J) (rows : FixedShareRows R ι I J) (u : R) :
    chart.checkAt rows u = true ↔ chart.validAt rows u := by
  simp only [checkAt, decide_eq_true_eq]

omit [Fintype ι] in
theorem validAt_of_endpoints {chart : AffineDualChart R I J} {rows : FixedShareRows R ι I J}
    {u : R} (hu : chart.interval.contains u)
    (hl : chart.validAt rows chart.interval.lo) (hh : chart.validAt rows chart.interval.hi) :
    chart.validAt rows u := by
  refine ⟨fun i => (chart.inequalityPrice i).nonneg_on_interval hu (hl.1 i) (hh.1 i), ?_⟩
  intro j
  have h := (chart.slack rows j).nonneg_on_interval hu
  simp only [eval_slack, sub_nonneg] at h
  exact h (hl.2 j) (hh.2 j)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_mul_rowValue {κ : Type*} [Fintype κ] (price : κ → R)
    (rows : κ → ι → R) (x : ι → R) :
    rowValue (fun j => ∑ i, price i * rows i j) x =
      ∑ i, price i * rowValue (rows i) x := by
  simp only [rowValue, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem numerator_le_of_validAt {chart : AffineDualChart R I J}
    {rows : FixedShareRows R ι I J} {u : R} {x : ι → R}
    (h : chart.validAt rows u) (hx : rows.feasible u x) :
    (1 - u) * rowValue rows.hit x - u * rowValue rows.otherHit x ≤
      chart.sumPrice.eval u + u * chart.sharePrice.eval u := by
  obtain ⟨hnonneg, hineq, heq, hsum, hshare⟩ := hx
  have combineI := sum_mul_rowValue (fun i => (chart.inequalityPrice i).eval u) rows.inequality x
  have combineE := sum_mul_rowValue (fun i => (chart.equalityPrice i).eval u) rows.equality x
  have dropI : (∑ i, (chart.inequalityPrice i).eval u * rowValue (rows.inequality i) x) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.1 i) (hineq i))
  calc
    (1 - u) * rowValue rows.hit x - u * rowValue rows.otherHit x =
        rowValue (rows.objectiveRow u) x := by
      simp only [rowValue, FixedShareRows.objectiveRow, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]
    _ ≤ rowValue (chart.dualRow rows u) x :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (h.2 j) (hnonneg j))
    _ = (∑ i, (chart.inequalityPrice i).eval u * rowValue (rows.inequality i) x) +
          chart.sumPrice.eval u + u * chart.sharePrice.eval u := by
      have hcombine :
          rowValue (chart.dualRow rows u) x =
            rowValue (fun j => ∑ i, (chart.inequalityPrice i).eval u * rows.inequality i j) x +
            rowValue (fun j => ∑ i, (chart.equalityPrice i).eval u * rows.equality i j) x +
            chart.sumPrice.eval u * rowValue rows.reportSum x +
            chart.sharePrice.eval u * rowValue rows.report x := by
        simp only [rowValue, dualRow, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hcombine, combineI, combineE, hsum, hshare]
      simp [heq, mul_comm (chart.sharePrice.eval u) u]
    _ ≤ _ := by linarith

def margin (chart : AffineDualChart R I J) (e : R) : ScalarQuadratic R :=
  ⟨-chart.sumPrice.intercept, e - chart.sumPrice.slope - chart.sharePrice.intercept,
    -e - chart.sharePrice.slope⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [Fintype I] [Fintype J] in
theorem eval_margin (chart : AffineDualChart R I J) (e u : R) :
    (chart.margin e).eval u =
      e * (u * (1 - u)) - (chart.sumPrice.eval u + u * chart.sharePrice.eval u) := by
  simp only [margin, ScalarQuadratic.eval, AffineScalar.eval]
  ring

end AffineDualChart

/-- Check the admitted interval order, both endpoint dual inequalities, and
each chart's quadratic sign reserve. -/
def checkChartCover (rows : FixedShareRows R ι I J) (charts : List (AffineDualChart R I J))
    (lo hi e : R) : Bool :=
  ShareInterval.checkCover (charts.map AffineDualChart.interval) lo hi &&
    charts.all (fun chart =>
      chart.checkAt rows chart.interval.lo && chart.checkAt rows chart.interval.hi &&
      (chart.margin e).check chart.interval.lo chart.interval.hi)

/-- A checked finite cover and local upper bounds apply to every feasible
lift of a common prior on positive support. The global share interval must
enclose the shares supplied by that prior. -/
theorem contrast_le_of_chart_cover {rows : FixedShareRows R ι I J}
    {charts : List (AffineDualChart R I J)} {lo hi e u : R} {x : ι → R}
    (accepted : checkChartCover rows charts lo hi e = true)
    (hu : u ∈ Set.Icc lo hi) (hpos : 0 < u) (hbelow : u < 1) (hx : rows.feasible u x) :
    rowValue rows.hit x / u - rowValue rows.otherHit x / (1 - u) ≤ e := by
  simp only [checkChartCover, Bool.and_eq_true, List.all_eq_true, AffineDualChart.checkAt_eq_true]
    at accepted
  obtain ⟨hcover, hcharts⟩ := accepted
  obtain ⟨interval, hmem, hinterval⟩ := ShareInterval.exists_mem_of_checkCover hcover hu
  obtain ⟨chart, hc, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨⟨hlo, hhi⟩, hcheck⟩ := hcharts chart hc
  have hvalid := AffineDualChart.validAt_of_endpoints hinterval hlo hhi
  have hnum := AffineDualChart.numerator_le_of_validAt hvalid hx
  have hmargin := ((chart.margin e).check_eq_true_iff _ _).mp hcheck |>.2 u hinterval
  rw [AffineDualChart.eval_margin, sub_nonneg] at hmargin
  have hden : 0 < u * (1 - u) := mul_pos hpos (sub_pos.mpr hbelow)
  have hquot :
      rowValue rows.hit x / u - rowValue rows.otherHit x / (1 - u) =
        ((1 - u) * rowValue rows.hit x - u * rowValue rows.otherHit x) / (u * (1 - u)) := by
    field_simp [ne_of_gt hpos, ne_of_gt (sub_pos.mpr hbelow)]
  rw [hquot]
  exact (div_le_iff₀ hden).mpr (hnum.trans hmargin)

namespace AffineChartControls

/-- Both endpoint checks pass, but the stationary value is negative. -/
theorem endpoints_alone_are_insufficient :
    let q : ScalarQuadratic ℚ := ⟨3/16, -1, 1⟩
    0 ≤ q.eval 0 ∧ 0 ≤ q.eval 1 ∧ q.eval (1/2) < 0 ∧ q.check 0 1 = false := by
  norm_num [ScalarQuadratic.eval, ScalarQuadratic.check, ScalarQuadratic.stationary]

/-- The two outer limits are present and the interior share one half is missing. -/
theorem gapped_cover_is_rejected :
    let left : ShareInterval ℚ := ⟨0, 1/4⟩
    let right : ShareInterval ℚ := ⟨3/4, 1⟩
    left.contains 0 ∧ right.contains 1 ∧ ¬left.contains (1/2) ∧ ¬right.contains (1/2) ∧
      ShareInterval.checkCover [left, right] 0 1 = false := by
  norm_num [ShareInterval.contains, ShareInterval.checkCover, ShareInterval.reach, Set.Icc]

/-- The shared endpoint of two closed charts leaves no gap. -/
theorem touching_cover_is_accepted :
    ShareInterval.checkCover [⟨0, 1/2⟩, ⟨1/2, 1⟩] (0 : ℚ) 1 = true := by
  norm_num [ShareInterval.checkCover, ShareInterval.reach]

end AffineChartControls

/-- info: 'Navier.SharedPriorContrast.ScalarQuadratic.check_eq_true_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ScalarQuadratic.check_eq_true_iff

/-- info: 'Navier.SharedPriorContrast.contrast_le_of_chart_cover' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contrast_le_of_chart_cover

/-- info: 'Navier.SharedPriorContrast.AffineChartControls.endpoints_alone_are_insufficient' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineChartControls.endpoints_alone_are_insufficient

/-- info: 'Navier.SharedPriorContrast.AffineChartControls.gapped_cover_is_rejected' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineChartControls.gapped_cover_is_rejected


end Navier.SharedPriorContrast
