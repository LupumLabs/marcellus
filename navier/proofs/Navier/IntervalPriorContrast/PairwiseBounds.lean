import Navier.IntervalPriorContrast.ChordCut
import Navier.IntervalPriorContrast.SegmentKernel
import Navier.SharedPriorContrast.ProjectivePrior

/-! An upper bound for one shared prior can be checked on every chord of a finite
four-coordinate image. The application to a source law requires exact image coverage.
An endpoint claim also needs a feasible common-positive witness. -/

namespace Navier.IntervalPriorContrast.PairwiseBounds

set_option autoImplicit false
open scoped BigOperators
open Navier.SharedPriorContrast (ScalarQuadratic)

@[ext] structure Readout (R : Type*) where
  report : R
  hit : R
  otherReport : R
  otherHit : R

variable {R ι : Type*} [Field R]

/-- The cleared upper-bound polynomial, including its value on null reports. -/
def Readout.slack (x : Readout R) (e : R) : R :=
  e * x.report * x.otherReport - x.hit * x.otherReport + x.otherHit * x.report

/-- Conditional contrast, compared only when both reports have positive mass. -/
def Readout.contrast (x : Readout R) : R := x.hit / x.report - x.otherHit / x.otherReport

/-- A single coefficient interpolates all four coordinates. -/
def segment (a b : Readout R) (t : R) : Readout R :=
  let mix (f : Readout R → R) := (1 - t) * f a + t * f b
  ⟨mix Readout.report, mix Readout.hit, mix Readout.otherReport, mix Readout.otherHit⟩

/-- A single weight vector generates both reports and their contained hit masses. -/
def combination [Fintype ι] (v : ι → Readout R) (w : ι → R) : Readout R :=
  let sum (f : Readout R → R) := ∑ i, w i * f (v i)
  ⟨sum Readout.report, sum Readout.hit, sum Readout.otherReport, sum Readout.otherHit⟩

/-- Power-basis coefficients of the segment restriction, from the two endpoint
values and the mixed term of the homogeneous quadratic. -/
def segmentQuadratic (a b : Readout R) (e : R) : ScalarQuadratic R :=
  let mixed := e * (a.report * b.otherReport + b.report * a.otherReport) -
    (a.hit * b.otherReport + b.hit * a.otherReport) + (a.otherHit * b.report + b.otherHit * a.report)
  ⟨a.slack e, mixed - 2 * a.slack e, a.slack e - mixed + b.slack e⟩

theorem eval_segmentQuadratic (a b : Readout R) (e t : R) :
    (segmentQuadratic a b e).eval t = (segment a b t).slack e := by
  unfold segmentQuadratic ScalarQuadratic.eval Readout.slack segment
  dsimp only
  ring

variable [LinearOrder R] [IsStrictOrderedRing R]

def Readout.Contained (x : Readout R) : Prop :=
  (0 ≤ x.hit ∧ x.hit ≤ x.report) ∧ (0 ≤ x.otherHit ∧ x.otherHit ≤ x.otherReport)

def Readout.CommonPositive (x : Readout R) : Prop := 0 < x.report ∧ 0 < x.otherReport

def generatedHull [Fintype ι] (v : ι → Readout R) : Set (Readout R) :=
  {x | ∃ w : ι → R, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ combination v w = x}

/-- Coordinates in the order used by the affine clipping and hull construction. -/
def Readout.coordinates (x : Readout R) : Fin 4 → R := ![x.report, x.hit, x.otherReport, x.otherHit]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem combination_coordinates [Fintype ι] (v : ι → Readout R) (w : ι → R) :
    (combination v w).coordinates = ∑ i, w i • (v i).coordinates := by
  funext k
  rw [Finset.sum_apply]
  fin_cases k <;> rfl

/-- Coordinatewise finite convex combinations give exactly the usual convex hull
in the four-dimensional space used by the clipping theorems. -/
theorem mem_generatedHull_iff_coordinates [Fintype ι] (v : ι → Readout R) (x : Readout R) :
    x ∈ generatedHull v ↔ x.coordinates ∈ convexHull R (Set.range fun i => (v i).coordinates) := by
  classical
  constructor
  · rintro ⟨w, nw, one, rfl⟩
    exact mem_convexHull_of_exists_fintype w (fun i => (v i).coordinates) nw one
      (fun i => ⟨i, rfl⟩) (combination_coordinates v w).symm
  · intro mem
    rw [convexHull_range_eq_exists_affineCombination] at mem
    obtain ⟨active, w, nw, one, equal⟩ := mem
    let weight (i : ι) := if i ∈ active then w i else 0
    refine ⟨weight, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ active <;> simp [weight, hi, nw]
    · simpa [weight, ← Finset.sum_filter] using one
    · have coords : (combination v weight).coordinates = x.coordinates := by
        rw [combination_coordinates, ← equal, active.affineCombination_eq_linear_combination _ w one]
        simp [weight, ite_smul]
      exact Readout.ext (congrFun coords 0) (congrFun coords 1) (congrFun coords 2) (congrFun coords 3)

/-- The quantifiers include the diagonal. They also apply to singleton images. -/
def Pairwise (v : ι → Readout R) (e : R) : Prop :=
  ∀ i j t, t ∈ Set.Icc 0 1 → 0 ≤ (segment (v i) (v j) t).slack e

/-- The division-free unit-segment test is equivalent to the endpoint and stationary
checks. All ordered pairs, including singleton diagonals, are decidable over the rationals. -/
def checkPairs [Fintype ι] (v : ι → Readout R) (e : R) : Bool :=
  decide (∀ i j, SegmentKernel.check (segmentQuadratic (v i) (v j) e) = true)

theorem checkPairs_iff_pairwise [Fintype ι] (v : ι → Readout R) (e : R) :
    checkPairs v e = true ↔ Pairwise v e := by
  simp only [checkPairs, decide_eq_true_eq, SegmentKernel.check_iff, eval_segmentQuadratic, Pairwise]

private theorem segment_contained {a b : Readout R} {t : R} (ha : a.Contained)
    (hb : b.Contained) (ht : t ∈ Set.Icc 0 1) : (segment a b t).Contained := by
  have mix {h r k s : R} (hh : 0 ≤ h ∧ h ≤ r) (hk : 0 ≤ k ∧ k ≤ s) :
      0 ≤ (1 - t) * h + t * k ∧ (1 - t) * h + t * k ≤ (1 - t) * r + t * s :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hh.1) (mul_nonneg ht.1 hk.1),
      add_le_add (mul_le_mul_of_nonneg_left hh.2 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hk.2 ht.1)⟩
  exact ⟨mix ha.1 hb.1, mix ha.2 hb.2⟩

private theorem combination_contained [Fintype ι] {v : ι → Readout R} {w : ι → R}
    (hv : ∀ i, (v i).Contained) (hw : ∀ i, 0 ≤ w i) : (combination v w).Contained := by
  have bounds (hit report : Readout R → R) (h : ∀ i, 0 ≤ hit (v i) ∧ hit (v i) ≤ report (v i)) :
      0 ≤ ∑ i, w i * hit (v i) ∧ (∑ i, w i * hit (v i)) ≤ ∑ i, w i * report (v i) :=
    ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (h i).1,
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hw i)⟩
  exact ⟨bounds _ _ fun i => (hv i).1, bounds _ _ fun i => (hv i).2⟩

private theorem segment_mem_generatedHull [Fintype ι] (v : ι → Readout R) (i j : ι) {t : R}
    (ht : t ∈ Set.Icc 0 1) : segment (v i) (v j) t ∈ generatedHull v := by
  classical
  let w (k : ι) := (if k = i then 1 - t else 0) + (if k = j then t else 0)
  have coord (f : Readout R → R) :
      (∑ k, w k * f (v k)) = (1 - t) * f (v i) + t * f (v j) := by
    simp [w, add_mul, ite_mul, Finset.sum_add_distrib]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro k
    dsimp only [w]
    apply add_nonneg <;> split <;> first | exact sub_nonneg.mpr ht.2 | exact ht.1 | exact le_rfl
  · simp [w, Finset.sum_add_distrib]
  · exact Readout.ext (coord _) (coord _) (coord _) (coord _)

omit [IsStrictOrderedRing R] in
/-- Containment forces the corresponding hit to vanish whenever a report vanishes. -/
theorem Readout.slack_eq_zero_of_not_commonPositive (x : Readout R) (e : R)
    (hx : x.Contained) (unavailable : ¬x.CommonPositive) : x.slack e = 0 := by
  by_cases first : 0 < x.report
  · have zero : x.otherReport = 0 := le_antisymm
      (le_of_not_gt fun second => unavailable ⟨first, second⟩) (hx.2.1.trans hx.2.2)
    have hitZero := le_antisymm (hx.2.2.trans_eq zero) hx.2.1
    simp [slack, zero, hitZero]
  · have zero := le_antisymm (le_of_not_gt first) (hx.1.1.trans hx.1.2)
    have hitZero := le_antisymm (hx.1.2.trans_eq zero) hx.1.1
    simp [slack, zero, hitZero]

/-- On common support the cleared sign and the conditional bound are equivalent. -/
theorem Readout.slack_nonnegative_iff (x : Readout R) (e : R) (pos : x.CommonPositive) :
    0 ≤ x.slack e ↔ x.contrast ≤ e := by
  have product : x.slack e = (e - x.contrast) * (x.report * x.otherReport) := by
    unfold slack contrast
    field_simp [pos.1.ne', pos.2.ne']
    ring
  rw [product, mul_nonneg_iff_of_pos_right (mul_pos pos.1 pos.2), sub_nonneg]

private def sectionTag (ρ : R) (x : Readout R) : R := x.otherReport - ρ * x.report

private def sectionValue (e ρ : R) (x : Readout R) : R :=
  e * ρ * x.report - ρ * x.hit + x.otherHit

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem factor_on_section {x : Readout R} {e ρ : R} (level : sectionTag ρ x = 0) :
    x.slack e = x.report * sectionValue e ρ x := by
  unfold Readout.slack sectionValue
  rw [show x.otherReport = ρ * x.report from sub_eq_zero.mp level]
  ring

private theorem sectionValue_nonnegative {x : Readout R} {e ρ : R} (valid : x.Contained)
    (level : sectionTag ρ x = 0) (slack : 0 ≤ x.slack e) : 0 ≤ sectionValue e ρ x := by
  rcases (valid.1.1.trans valid.1.2).eq_or_lt with zero | pos
  · have otherZero : x.otherReport = 0 := by
      rw [show x.otherReport = ρ * x.report from sub_eq_zero.mp level, ← zero, mul_zero]
    have hitZero := le_antisymm (valid.1.2.trans_eq zero.symm) valid.1.1
    have otherHitZero := le_antisymm (valid.2.2.trans_eq otherZero) valid.2.1
    simp [sectionValue, ← zero, hitZero, otherHitZero]
  · exact nonneg_of_mul_nonneg_right ((factor_on_section level) ▸ slack) pos

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem tag_combination [Fintype ι] (v : ι → Readout R) (w : ι → R) (ρ : R) :
    sectionTag ρ (combination v w) = ∑ i, w i * sectionTag ρ (v i) := by
  simp only [sectionTag, combination, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem value_combination [Fintype ι] (v : ι → Readout R) (w : ι → R) (e ρ : R) :
    sectionValue e ρ (combination v w) = ∑ i, w i * sectionValue e ρ (v i) := by
  simp only [sectionValue, combination, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]

/-- Intersect a positive/negative chord with the chosen report-ratio section. -/
private theorem crossing_nonnegative {v : ι → Readout R} {e ρ : R}
    (valid : ∀ i, (v i).Contained) (tested : Pairwise v e) (i j : ι)
    (pos : 0 < sectionTag ρ (v i)) (neg : sectionTag ρ (v j) < 0) :
    0 ≤ ChordCut.crossing (fun k => sectionTag ρ (v k)) (fun k => sectionValue e ρ (v k)) i j := by
  let a := sectionTag ρ (v i)
  let b := sectionTag ρ (v j)
  let t := a / (a - b)
  have width : 0 < a - b := sub_pos.mpr (neg.trans pos)
  have ht : t ∈ Set.Icc 0 1 := ⟨div_nonneg pos.le width.le,
    (div_le_one width).mpr (by linarith only [show b < 0 from neg])⟩
  have interp (u z : R) : (1 - t) * u + t * z = (-b * u + a * z) / (a - b) := by
    dsimp only [t]
    field_simp [width.ne']
    ring
  have level : sectionTag ρ (segment (v i) (v j) t) = 0 := by
    calc
      _ = (1 - t) * a + t * b := by dsimp only [a, b, sectionTag, segment]; ring
      _ = 0 := by rw [interp]; ring
  have value : sectionValue e ρ (segment (v i) (v j) t) =
      ChordCut.crossing (fun k => sectionTag ρ (v k)) (fun k => sectionValue e ρ (v k)) i j := by
    calc
      _ = (1 - t) * sectionValue e ρ (v i) + t * sectionValue e ρ (v j) := by
        unfold sectionValue segment; dsimp only; ring
      _ = _ := interp _ _
  rw [← value]
  exact sectionValue_nonnegative (segment_contained (valid i) (valid j) ht) level (tested i j t ht)

/-- On the section `otherReport = ρ * report` the cleared slack factors as `report`
times a linear functional. At a shared-null point the functional itself vanishes. -/
theorem combination_nonnegative_of_pairwise [Fintype ι] {v : ι → Readout R} {e : R}
    (valid : ∀ i, (v i).Contained) (tested : Pairwise v e) (w : ι → R) (nw : ∀ i, 0 ≤ w i) :
    0 ≤ (combination v w).slack e := by
  let y := combination v w
  have contained : y.Contained := combination_contained valid nw
  by_cases pos : y.CommonPositive
  · let ρ := y.otherReport / y.report
    have level : sectionTag ρ y = 0 := by
      dsimp only [sectionTag, ρ]
      rw [div_mul_cancel₀ _ pos.1.ne', sub_self]
    have boundary (i : ι) (hi : sectionTag ρ (v i) = 0) : 0 ≤ sectionValue e ρ (v i) := by
      apply sectionValue_nonnegative (valid i) hi
      simpa [segment] using tested i i 0 ⟨le_rfl, zero_le_one⟩
    have linear := ChordCut.nonnegative_of_section w (fun i => sectionTag ρ (v i))
      (fun i => sectionValue e ρ (v i)) nw ((tag_combination v w ρ).symm.trans level)
      boundary (crossing_nonnegative valid tested)
    rw [← value_combination] at linear
    exact (factor_on_section level).symm ▸ mul_nonneg pos.1.le linear
  · exact (y.slack_eq_zero_of_not_commonPositive e contained pos).ge

/-- All finite normalized convex combinations pass exactly when all chords pass. -/
theorem pairwise_iff_on_hull [Fintype ι] (v : ι → Readout R) (e : R)
    (valid : ∀ i, (v i).Contained) :
    Pairwise v e ↔ ∀ x ∈ generatedHull v, 0 ≤ x.slack e := by
  constructor
  · rintro tested _ ⟨w, nw, _, rfl⟩
    exact combination_nonnegative_of_pairwise valid tested w nw
  · intro allHull i j t ht
    exact allHull _ (segment_mem_generatedHull v i j ht)

/-- An exact original-law image equates the executable pair test with the universal
conditional bound. The same source point supplies both report/hit pairs. -/
theorem checkPairs_iff_on_image {Law : Type*} [Fintype ι] (v : ι → Readout R) (e : R)
    (valid : ∀ i, (v i).Contained) (source : Set Law) (readout : Law → Readout R)
    (image_exact : readout '' source = generatedHull v) :
    checkPairs v e = true ↔ ∀ w ∈ source, (readout w).CommonPositive → (readout w).contrast ≤ e := by
  rw [checkPairs_iff_pairwise, pairwise_iff_on_hull v e valid]
  constructor
  · intro universal w hw pos
    apply ((readout w).slack_nonnegative_iff e pos).mp
    exact universal _ (image_exact ▸ Set.mem_image_of_mem readout hw)
  · intro bound x mem
    by_cases pos : x.CommonPositive
    · obtain ⟨w, hw, rfl⟩ := image_exact.symm ▸ mem
      exact (Readout.slack_nonnegative_iff _ e pos).mpr (bound w hw pos)
    · obtain ⟨weight, nonnegative, _, rfl⟩ := mem
      exact (Readout.slack_eq_zero_of_not_commonPositive _ e
        (combination_contained valid nonnegative) pos).ge

/-- Rational generator coordinates can be interpreted in any ordered field. -/
def Readout.castRat (x : Readout ℚ) : Readout R :=
  ⟨(x.report : R), (x.hit : R), (x.otherReport : R), (x.otherHit : R)⟩

/-- The executable rational test has the same answer in an ordered extension field.
In particular an accepted rational certificate bounds every *real* convex combination. -/
theorem checkPairs_castRat [Fintype ι] (v : ι → Readout ℚ) (e : ℚ) :
    checkPairs v e = true ↔ checkPairs (fun i => ((v i).castRat : Readout R)) (e : R) = true := by
  simp only [checkPairs, decide_eq_true_eq, SegmentKernel.check, segmentQuadratic,
    Readout.slack, Readout.castRat]
  norm_cast

open Navier.SharedPriorContrast.ProjectivePrior (ReportRows Law evaluate total)

/-- Observe both report/hit pairs on the same original weight vector. -/
def lawReadout {Atom : Type*} [Fintype Atom] (first second : ReportRows R Atom) (w : Atom → R) :
    Readout R :=
  ⟨evaluate first.report w, evaluate first.jointHit w, evaluate second.report w,
    evaluate second.jointHit w⟩

/-- Rational pair checks bound all comparable feasible laws over the chosen ordered
field. Exact image coverage also entails that each generator obeys hit containment. -/
theorem rational_check_iff_on_law {Atom I J : Type*} [Fintype Atom] [Fintype ι]
    (v : ι → Readout ℚ) (e : ℚ) (law : Law R Atom I J) (first second : ReportRows R Atom)
    (image_exact : lawReadout first second '' {w | law.Feasible w} =
      generatedHull (fun i => ((v i).castRat : Readout R))) :
    checkPairs v e = true ↔
      ∀ w, law.Feasible w → first.CommonPositive second w → first.contrast second w ≤ (e : R) := by
  let vertices (i : ι) := ((v i).castRat : Readout R)
  have valid (i : ι) : (vertices i).Contained := by
    have mem : vertices i ∈ generatedHull vertices := by
      simpa [segment] using segment_mem_generatedHull vertices i i (t := 0) ⟨le_rfl, zero_le_one⟩
    obtain ⟨w, feasible, eq⟩ := image_exact.symm ▸ mem
    rw [← eq]
    exact ⟨first.hit_bounds w feasible.nonnegative, second.hit_bounds w feasible.nonnegative⟩
  exact (checkPairs_castRat (R := R) v e).trans
    (checkPairs_iff_on_image vertices (e : R) valid _ _ image_exact)

/-- Exchange the two executions while retaining the same source point. -/
def Readout.swap (x : Readout R) : Readout R := ⟨x.otherReport, x.otherHit, x.report, x.hit⟩

omit [IsStrictOrderedRing R] in
private theorem generatedHull_swap [Fintype ι] (v : ι → Readout R) :
    generatedHull (fun i => (v i).swap) = Readout.swap '' generatedHull v := by
  ext x
  constructor
  · rintro ⟨w, nw, one, rfl⟩
    exact ⟨combination v w, ⟨w, nw, one, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, nw, one, rfl⟩, rfl⟩
    exact ⟨w, nw, one, rfl⟩

/-- The same authenticated image yields the lower-bound checker after exchanging
the two readout pairs and negating the threshold. -/
theorem rational_lower_check_iff_on_law {Atom I J : Type*} [Fintype Atom] [Fintype ι]
    (v : ι → Readout ℚ) (l : ℚ) (law : Law R Atom I J) (first second : ReportRows R Atom)
    (image_exact : lawReadout first second '' {w | law.Feasible w} =
      generatedHull (fun i => ((v i).castRat : Readout R))) :
    checkPairs (fun i => (v i).swap) (-l) = true ↔
      ∀ w, law.Feasible w → first.CommonPositive second w → (l : R) ≤ first.contrast second w := by
  have exchanged : lawReadout second first '' {w | law.Feasible w} =
      generatedHull (fun i => ((v i).swap.castRat : Readout R)) := by
    change (Readout.swap ∘ lawReadout first second) '' _ =
      generatedHull (fun i => ((v i).castRat : Readout R).swap)
    rw [Set.image_comp, image_exact, generatedHull_swap]
  rw [rational_check_iff_on_law _ _ law second first exchanged]
  constructor <;> intro bound w feasible common
  · have h := bound w feasible ⟨common.2, common.1⟩
    simp only [ReportRows.contrast, Rat.cast_neg] at h ⊢
    linarith only [h]
  · have h := bound w feasible ⟨common.2, common.1⟩
    simp only [ReportRows.contrast, Rat.cast_neg] at h ⊢
    linarith only [h]

/-- A rejected segment supplies an explicit parameter. Each expression is rational
when its input coefficients are rational. -/
def violationParameter (q : ScalarQuadratic R) : R :=
  if q.eval 0 < 0 then 0 else if q.eval 1 < 0 then 1 else q.stationary

private theorem violationParameter_spec {q : ScalarQuadratic R} (rejects : SegmentKernel.check q = false) :
    violationParameter q ∈ Set.Icc 0 1 ∧ q.eval (violationParameter q) < 0 := by
  by_cases left : q.eval 0 < 0
  · simp only [violationParameter, if_pos left]
    exact ⟨⟨le_rfl, zero_le_one⟩, left⟩
  by_cases right : q.eval 1 < 0
  · simp only [violationParameter, if_neg left, if_pos right]
    exact ⟨⟨zero_le_one, le_rfl⟩, right⟩
  have interior : ¬ (0 < q.quadratic → 0 < q.stationary → q.stationary < 1 →
      0 ≤ q.eval q.stationary) := by
    intro positive
    apply Bool.eq_false_iff.mp rejects
    apply (SegmentKernel.agrees_with_quadratic_check q).mpr
    simp only [ScalarQuadratic.check, decide_eq_true_eq]
    exact ⟨zero_le_one, le_of_not_gt left, le_of_not_gt right, positive⟩
  push Not at interior
  obtain ⟨_, after, before, below⟩ := interior
  simp only [violationParameter, if_neg left, if_neg right]
  exact ⟨⟨after.le, before.le⟩, below⟩

/-- Enumerate failing ordered pairs. An entry locates a violating point using
`violationParameter` on its segment quadratic. -/
def rejectedPairs [Fintype ι] (v : ι → Readout R) (e : R) : Finset (ι × ι) :=
  Finset.univ.filter fun (i, j) => SegmentKernel.check (segmentQuadratic (v i) (v j) e) = false

omit [IsStrictOrderedRing R] in
theorem rejectedPairs_nonempty_iff [Fintype ι] (v : ι → Readout R) (e : R) :
    (rejectedPairs v e).Nonempty ↔ checkPairs v e = false := by
  constructor
  · rintro ⟨⟨i, j⟩, mem⟩
    have fails := (Finset.mem_filter.mp mem).2
    apply Bool.eq_false_iff.mpr
    intro accept
    exact Bool.eq_false_iff.mp fails (decide_eq_true_eq.mp accept i j)
  · intro rejects
    obtain ⟨i, hi⟩ := Classical.not_forall.mp (decide_eq_false_iff_not.mp rejects)
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hi
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hj⟩⟩

/-- Every enumerated pair yields a common-positive point with strictly excessive
contrast at the computed location. Over rational input this parameter is rational. -/
theorem rejected_pair_witness [Fintype ι] (v : ι → Readout R) (e : R)
    (valid : ∀ i, (v i).Contained) {i j : ι} (mem : (i, j) ∈ rejectedPairs v e) :
    let t := violationParameter (segmentQuadratic (v i) (v j) e)
    t ∈ Set.Icc 0 1 ∧ (segment (v i) (v j) t).CommonPositive ∧ e < (segment (v i) (v j) t).contrast := by
  obtain ⟨ht, negative⟩ := violationParameter_spec ((Finset.mem_filter.mp mem).2)
  rw [eval_segmentQuadratic] at negative
  let z := segment (v i) (v j) (violationParameter (segmentQuadratic (v i) (v j) e))
  have common : z.CommonPositive := by
    by_contra absent
    exact negative.ne (z.slack_eq_zero_of_not_commonPositive e (segment_contained (valid i) (valid j) ht) absent)
  exact ⟨ht, common, lt_of_not_ge fun bound =>
    negative.not_ge ((z.slack_nonnegative_iff e common).mpr bound)⟩

theorem exists_violating_pair_of_rejected [Fintype ι] (v : ι → Readout R) (e : R)
    (valid : ∀ i, (v i).Contained) (rejects : checkPairs v e = false) :
    ∃ i j, let t := violationParameter (segmentQuadratic (v i) (v j) e)
      t ∈ Set.Icc 0 1 ∧ (segment (v i) (v j) t).CommonPositive ∧ e < (segment (v i) (v j) t).contrast := by
  obtain ⟨⟨i, j⟩, mem⟩ := (rejectedPairs_nonempty_iff v e).mpr rejects
  exact ⟨i, j, rejected_pair_witness v e valid mem⟩

/-- Interpolate all atoms of two source laws with the same chord parameter. -/
def interpolateWeights {Atom : Type*} (a b : Atom → R) (t : R) (atom : Atom) : R :=
  (1 - t) * a atom + t * b atom

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem evaluate_interpolateWeights {Atom : Type*} [Fintype Atom] (row a b : Atom → R) (t : R) :
    evaluate row (interpolateWeights a b t) = (1-t) * evaluate row a + t * evaluate row b := by
  simp only [evaluate, interpolateWeights, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

private theorem feasible_interpolateWeights {Atom I J : Type*} [Fintype Atom]
    (law : Law R Atom I J) {a b : Atom → R} (ha : law.Feasible a) (hb : law.Feasible b)
    {t : R} (ht : t ∈ Set.Icc 0 1) : law.Feasible (interpolateWeights a b t) := by
  have left : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ⟨fun atom => add_nonneg (mul_nonneg left (ha.nonnegative atom))
    (mul_nonneg ht.1 (hb.nonnegative atom)), ?_, ?_, ?_⟩
  · simp only [total, interpolateWeights, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (1-t) * total a + t * total b = 1
    rw [ha.one, hb.one]
    ring
  · intro k
    rw [evaluate_interpolateWeights]
    calc
      _ ≤ (1-t) * law.upperBound k + t * law.upperBound k := add_le_add
        (mul_le_mul_of_nonneg_left (ha.upper k) left) (mul_le_mul_of_nonneg_left (hb.upper k) ht.1)
      _ = _ := by ring
  · intro k
    rw [evaluate_interpolateWeights, ha.equality, hb.equality]
    ring

/-- Feasible stored lifts are enough to turn a rejection into an original-law witness.
All source constraints and both fractions use the same interpolated weight vector. -/
theorem rejected_lifts_give_counterexample {Atom I J : Type*} [Fintype Atom] [Fintype ι]
    (v : ι → Readout R) (e : R) (law : Law R Atom I J) (first second : ReportRows R Atom)
    (lift : ι → Atom → R) (feasible : ∀ i, law.Feasible (lift i))
    (observes : ∀ i, lawReadout first second (lift i) = v i) (rejects : checkPairs v e = false) :
    ∃ i j, let t := violationParameter (segmentQuadratic (v i) (v j) e)
      let w := interpolateWeights (lift i) (lift j) t
      t ∈ Set.Icc 0 1 ∧ law.Feasible w ∧ first.CommonPositive second w ∧ e < first.contrast second w := by
  have valid (i : ι) : (v i).Contained := by
    rw [← observes i]
    exact ⟨first.hit_bounds _ (feasible i).nonnegative, second.hit_bounds _ (feasible i).nonnegative⟩
  obtain ⟨i, j, ht, common, exceeds⟩ := exists_violating_pair_of_rejected v e valid rejects
  let t := violationParameter (segmentQuadratic (v i) (v j) e)
  let w := interpolateWeights (lift i) (lift j) t
  have same : lawReadout first second w = segment (v i) (v j) t := by
    rw [← observes i, ← observes j]
    exact Readout.ext (evaluate_interpolateWeights _ _ _ _) (evaluate_interpolateWeights _ _ _ _)
      (evaluate_interpolateWeights _ _ _ _) (evaluate_interpolateWeights _ _ _ _)
  exact ⟨i, j, ht, feasible_interpolateWeights law (feasible i) (feasible j) ht,
    show (lawReadout first second w).CommonPositive by rwa [same],
    show e < (lawReadout first second w).contrast by rwa [same]⟩

namespace Controls

/-- With `w = (u, 7/8-u, 1/8)` the two vertices have contrast `-1/8`. Chord
parameters `3/7` and `4/7` correspond respectively to source masses `3/8` and `1/2`. -/
theorem vertices_only_fail :
    let a : Readout ℚ := ⟨1, 0, 1, 1/8⟩
    let b : Readout ℚ := ⟨1, 7/8, 1/8, 1/8⟩
    let v (i : Bool) := if i then b else a
    a.Contained ∧ b.Contained ∧ a.CommonPositive ∧ b.CommonPositive ∧
      a.contrast = -1/8 ∧ b.contrast = -1/8 ∧
      (segment a b (3/7)).CommonPositive ∧ (segment a b (3/7)).contrast = 7/40 ∧
      (segment a b (4/7)).CommonPositive ∧ (segment a b (4/7)).contrast = 1/4 ∧
      violationParameter (segmentQuadratic a b 0) = 4/7 ∧ checkPairs v 0 = false ∧
      rejectedPairs v 0 = {(false, true), (true, false)} := by
  simp only [Readout.Contained, Readout.CommonPositive]
  decide +kernel

/-- Skipping diagonal chords accepts the sole generator regardless of its score. -/
theorem singleton_needs_diagonal :
    let v : Unit → Readout ℚ := fun _ => ⟨1, 1, 1, 0⟩
    (∀ i j : Unit, i ≠ j → SegmentKernel.check (segmentQuadratic (v i) (v j) 0) = true) ∧
      checkPairs v 0 = false := by decide +kernel

private def ternaryQuadratic (a b c : ℚ) := a^2 + b^2 + c^2 - 2*(a*b + a*c + b*c)

/-- This homogeneous quadratic is nonnegative on every coordinate plane, hence on
all three simplex edges. It is `-1/3` at the equal-weight barycentre. -/
theorem arbitrary_quadratic_fails :
    (∀ a b c : ℚ, a = 0 ∨ b = 0 ∨ c = 0 → 0 ≤ ternaryQuadratic a b c) ∧
      0 < (1/3 : ℚ) ∧ (1/3 + 1/3 + 1/3 : ℚ) = 1 ∧ ternaryQuadratic (1/3) (1/3) (1/3) = -1/3 := by
  constructor
  · rintro a b c (rfl | rfl | rfl)
    · calc
        (0 : ℚ) ≤ (b-c)^2 := sq_nonneg _
        _ = _ := by unfold ternaryQuadratic; ring
    · calc
        (0 : ℚ) ≤ (a-c)^2 := sq_nonneg _
        _ = _ := by unfold ternaryQuadratic; ring
    · calc
        (0 : ℚ) ≤ (a-b)^2 := sq_nonneg _
        _ = _ := by unfold ternaryQuadratic; ring
  · norm_num [ternaryQuadratic]

private def nullVertices : Fin 4 → Readout ℚ :=
  ![⟨1, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩]

/-- The same shared-null vertex has rational approaches with every contrast in
`[0,1]`. Each displayed point has both report masses equal to the chosen `t`. -/
theorem shared_null_directions :
    (nullVertices 3).report = 0 ∧ (nullVertices 3).otherReport = 0 ∧
    ∀ d ∈ Set.Icc (0 : ℚ) 1, ∀ t ∈ Set.Ioc (0 : ℚ) (1/2),
      let y : Readout ℚ := ⟨t, d*t, t, 0⟩
      y ∈ generatedHull nullVertices ∧ y.CommonPositive ∧ y.contrast = d := by
  refine ⟨rfl, rfl, ?_⟩
  intro d hd t ht
  let w : Fin 4 → ℚ := ![d*t, (1-d)*t, t, 1-2*t]
  refine ⟨⟨w, ?_, ?_, ?_⟩, ⟨ht.1, ht.1⟩, ?_⟩
  · intro i
    fin_cases i
    · exact mul_nonneg hd.1 ht.1.le
    · exact mul_nonneg (sub_nonneg.mpr hd.2) ht.1.le
    · exact ht.1.le
    · change 0 ≤ 1-2*t
      linarith only [ht.2]
  · simp [w, Fin.sum_univ_succ]
    ring
  · apply Readout.ext <;> simp [combination, nullVertices, w, Fin.sum_univ_succ]
    ring
  · simp [Readout.contrast, ht.1.ne']

/-- A singleton list can have a genuine source lift and pass the check while an
omitted common-positive law violates its proposed bound of zero. -/
theorem unauthenticated_subset_fails :
    let listed : Unit → Readout ℚ := fun _ => nullVertices 3
    (∀ i, listed i ∈ generatedHull nullVertices) ∧ checkPairs listed 0 = true ∧
      ∃ y ∈ generatedHull nullVertices, y.CommonPositive ∧ y.contrast = 1 := by
  refine ⟨fun _ => ?_, by decide +kernel, ?_⟩
  · simpa [segment] using segment_mem_generatedHull nullVertices 3 3 (t := 0) ⟨le_rfl, zero_le_one⟩
  · obtain ⟨mem, common, eq⟩ := shared_null_directions.2.2 1 ⟨zero_le_one, le_rfl⟩ (1/4) (by norm_num)
    exact ⟨_, mem, common, eq⟩

end Controls

end Navier.IntervalPriorContrast.PairwiseBounds

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.pairwise_iff_on_hull' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.pairwise_iff_on_hull

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.mem_generatedHull_iff_coordinates' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.mem_generatedHull_iff_coordinates

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.rational_check_iff_on_law' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.rational_check_iff_on_law

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.rational_lower_check_iff_on_law' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.rational_lower_check_iff_on_law

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.rejectedPairs_nonempty_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.rejectedPairs_nonempty_iff

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.rejected_lifts_give_counterexample' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.rejected_lifts_give_counterexample

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.Controls.vertices_only_fail' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.Controls.vertices_only_fail

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.Controls.singleton_needs_diagonal' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.Controls.singleton_needs_diagonal

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.Controls.arbitrary_quadratic_fails' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.Controls.arbitrary_quadratic_fails

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.Controls.shared_null_directions' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.Controls.shared_null_directions

/-- info: 'Navier.IntervalPriorContrast.PairwiseBounds.Controls.unauthenticated_subset_fails' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PairwiseBounds.Controls.unauthenticated_subset_fails
