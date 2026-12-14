import Navier.IntervalPriorContrast.PairwiseBounds

/-! The three-atom law has the singleton interval constraint `w₂ = 1/8` and one
exceptional row `4 w₀ + w₁ ≤ 2`. Authenticate its ordinary hull, clip it, and
push the resulting hull through the actual report rows before checking the bound. -/

namespace Navier.IntervalPriorContrast.CoupledLawControl

open Navier.SharedPriorContrast.ProjectivePrior (Law ReportRows evaluate total)
open PairwiseBounds (Readout lawReadout checkPairs generatedHull)
open scoped BigOperators
set_option autoImplicit false

variable {R : Type*} [Field R]

def ordinaryLaw (R : Type*) [Field R] : Law R (Fin 3) Empty Unit where
  upperRow := Empty.elim
  upperBound := Empty.elim
  equalityRow _ := ![0, 0, 1]
  equalityValue _ := 1 / 8

def coupledLaw (R : Type*) [Field R] : Law R (Fin 3) Unit Unit where
  upperRow _ := ![4, 1, 0]
  upperBound _ := 2
  equalityRow := (ordinaryLaw R).equalityRow
  equalityValue := (ordinaryLaw R).equalityValue

def prior (t : R) : Fin 3 → R := ![t, 7/8 - t, 1/8]

def endpoints (cap : R) (i : Bool) : Fin 3 → R := prior (if i then cap else 0)

def cut (R : Type*) [Field R] : (Fin 3 → R) →ᵃ[R] R :=
  AffineMap.const R (Fin 3 → R) (-2 : R) +ᵥ ((4 : R) • LinearMap.proj (0 : Fin 3) +
    (LinearMap.proj (1 : Fin 3) : (Fin 3 → R) →ₗ[R] R)).toAffineMap

private theorem cut_apply (w : Fin 3 → R) : cut R w = 4 * w 0 + w 1 - 2 := by
  simp [cut, vadd_eq_add]
  ring

private theorem endpoints_range (cap : R) : Set.range (endpoints cap) = {prior 0, prior cap} := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    cases i <;> simp [endpoints]
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

private theorem lineMap_prior (cap u : R) :
    AffineMap.lineMap (prior 0) (prior cap) u = prior (u * cap) := by
  funext i
  rw [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_ring]
  fin_cases i <;> simp [prior, Matrix.cons_val_two, Matrix.vecHead] <;> ring

variable [LinearOrder R] [IsStrictOrderedRing R]

private theorem hull_endpoints {cap : R} (positive : 0 < cap) :
    convexHull R (Set.range (endpoints cap)) = prior '' Set.Icc 0 cap := by
  rw [endpoints_range, convexHull_pair, segment_eq_image_lineMap]
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u * cap, ⟨mul_nonneg hu.1 positive.le, ?_⟩, (lineMap_prior cap u).symm⟩
    simpa using mul_le_mul_of_nonneg_right hu.2 positive.le
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / cap, ⟨div_nonneg ht.1 positive.le, (div_le_one positive).mpr ht.2⟩, ?_⟩
    rw [lineMap_prior, div_mul_cancel₀ _ positive.ne']

/-- Nonnegativity, normalization and the sole ordinary interval row give exactly
this segment of original laws, with both endpoints feasible. -/
theorem ordinary_source_hull :
    {w | (ordinaryLaw R).Feasible w} = convexHull R (Set.range (endpoints (7/8 : R))) := by
  rw [hull_endpoints (by norm_num)]
  ext w
  constructor
  · intro h
    have one := h.one
    have third := h.equality ()
    simp [total, Fin.sum_univ_succ] at one
    simp [ordinaryLaw, evaluate, Fin.sum_univ_succ] at third
    refine ⟨w 0, ⟨h.nonnegative 0, ?_⟩, ?_⟩
    · linarith only [one, third, h.nonnegative 1]
    · funext i
      fin_cases i
      · rfl
      · change 7/8 - w 0 = w 1
        linarith only [one, third]
      · change 1/8 = w 2
        simpa only [one_div] using third.symm
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_, fun i => i.elim, ?_⟩
    · intro i
      fin_cases i
      · exact ht.1
      · exact sub_nonneg.mpr ht.2
      · change (0 : R) ≤ 1/8
        norm_num
    · simp [total, prior, Fin.sum_univ_succ]
      ring
    · intro i
      simp [ordinaryLaw, evaluate, prior, Fin.sum_univ_succ]

private theorem source_intersection : {w | (coupledLaw R).Feasible w} =
    {w | (ordinaryLaw R).Feasible w} ∩ cut R ⁻¹' Set.Iic 0 := by
  ext w
  change (coupledLaw R).Feasible w ↔ (ordinaryLaw R).Feasible w ∧ cut R w ≤ 0
  have row : evaluate ((coupledLaw R).upperRow ()) w = 4 * w 0 + w 1 := by
    simp [coupledLaw, evaluate, Fin.sum_univ_succ]
  rw [cut_apply, sub_nonpos]
  constructor
  · intro h
    exact ⟨⟨h.nonnegative, h.one, fun i => i.elim, h.equality⟩, row ▸ h.upper ()⟩
  · rintro ⟨h, bound⟩
    exact ⟨h.nonnegative, h.one, fun _ => row.symm ▸ bound, h.equality⟩

/-- The signed coupling residuals at the ordinary endpoints have opposite signs. -/
theorem endpoint_tags : cut R (endpoints (7/8 : R) false) = -9/8 ∧
    cut R (endpoints (7/8 : R) true) = 3/2 := by
  norm_num [cut_apply, endpoints, prior]

/-- The affine intersection on the strict crossing chord has first mass `3/8`. -/
theorem crossing_is_cutoff :
    ChordCut.crossingLift (cut R ∘ endpoints (7/8 : R)) (endpoints (7/8 : R)) true false =
      prior (3/8 : R) := by
  funext i
  simp only [ChordCut.crossingLift, ChordCut.crossing, Function.comp_apply,
    (endpoint_tags (R := R)).1, (endpoint_tags (R := R)).2]
  fin_cases i <;> norm_num [endpoints, prior, Matrix.cons_val_two, Matrix.vecHead]

/-- Clipping the authenticated endpoints keeps `w(0)` and adds `w(3/8)` at equality. -/
theorem cut_generators : ChordCut.cutGenerators (Set.Iic 0) (cut R) (endpoints (7/8 : R)) =
    Set.range (endpoints (3/8 : R)) := by
  have neg : cut R (endpoints (7/8 : R) false) < 0 := by rw [endpoint_tags.1]; norm_num
  have pos : 0 < cut R (endpoints (7/8 : R) true) := by rw [endpoint_tags.2]; norm_num
  ext w
  constructor
  · rintro (⟨i, inside, rfl⟩ | ⟨i, j, above, below, rfl⟩)
    · cases i
      · exact ⟨false, rfl⟩
      · exact (pos.not_ge inside).elim
    · cases i
      · exact (neg.asymm above).elim
      · cases j
        · exact ⟨true, crossing_is_cutoff.symm⟩
        · exact (pos.asymm below).elim
  · rintro ⟨i, rfl⟩
    cases i
    · exact Or.inl ⟨false, neg.le, rfl⟩
    · exact Or.inr ⟨true, false, pos, neg, crossing_is_cutoff.symm⟩

/-- Apply the affine-cut coverage theorem to the original material laws. -/
theorem clipped_source_hull :
    {w | (coupledLaw R).Feasible w} = convexHull R (Set.range (endpoints (3/8 : R))) := by
  rw [source_intersection, ordinary_source_hull, ← ChordCut.convexHull_nonpositive_cut, cut_generators]

/-- The first report is certain and only atom zero is a hit. -/
def first (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : ReportRows R (Fin 3) where
  report := ![1, 1, 1]
  jointHit := ![1, 0, 0]
  contained i := by fin_cases i <;> norm_num

/-- Atoms one and two report in the second execution and only atom two is a hit. -/
def second (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] : ReportRows R (Fin 3) where
  report := ![0, 1, 1]
  jointHit := ![0, 0, 1]
  contained i := by fin_cases i <;> norm_num

theorem readout_prior (t : R) :
    lawReadout (first R) (second R) (prior t) = ⟨1, t, 1 - t, 1/8⟩ := by
  apply Readout.ext <;> simp [lawReadout, first, second, evaluate, prior, Fin.sum_univ_succ] <;> ring

/-- The certificate stores rational observations of the retained and new endpoints. -/
def vertices : Bool → Readout ℚ
  | false => ⟨1, 0, 1, 1/8⟩
  | true => ⟨1, 3/8, 5/8, 1/8⟩

private theorem observe_vertex (i : Bool) : lawReadout (first R) (second R) (endpoints (3/8 : R) i) =
    ((vertices i).castRat : Readout R) := by
  cases i <;> simp [endpoints, readout_prior, vertices, Readout.castRat]
  norm_num

omit [LinearOrder R] [IsStrictOrderedRing R] in
private def rowMap (row : Fin 3 → R) : (Fin 3 → R) →ₗ[R] R where
  toFun := evaluate row
  map_add' a b := by simp [evaluate, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [evaluate, Finset.mul_sum, mul_left_comm]

private def projection : (Fin 3 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.pi ![rowMap (first R).report, rowMap (first R).jointHit,
    rowMap (second R).report, rowMap (second R).jointHit]

private theorem project (w : Fin 3 → R) :
    projection w = (lawReadout (first R) (second R) w).coordinates := by
  funext i
  fin_cases i <;> rfl

/-- Map the clipped law hull through the four original mask rows. This supplies
`rational_check_iff_on_law` with its exact image premise, including over real priors. -/
theorem image_exact : lawReadout (first R) (second R) '' {w | (coupledLaw R).Feasible w} =
    generatedHull (fun i => ((vertices i).castRat : Readout R)) := by
  have coords : (projection (R := R)) '' {w | (coupledLaw R).Feasible w} =
      convexHull R (Set.range fun i => ((vertices i).castRat : Readout R).coordinates) := by
    rw [clipped_source_hull, LinearMap.image_convexHull, ← Set.range_comp]
    have maps : projection (R := R) ∘ endpoints (3/8 : R) =
        fun i => ((vertices i).castRat : Readout R).coordinates := by
      funext i
      rw [Function.comp_apply, project, observe_vertex]
    rw [maps]
  ext x
  rw [PairwiseBounds.mem_generatedHull_iff_coordinates, ← coords]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, project w⟩
  · rintro ⟨w, hw, eq⟩
    rw [project] at eq
    exact ⟨w, hw, Readout.ext (congrFun eq 0) (congrFun eq 1) (congrFun eq 2) (congrFun eq 3)⟩

/-- Exact rational pair checks certify `7/40` on the original one-coupling law.
The common-positive cutoff prior attains the bound. -/
theorem checked_upper_attained :
    (∀ w, (coupledLaw R).Feasible w → (first R).CommonPositive (second R) w →
      (first R).contrast (second R) w ≤ 7/40) ∧
    (coupledLaw R).Feasible (prior (3/8 : R)) ∧ (first R).CommonPositive (second R) (prior (3/8 : R)) ∧
      (first R).contrast (second R) (prior (3/8 : R)) = 7/40 := by
  have accepted : checkPairs vertices (7/40) = true := by decide +kernel
  have upper := (PairwiseBounds.rational_check_iff_on_law vertices (7/40) (coupledLaw R)
    (first R) (second R) image_exact).mp accepted
  refine ⟨by simpa using upper, ?_, ?_, ?_⟩
  · change prior (3/8 : R) ∈ {w | (coupledLaw R).Feasible w}
    rw [clipped_source_hull]
    exact subset_convexHull R _ ⟨true, rfl⟩
  · change (lawReadout (first R) (second R) (prior (3/8 : R))).CommonPositive
    rw [readout_prior]
    norm_num [Readout.CommonPositive]
  · change (lawReadout (first R) (second R) (prior (3/8 : R))).contrast = _
    rw [readout_prior]
    norm_num [Readout.contrast]

/-- Retaining only the feasible old vertex passes `−1/8` locally. The cutoff
prior violates it, so the shortened generator list cannot cover this same law. -/
theorem omitted_crossing_fails :
    checkPairs (fun _ : Unit => vertices false) (-1/8) = true ∧ checkPairs vertices (-1/8) = false ∧
    lawReadout (first R) (second R) '' {w | (coupledLaw R).Feasible w} ≠
      generatedHull (fun _ : Unit => ((vertices false).castRat : Readout R)) := by
  have passes : checkPairs (fun _ : Unit => vertices false) (-1/8) = true := by decide +kernel
  refine ⟨passes, by decide +kernel, ?_⟩
  intro missing
  have falseUpper := (PairwiseBounds.rational_check_iff_on_law (fun _ : Unit => vertices false)
    (-1/8) (coupledLaw R) (first R) (second R) missing).mp passes
  obtain ⟨_, feasible, common, attained⟩ := checked_upper_attained (R := R)
  have bound := falseUpper _ feasible common
  rw [attained] at bound
  norm_num at bound

end Navier.IntervalPriorContrast.CoupledLawControl

/-- info: 'Navier.IntervalPriorContrast.CoupledLawControl.ordinary_source_hull' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.CoupledLawControl.ordinary_source_hull

/-- info: 'Navier.IntervalPriorContrast.CoupledLawControl.cut_generators' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.CoupledLawControl.cut_generators

/-- info: 'Navier.IntervalPriorContrast.CoupledLawControl.clipped_source_hull' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.CoupledLawControl.clipped_source_hull

/-- info: 'Navier.IntervalPriorContrast.CoupledLawControl.image_exact' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.CoupledLawControl.image_exact

/-- info: 'Navier.IntervalPriorContrast.CoupledLawControl.checked_upper_attained' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.CoupledLawControl.checked_upper_attained

/-- info: 'Navier.IntervalPriorContrast.CoupledLawControl.omitted_crossing_fails' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.CoupledLawControl.omitted_crossing_fails
