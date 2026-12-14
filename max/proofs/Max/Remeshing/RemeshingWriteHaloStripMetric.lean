import Max.BackwardEuler.PassiveFeedback
import Max.Remeshing.RemeshingWhitneyWriteHaloStripMass

/-! # Shape and native mass bounds for the capped Whitney strip -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open Matrix
open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)
open RemeshingWhitneyControls (realMat)
open RemeshingWhitneyNoDwellGeometry (dot)
open WhitneyWriteHaloControlsGeometry (det)

set_option autoImplicit false

/-- The cyclic determinant is positive and each vertex has absolute cotangent at most two. -/
def cornerShapeBound (v : Fin 3 → PointQ) (k : Fin 3) : Prop :=
  let u := v (next k) - v k
  let w := v (next (next k)) - v k
  0 < det u w ∧ |dot u w| ≤ 2 * det u w

private theorem template_shape_bound (s : Shape) (k : Fin 3) :
    cornerShapeBound (corners s) k := by
  unfold cornerShapeBound
  cases s <;> fin_cases k <;> decide +kernel

theorem coarse_shape_bound {n : ℕ} (c : Cell n) (k : Fin 3) :
    cornerShapeBound (fun i => point (coarseVertices c i)) k := by
  simpa only [cornerShapeBound, coarse_corners, add_sub_add_left_eq_sub] using
    template_shape_bound (coarseShape c) k

theorem fine_shape_bound {n : ℕ} (c : FineCell n) (k : Fin 3) :
    cornerShapeBound (fun i => point (fineVertices c i)) k := by
  simpa only [cornerShapeBound, fine_corners, add_sub_add_left_eq_sub] using
    template_shape_bound (fineShape c) k

private def secondPivot {K : Type*} [Field K] (H : Matrix (Fin 3) (Fin 3) K) : K :=
  H 1 1 - H 0 1 ^ 2 / H 0 0

private def thirdPivot {K : Type*} [Field K] (H : Matrix (Fin 3) (Fin 3) K) : K :=
  H 2 2 - H 0 2 ^ 2 / H 0 0 - (H 1 2 - H 0 1 * H 0 2 / H 0 0) ^ 2 / secondPivot H

private theorem gram_pivots (s : Shape) :
    0 < gram s 0 0 ∧ 0 < secondPivot (gram s) ∧ 0 < thirdPivot (gram s) := by
  cases s <;> decide +kernel

private theorem gram_symmetric (s : Shape) (i j : Fin 3) : gram s i j = gram s j i := by
  revert i j
  cases s <;> decide +kernel

private theorem local_metric (s : Shape) : IsMetric (localForm s) := by
  let H := realMat (gram s)
  have cast (i j : Fin 3) : H i j = ((gram s i j : ℚ) : ℝ) := rfl
  have symmetric (i j : Fin 3) : H i j = H j i := by
    simp only [cast, gram_symmetric s i j]
  have first : 0 < H 0 0 := by
    rw [cast]
    exact Rat.cast_pos.mpr (gram_pivots s).1
  have second : 0 < secondPivot H := by
    simpa only [secondPivot, cast, Rat.cast_sub, Rat.cast_div,
      Rat.cast_pow] using (Rat.cast_pos.mpr (gram_pivots s).2.1 :
        (0 : ℝ) < ((secondPivot (gram s) : ℚ) : ℝ))
  have third : 0 < thirdPivot H := by
    simpa only [thirdPivot, secondPivot, cast, Rat.cast_sub, Rat.cast_div,
      Rat.cast_pow, Rat.cast_mul] using (Rat.cast_pos.mpr (gram_pivots s).2.2 :
        (0 : ℝ) < ((thirdPivot (gram s) : ℚ) : ℝ))
  refine ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr ?_, ?_⟩
  · ext i j
    exact symmetric j i
  · intro x nonzero
    let a := H 0 0
    let b := secondPivot H
    let c := thirdPivot H
    let u := H 0 1 / a
    let v := H 0 2 / a
    let w := (H 1 2 - H 0 1 * H 0 2 / a) / b
    have squares : localForm s x x =
        a * (x 0 + u * x 1 + v * x 2) ^ 2 + b * (x 1 + w * x 2) ^ 2 + c * x 2 ^ 2 := by
      change H.toBilin' x x = _
      simp only [Matrix.toBilin'_apply, Fin.sum_univ_three, symmetric 1 0, symmetric 2 0, symmetric 2 1]
      dsimp only [a, b, c, u, v, w, thirdPivot]
      field_simp [first.ne', second.ne']
      unfold secondPivot
      field_simp [first.ne']
      ring
    rw [squares]
    by_cases last : x 2 = 0
    · rw [last]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      by_cases middle : x 1 = 0
      · have head : x 0 ≠ 0 := by
          intro h
          apply nonzero
          funext k
          fin_cases k <;> assumption
        rw [middle]
        simpa using mul_pos first (sq_pos_of_ne_zero head)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg first.le (sq_nonneg _))
          (mul_pos second (sq_pos_of_ne_zero middle))
    · exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg first.le (sq_nonneg _)) (mul_nonneg second.le (sq_nonneg _)))
        (mul_pos third (sq_pos_of_ne_zero last))

private theorem common_covered {n : ℕ} (e : Common n) :
    ∃ (c : Ordinary n) (k : Fin 3), (ordinaryIncidence c k).1 = e := by
  cases e with
  | vertical i top =>
      by_cases h : i.val < n
      · let j : Fin n := ⟨i.val, h⟩
        have eq : j.castSucc = i := Fin.ext rfl
        cases top
        · exact ⟨.column j false false, 2, congrArg (fun k => Common.vertical k false) eq⟩
        · exact ⟨.column j true false, 2, congrArg (fun k => Common.vertical k true) eq⟩
      · have eq : i = Fin.last n := Fin.ext (by
          change i.val = n
          have := i.isLt
          omega)
        subst i
        cases top
        · exact ⟨.right false, 0, rfl⟩
        · exact ⟨.right true, 2, rfl⟩
  | horizontal i height =>
      fin_cases height
      · exact ⟨.column i false true, 0, rfl⟩
      · exact ⟨.column i false false, 1, rfl⟩
      · exact ⟨.column i true false, 1, rfl⟩
  | diagonal i top => exact ⟨.column i top false, 0, by cases top <;> rfl⟩
  | leftSpoke top =>
      cases top
      · exact ⟨.left false, 0, rfl⟩
      · exact ⟨.left true, 2, rfl⟩
  | leftSide top => exact ⟨.left top, 1, by cases top <;> rfl⟩
  | rightSpoke top =>
      cases top
      · exact ⟨.tip, 0, rfl⟩
      · exact ⟨.tip, 2, rfl⟩
  | rightSide top => exact ⟨.right top, 1, by cases top <;> rfl⟩
  | rightBase => exact ⟨.tip, 1, rfl⟩

private theorem coarse_covered {n : ℕ} (e : CoarseEdge n) :
    ∃ (c : Cell n) (k : Fin 3), (coarseIncidence c k).1 = e := by
  cases e with
  | inl e =>
      obtain ⟨c, k, hk⟩ := common_covered e
      exact ⟨some c, k, congrArg Sum.inl hk⟩
  | inr e => exact ⟨none, 1, by cases e; rfl⟩

private theorem fine_covered {n : ℕ} (e : FineEdge n) :
    ∃ (c : FineCell n) (k : Fin 3), (fineIncidence c k).1 = e := by
  cases e with
  | inl e =>
      obtain ⟨c, k, hk⟩ := common_covered e
      exact ⟨.inl c, k, congrArg Sum.inl hk⟩
  | inr e =>
      fin_cases e
      · exact ⟨.inr true, 2, rfl⟩
      · exact ⟨.inr true, 1, rfl⟩
      · exact ⟨.inr false, 1, rfl⟩

private theorem assembled_metric {E Ω : Type*} [Fintype Ω] (M : BilinForm ℝ (E → ℝ))
    (shape : Ω → Shape) (incidence : Ω → Fin 3 → E × Bool)
    (assembly : ∀ x y, M x y = ∑ c, localForm (shape c)
      (fun k => signed x (incidence c k)) (fun k => signed y (incidence c k)))
    (cover : ∀ e, ∃ c k, (incidence c k).1 = e) : IsMetric M := by
  refine ⟨⟨fun x y => ?_⟩, fun x nonzero => ?_⟩
  · rw [assembly, assembly]
    exact Finset.sum_congr rfl (fun c _ => (local_metric (shape c)).symm.eq _ _)
  · obtain ⟨e, he⟩ : ∃ e, x e ≠ 0 := by
      by_contra! zero
      exact nonzero (funext zero)
    obtain ⟨c, j, hj⟩ := cover e
    have localNonzero : (fun k => signed x (incidence c k)) ≠ 0 := by
      intro zero
      have value := congrFun zero j
      change signed x (incidence c j) = 0 at value
      by_cases h : (incidence c j).2 <;> simp [signed, h, hj, he] at value
    rw [assembly]
    refine Finset.sum_pos' (fun d _ => ?_) ⟨c, Finset.mem_univ c, ?_⟩
    · by_cases h : (fun k => signed x (incidence d k)) = 0
      · rw [h, BilinForm.zero_left]
      · exact ((local_metric (shape d)).pos _ h).le
    · exact (local_metric (shape c)).pos _ localNonzero

theorem coarse_metric (n : ℕ) : IsMetric (coarseMass n) :=
  assembled_metric _ coarseShape coarseIncidence coarseMass_apply coarse_covered

theorem fine_metric (n : ℕ) : IsMetric (fineMass n) :=
  assembled_metric _ fineShape fineIncidence fineMass_apply fine_covered

end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.coarse_shape_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.coarse_shape_bound

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.fine_shape_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.fine_shape_bound

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.coarse_metric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.coarse_metric

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.fine_metric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.fine_metric
