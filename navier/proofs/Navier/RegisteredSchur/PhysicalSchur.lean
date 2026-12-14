import Navier.RegisteredSchur.BubbleIndependence
import Navier.RegisteredSchur.SchurRealization
import Navier.RegisteredSchur.SideCurl

/-! The scalar edge and bubble families share the registered physical gradient metric. -/

namespace Navier.RegisteredSchur.PhysicalSchur

open Matrix Polynomial TraceSchur RegisteredTrace RectangularField SchurRealization SideCurl
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev EdgeCoefficients := RowIndex → ℝ

private def pairOf (atOrder : Bool → RowIndex) : EdgeCoefficients →ₗ[ℝ] Pair :=
  (LinearMap.proj (atOrder false)).prod (LinearMap.proj (atOrder true))

private def tangent (p : ℕ) : Pair →ₗ[ℝ] ℝ[X] where
  toFun := coherentTrace p
  map_add' a b := by simp [coherentTrace, Prod.fst_add, Prod.snd_add, add_mul]; abel
  map_smul' a b := by
    rcases b with ⟨x, y⟩
    change C (a * x) * edgeMode p + C (a * y) * edgeMode (p + 1) =
      a • (C x * edgeMode p + C y * edgeMode (p + 1))
    rw [smul_eq_C_mul, map_mul, map_mul]
    ring

private def ordinary (p : ℕ) (k : Fin 5) (s : Side) : EdgeCoefficients →ₗ[ℝ] ℝ[X] :=
  (ordinarySlot k s).elim 0 fun i => (tangent p).comp (pairOf fun b => .inl (i, b))

private def coarse (p : ℕ) : EdgeCoefficients →ₗ[ℝ] ℝ[X] :=
  (tangent p).comp (pairOf fun b => .inr (.inl b))

private def auxiliary (p : ℕ) (upper : Bool) : EdgeCoefficients →ₗ[ℝ] ℝ[X] :=
  (tangent p).comp (pairOf fun b => .inr (.inr (upper, b)))

private def half (upper : Bool) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (if upper then LinearMap.snd .. else LinearMap.fst ..).comp DegreeEdgeTraceRepair.restrict

private def fine (p : ℕ) (upper : Bool) : EdgeCoefficients →ₗ[ℝ] ℝ[X] :=
  (half upper).comp (coarse p) + auxiliary p upper

private def quarterTangentMap (upper : Bool) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := quarterTangent upper
  map_add' _ _ := add_comp ..
  map_smul' _ _ := smul_comp ..

/-- Each intact lift has a single normal factor. The tangential polynomial on
the two fine hanging sides combines the full coherent restriction and auxiliary mode. -/
private def intactTangent (p : ℕ) (k : Fin 5) (s : Side) : EdgeCoefficients →ₗ[ℝ] ℝ[X] :=
  ordinary p k s + match k, s with
  | 0, .east => coarse p
  | 1, .west => fine p false
  | 3, .west => fine p true
  | _, _ => 0

private theorem ordinary_eval (p : ℕ) (k : Fin 5) (s : Side) (e : EdgeData) :
    ordinary p k s e.value = coherentTrace p (ordinaryData e k s) := by
  cases h : ordinarySlot k s with
  | none => simp [ordinary, ordinaryData, h, coherentTrace]
  | some i => simp only [ordinary, ordinaryData, h, Option.elim_some]; rfl

private theorem coarse_eval (p : ℕ) (e : EdgeData) :
    coarse p e.value = coherentTrace p e.coarse := rfl

private theorem auxiliary_eval (p : ℕ) (upper : Bool) (e : EdgeData) :
    auxiliary p upper e.value = coherentTrace p (if upper then e.halves.2 else e.halves.1) := by
  cases upper <;> rfl

private theorem liftTrace_add (p : ℕ) (s t : Side) (f g : ℝ[X]) :
    liftTrace p s t (f + g) = liftTrace p s t f + liftTrace p s t g := by
  cases s <;> cases t <;> simp [liftTrace, sideTensor, tensorTrace, smul_add, add_smul]

private theorem intact_trace (p : ℕ) (e : EdgeData) (k : Fin 5) (s : Side) :
    let F := fun t => liftTrace p t s (intactTangent p k t e.value)
    F .west + F .east + F .south + F .north = ordinaryTrace p e k s + intactHangingTrace p e k s := by
  fin_cases k <;> simp [intactTangent, ordinary_eval, liftTrace_add, ordinaryTrace,
    intactHangingTrace, coarse_eval, fine, auxiliary_eval, half] <;> abel

private structure Probe where
  cell : Fin 5
  side : Side
  high : Bool

private def probe : RowIndex → Probe
  | .inl (i, high) => ⟨(canonicalSide i).1, (canonicalSide i).2, high⟩
  | .inr (.inl high) => ⟨0, .east, high⟩
  | .inr (.inr (upper, high)) => ⟨if upper then 3 else 1, .west, high⟩

private def Probe.degree (q : Probe) (p : ℕ) : ℕ := if q.high then p + 1 else p

private theorem Probe.degree_bounds (q : Probe) (p : ℕ) : p ≤ q.degree p ∧ q.degree p ≤ p + 1 := by
  unfold Probe.degree
  split <;> omega

private def boundaryMoment (n : ℕ) (f : DegreeEdgeTraceRepair.Halves) : ℝ :=
  (2 * (n : ℝ) + 1) * DegreeEdgeTraceRepair.finePair (DegreeEdgeTraceRepair.restrict (mode n)) f

private theorem boundaryMoment_restrict (n : ℕ) (f : ℝ[X]) :
    boundaryMoment n (DegreeEdgeTraceRepair.restrict f) =
      (2 * (n : ℝ) + 1) * DegreeEdgeTraceRepair.coarsePair (mode n) f := by
  simp [boundaryMoment, DegreeEdgeTraceRepair.restrict_isometry]

private theorem measured_row (p : ℕ) (e : EdgeData) (i : RowIndex) :
    let q := probe i
    (registeredRead p e).value i = boundaryMoment (q.degree p) (registeredBoundary p e q.cell q.side) := by
  have high_moment (f : DegreeEdgeTraceRepair.Halves) :
      (splitMoments p f).2 = boundaryMoment (p + 1) f := by
    simp only [splitMoments, boundaryMoment, Nat.cast_add, Nat.cast_one]
    ring
  rcases i with ⟨i, high⟩ | (high | ⟨upper, high⟩)
  · cases high
    · rfl
    · exact high_moment _
  · cases high
    · rfl
    · exact high_moment _
  · cases upper <;> cases high <;> first | rfl | exact high_moment _

private theorem gradientSum_basis {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (field : EdgeCoefficients →ₗ[ℝ] H) (v : EdgeCoefficients) :
    (∑ i : RowIndex, v i • field (Pi.single i 1)) = field v := by
  calc
    _ = ∑ i : RowIndex, field (Pi.single i (v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    _ = _ := by rw [← map_sum, LinearMap.sum_single_apply]

private def gradientX (R : Rectangle) (b : ℝ[X]) : ℝ[X] →ₗ[ℝ] Field where
  toFun a := gradient R a b
  map_add' a c := gradient_add_left R a c b
  map_smul' α a := gradient_smul_left R α a b

private def gradientY (R : Rectangle) (a : ℝ[X]) : ℝ[X] →ₗ[ℝ] Field where
  toFun b := gradient R a b
  map_add' b d := gradient_add_right R a b d
  map_smul' α b := gradient_smul_right R α a b

private def sideGradient (p : ℕ) : Side → ℝ[X] →ₗ[ℝ] Field
  | .west => gradientY unitSquare ((1 - X) ^ (3 * p))
  | .east => gradientY unitSquare (X ^ (3 * p))
  | .south => gradientX unitSquare ((1 - X) ^ (3 * p))
  | .north => gradientX unitSquare (X ^ (3 * p))

private theorem sideGradient_apply (p : ℕ) (s : Side) (q : ℝ[X]) :
    let t := sideTensor p s q
    sideGradient p s q = gradient unitSquare t.1 t.2 := by cases s <;> rfl

private def intactGradient (p : ℕ) (k : Fin 5) : EdgeCoefficients →ₗ[ℝ] Field :=
  let F := fun s => (sideGradient p s).comp (intactTangent p k s)
  F .west + F .east + F .south + F .north

private def quarterGradient (p : ℕ) (upper : Bool) : EdgeCoefficients →ₗ[ℝ] Field :=
  (gradientY (coarseQuarter upper) (quarterNormal p)).comp
    ((quarterTangentMap upper).comp (auxiliary p upper))

private theorem quarterGradient_apply (p : ℕ) (upper : Bool) (e : EdgeData) :
    quarterGradient p upper e.value =
      coarseQuarterGradient p upper (if upper then e.halves.2 else e.halves.1) := by
  change gradient (coarseQuarter upper) (quarterNormal p)
    (quarterTangent upper (auxiliary p upper e.value)) = _
  rw [auxiliary_eval, coarseQuarterGradient]

/-- The auxiliary quarters enter the coarse field, so their overlap with intact
coarse tensors contributes to the same Gram. -/
def edgeFieldMap (p : ℕ) : EdgeCoefficients →ₗ[ℝ] PatchField :=
  (∑ k : Fin 5, (onCell k).comp (intactGradient p k)) +
    (onCell 0).comp (quarterGradient p false) + (onCell 0).comp (quarterGradient p true)

/-- Registered scalar gradient columns in the declared thirty-two-row order. -/
def edgeField (p : ℕ) (i : RowIndex) : PatchField := edgeFieldMap p (Pi.single i 1)

/-- A registered restricted cell-bubble column. -/
abbrev bubbleField := BubbleIndependence.bubble

private theorem sum_edgeField (p : ℕ) (v : EdgeCoefficients) :
    gradientSum (edgeField p) v = edgeFieldMap p v :=
  gradientSum_basis (edgeFieldMap p) v

private theorem normalizedMoment_add (n : ℕ) (f g : ℝ[X]) :
    normalizedMoment n (f + g) = normalizedMoment n f + normalizedMoment n g := by
  simp [normalizedMoment, map_add, mul_add]

private theorem intactGradient_work {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n)
    (e : EdgeData) (k : Fin 5) (s : Side) :
    ⟪intactGradient p k e.value, fullSideCurl p n s⟫ =
      normalizedMoment n (ordinaryTrace p e k s + intactHangingTrace p e k s) := by
  have read (t : Side) (f : ℝ[X]) :
      ⟪sideGradient p t f, fullSideCurl p n s⟫ = normalizedMoment n (liftTrace p t s f) := by
    rw [sideGradient_apply, fullSideCurl_work hp hn]
    rfl
  simp only [intactGradient, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left,
    read, ← normalizedMoment_add]
  exact congrArg (normalizedMoment n) (intact_trace p e k s)

private theorem boundaryMoment_add (n : ℕ) (f g : DegreeEdgeTraceRepair.Halves) :
    boundaryMoment n (f + g) = boundaryMoment n f + boundaryMoment n g := by
  simp [boundaryMoment, map_add, mul_add]

private theorem boundaryMoment_quarters {p : ℕ} (hp : 4 ≤ p) (n : ℕ) (s : Side)
    (a : Halves) : boundaryMoment n (quartersTrace p a s) =
      if s = .east then quarterMoment n false (coherentTrace p a.1) +
        quarterMoment n true (coherentTrace p a.2) else 0 := by
  rw [quartersTrace_eq hp]
  by_cases east : s = .east
  · simp only [east, if_true, boundaryMoment, DegreeEdgeTraceRepair.finePair_apply,
      quarterMoment, auxiliaryTrace]
    change (2 * (n : ℝ) + 1) *
      ((DegreeEdgeTraceRepair.coarsePair (halfPolynomial false (mode n)) (coherentTrace p a.1) +
        DegreeEdgeTraceRepair.coarsePair (halfPolynomial true (mode n)) (coherentTrace p a.2)) / 2) = _
    ring
  · simp [east, boundaryMoment]

private theorem edgeFieldMap_work {p n : ℕ} (hp : 4 ≤ p) (hn : 0 < n)
    (e : EdgeData) (k : Fin 5) (s : Side) :
    ⟪edgeFieldMap p e.value, onCell k (fullSideCurl p n s)⟫ =
      boundaryMoment n (registeredBoundary p e k s) := by
  have intact : (∑ c : Fin 5, if c = k then
      ⟪intactGradient p c e.value, fullSideCurl p n s⟫ else 0) =
      ⟪intactGradient p k e.value, fullSideCurl p n s⟫ := by simp
  simp only [edgeFieldMap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    inner_add_left, sum_inner, inner_onCell, intact]
  simp only [intactGradient_work hp hn,
    quarterGradient_apply, coarseQuarterGradient_work hp hn, Bool.false_eq_true, if_false,
    if_true]
  rw [registeredBoundary, boundaryMoment_add, boundaryMoment_restrict]
  change normalizedMoment n _ + _ + _ = normalizedMoment n _ + _
  by_cases at_coarse : k = 0
  · simp only [at_coarse, if_true, boundaryMoment_quarters hp]
    by_cases east : s = .east <;> simp [east, add_assoc]
  · simp [at_coarse, Ne.symm at_coarse, boundaryMoment]

/-- The physical representative of a registered normalized boundary row. -/
def boundaryCurl (p : ℕ) (i : RowIndex) : PatchField :=
  let q := probe i
  onCell q.cell (fullSideCurl p (q.degree p) q.side)

theorem boundaryCurl_energy {p : ℕ} (hp : 4 ≤ p) (i : RowIndex) : ‖boundaryCurl p i‖ ^ 2 ≤ 1 := by
  let q := probe i
  have orders := q.degree_bounds p
  rw [boundaryCurl, normSq_onCell]
  exact fullSideCurl_energy_le_one hp orders.1 orders.2 q.side

theorem edgeField_row {p : ℕ} (hp : 4 ≤ p) (e : EdgeData) (i : RowIndex) :
    ⟪edgeFieldMap p e.value, boundaryCurl p i⟫ = (registeredRead p e).value i := by
  have hn : 0 < (probe i).degree p := by have := (probe i).degree_bounds p; omega
  rw [boundaryCurl, edgeFieldMap_work hp hn, measured_row]

theorem bubbleField_row_zero {p : ℕ} (hp : 4 ≤ p) (a : BubbleIndex p) (i : RowIndex) :
    ⟪bubbleField p a, boundaryCurl p i⟫ = 0 := by
  let q := probe i
  have hn : 0 < q.degree p := by have := q.degree_bounds p; omega
  change ⟪onCell a.1 _, onCell q.cell (fullSideCurl p (q.degree p) q.side)⟫ = 0
  rw [inner_onCell]
  simp [fullSideCurl_work hp hn, bubbleTensor_trace q.side a.2.property.1 a.2.property.2.1,
    normalizedMoment]

private theorem residual_read {p : ℕ} (hp : 4 ≤ p) (X : Matrix (BubbleIndex p) RowIndex ℝ)
    (e : EdgeData) (i : RowIndex) :
    ⟪residualGradient (bubbleField p) (edgeField p) X e.value, boundaryCurl p i⟫ =
      (registeredRead p e).value i := by
  rw [residualGradient, inner_sub_left, sum_edgeField, edgeField_row hp]
  simp [gradientSum, sum_inner, real_inner_smul_left, bubbleField_row_zero hp]

/-- A checked solve for the shared bubble Gram gives a uniform floor for the
actual registered scalar edge Schur block in the raw coefficient norm. -/
theorem schur_floor_of_solve {p : ℕ} (hp : 4 ≤ p) {X : Matrix (BubbleIndex p) RowIndex ℝ}
    (solve : Matrix.gram ℝ (bubbleField p) * X = crossGram (bubbleField p) (edgeField p))
    (v : EdgeCoefficients) : v ⬝ᵥ v ≤
      50688 * (v ⬝ᵥ (gradientSchur (bubbleField p) (edgeField p) X *ᵥ v)) := by
  have recover (v : EdgeCoefficients) : v ⬝ᵥ v ≤ (1584 : ℝ) * ∑ i,
      ⟪residualGradient (bubbleField p) (edgeField p) X v, boundaryCurl p i⟫ ^ 2 := by
    let e := edgeDataEquiv.symm v
    have coeff : e.value = v := edgeDataEquiv.apply_symm_apply v
    calc
      _ = edgeSq e := by rw [edgeSq_eq_dotProduct_values, coeff]
      _ ≤ 1584 * edgeSq (registeredRead p e) := registered_read_floor hp e
      _ = _ := by
        rw [edgeSq_eq_dotProduct_values]
        simp only [dotProduct, ← coeff, residual_read hp, pow_two]
  have h := schur_floor_of_recovered_rows (bubbleField p) (edgeField p) solve (boundaryCurl p)
    (boundaryCurl_energy hp) (by norm_num : (0 : ℝ) ≤ 1584) recover v
  rw [rowIndex_card] at h
  norm_num at h
  exact h

/-- The Schur complement of the actual registered bubble block. -/
def registeredSchur (p : ℕ) : Matrix RowIndex RowIndex ℝ :=
  gradientSchur (bubbleField p) (edgeField p)
    ((Matrix.gram ℝ (bubbleField p))⁻¹ * crossGram (bubbleField p) (edgeField p))

theorem registeredSchur_floor {p : ℕ} (hp : 4 ≤ p) (v : EdgeCoefficients) :
    (1 / 50688 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (registeredSchur p *ᵥ v) := by
  have scaled := schur_floor_of_solve hp
    (BubbleIndependence.bubble_gram_solve p (crossGram (bubbleField p) (edgeField p))) v
  change v ⬝ᵥ v ≤ 50688 * (v ⬝ᵥ (registeredSchur p *ᵥ v)) at scaled
  linarith only [scaled]

end

end Navier.RegisteredSchur.PhysicalSchur

/-- info: 'Navier.RegisteredSchur.PhysicalSchur.registeredSchur_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.PhysicalSchur.registeredSchur_floor
