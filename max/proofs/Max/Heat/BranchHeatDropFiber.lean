import Max.Heat.BranchHeatQuadraticOracle
import Max.Heat.BranchHeatRealDecision

/-! # The physical compliance fiber at a fixed real drop -/

namespace Max.BranchHeatDropFiber

open BranchHeatFiberEvidence (Evidence Fiber Verdict check positiveCompliance)
open BranchHeatProjection (Endpoints HeatScale)
open BranchHeatQuadraticOracle (Coefficients Pair Radicand)
open BranchHeatRealDecision (Query)
open BranchHeatRealProjection (Domain Reading Transcript denominator floorResidual heat pairResidual)
open BranchHeatVirtualSubstitution (Quad feasibleAt)
open BranchHeatVirtualSubstitution.Param (Column Family Requirement value value_C)
open Polynomial

set_option autoImplicit false

noncomputable section

private def strict : Endpoints → Bool
  | .closed => false
  | .openInterval => true

private theorem strict_iff (tag : Endpoints) (x : ℝ) :
    (if strict tag then x < 0 else x ≤ 0) ↔ tag.allows x 0 := by
  cases tag <;> rfl

@[simp] private theorem value_X (z : ℝ) : value z (X : ℚ[X]) = z := by simp [value]

private theorem squareTerm_degree (k : ℚ) : (C k * X ^ 2).natDegree ≤ 2 :=
  (natDegree_C_mul_le ..).trans (by simp)

private def pair (scale : HeatScale) (i j : Reading) : Requirement where
  strict := strict (i.lowerTag.pair j.upperTag)
  q :=
    let h := i.lower - j.upper
    { a := h * i.change * j.change
      b := C (h * (i.change + j.change))
      c := C h - C (scale.value * (i.change - j.change)) * X ^ 2
      db := by rw [natDegree_C]; decide
      dc := (natDegree_sub_le ..).trans (max_le (by simp) (squareTerm_degree _))
      linear := fun _ => by rw [coeff_C_zero] }

private def floor (scale : HeatScale) (j : Reading) (upper : 0 < j.upper) : Requirement where
  strict := strict j.upperTag
  q :=
    { a := -j.upper * j.change
      b := C (scale.value * j.change) * X - C j.upper
      c := C scale.value * X - C scale.value * X ^ 2
      db := (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp))
      dc := (natDegree_sub_le ..).trans
        (max_le ((natDegree_C_mul_le ..).trans (by simp)) (squareTerm_degree _))
      linear := by
        intro zero
        have editZero : j.change = 0 := (mul_eq_zero.mp zero).resolve_left (neg_ne_zero.mpr upper.ne')
        simp [editZero] }

private def affine (b : ℚ) (c : ℚ[X]) (degree : c.natDegree ≤ 2) : Family :=
  ⟨0, C b, c, by simp, degree, by simp⟩

private def geometry : List Requirement :=
  [positiveCompliance, ⟨affine 0 (-X) (by simp), false⟩,
    ⟨affine 1 (X - 1) ((natDegree_sub_le ..).trans (by simp)), false⟩]

private def threshold (scale : HeatScale) : Query → List Requirement
  | .commonFit => []
  | .atMost limit =>
    [⟨affine 0 (C scale.value * X ^ 2 - C limit.watts)
      ((natDegree_sub_le ..).trans (max_le (squareTerm_degree _) (by simp))), false⟩]
  | .above limit =>
    [⟨affine 0 (C limit.watts - C scale.value * X ^ 2)
      ((natDegree_sub_le ..).trans (max_le (by simp) (squareTerm_degree _))), true⟩]

variable {n : ℕ}

/-- Compile the tagged physical fiber. Positive upper endpoints ensure that
any floor atom with zero quadratic coefficient has a constant linear coefficient. -/
def build (t : Transcript n) (query : Query)
    (positiveUpper : ∀ j, 0 < (t.reading j).upper) : Fiber where
  atoms := geometry ++
    ((List.ofFn fun i => List.ofFn fun j => pair t.scale (t.reading i) (t.reading j)).flatten) ++
    (List.ofFn fun j => floor t.scale (t.reading j) (positiveUpper j)) ++ threshold t.scale query
  positive := by simp [geometry]

private def passes (p : Requirement) (a z : ℝ) : Prop :=
  let atom := p.specialize z
  if atom.strict then atom.q.eval a < 0 else atom.q.eval a ≤ 0

private theorem pair_passes (scale : HeatScale) (i j : Reading) (a z : ℝ) :
    passes (pair scale i j) a z ↔ (i.lowerTag.pair j.upperTag).allows (pairResidual scale a z i j) 0 := by
  have eval : ((pair scale i j).specialize z).q.eval a = pairResidual scale a z i j := by
    simp [pair, Requirement.specialize, Family.specialize, Quad.eval, pairResidual, denominator, heat]
    ring
  simp only [passes]
  rw [eval]
  exact strict_iff _ _

private theorem floor_passes (scale : HeatScale) (j : Reading) (upper : 0 < j.upper) (a z : ℝ) :
    passes (floor scale j upper) a z ↔ j.upperTag.allows (floorResidual scale a z j) 0 := by
  have eval : ((floor scale j upper).specialize z).q.eval a = floorResidual scale a z j := by
    simp [floor, Requirement.specialize, Family.specialize, Quad.eval, floorResidual, denominator, heat]
    ring
  simp only [passes]
  rw [eval]
  exact strict_iff _ _

private theorem geometry_passes (a z : ℝ) : (∀ p ∈ geometry, passes p a z) ↔ Domain a z := by
  simp [geometry, passes, positiveCompliance, affine, Requirement.specialize, Family.specialize, Quad.eval]
  constructor
  · rintro ⟨pos, nonneg, cap⟩
    exact ⟨by linarith only [pos], nonneg, by linarith only [cap]⟩
  · intro dom
    exact ⟨by linarith only [dom.positiveCompliance], dom.nonnegativeDrop, by linarith only [dom.cap]⟩

private theorem threshold_passes (scale : HeatScale) (query : Query) (a z : ℝ) :
    (∀ p ∈ threshold scale query, passes p a z) ↔ query.allows (heat scale z) := by
  cases query <;> simp [threshold, passes, affine, Requirement.specialize, Family.specialize,
    Quad.eval, Query.allows, heat, sub_neg]

private theorem forall_ofFn {Ty : Type*} {k : ℕ} (f : Fin k → Ty) (ok : Ty → Prop) :
    (∀ x ∈ List.ofFn f, ok x) ↔ ∀ i, ok (f i) := by
  simp only [List.mem_ofFn]
  exact ⟨fun h i => h _ ⟨i, rfl⟩, fun h _ ⟨i, eq⟩ => eq ▸ h i⟩

private theorem atoms_iff (t : Transcript n) (query : Query)
    (positiveUpper : ∀ j, 0 < (t.reading j).upper) (a z : ℝ) :
    feasibleAt ((build t query positiveUpper).atoms.map (fun p => p.specialize z)) a ↔
      Domain a z ∧ t.Projected a z ∧ query.allows (heat t.scale z) := by
  unfold feasibleAt
  simp only [List.forall_mem_map, build, List.forall_mem_append]
  change (((∀ p ∈ geometry, passes p a z) ∧ (∀ p ∈ _, passes p a z)) ∧
    (∀ p ∈ _, passes p a z)) ∧ (∀ p ∈ threshold t.scale query, passes p a z) ↔ _
  simp only [List.forall_mem_flatten, forall_ofFn, pair_passes, floor_passes, geometry_passes,
    threshold_passes, Transcript.Projected, and_assoc]

/-- At each real drop, the compiled fiber is feasible exactly when there is a
compliance and shared baseline satisfying the original endpoint and heat tags. -/
theorem feasible_iff (t : Transcript n) (query : Query)
    (positiveUpper : ∀ j, 0 < (t.reading j).upper) (z : ℝ) :
    (build t query positiveUpper).Feasible z ↔
      ∃ a b, Domain a z ∧ t.Fits a z b ∧ query.allows (heat t.scale z) := by
  unfold Fiber.Feasible
  simp only [atoms_iff]
  constructor
  · rintro ⟨a, dom, projected, allowed⟩
    obtain ⟨b, fit⟩ := (t.projected_iff dom).mp projected
    exact ⟨a, b, dom, fit, allowed⟩
  · rintro ⟨a, b, dom, fit, allowed⟩
    exact ⟨a, dom, (t.projected_iff dom).mpr ⟨b, fit⟩, allowed⟩

/-- A verdict from the checked bracket refers to the original physical fit at its selected drop. -/
theorem check_at_unique_root {d : Radicand} (retained : Pair d) (p : Column) (lo hi : ℚ) (z : ℝ)
    (unique : ∀ x : ℝ, ((lo : ℝ) < x ∧ x < (hi : ℝ)) ∧ value x p.val = 0 → x = z)
    (sectionChecked : retained.matchesSection (Coefficients.ofColumn p) lo hi = true)
    (t : Transcript n) (query : Query) (positiveUpper : ∀ j, 0 < (t.reading j).upper) (e : Evidence) :
    let fit := ∃ a b, Domain a z ∧ t.Fits a z b ∧ query.allows (heat t.scale z)
    match check (build t query positiveUpper) retained.oracle e with
    | .fit => fit
    | .excluded => ¬ fit
    | .rejected => True := by
  have claim := retained.check_fiber_at_unique_root p lo hi z unique sectionChecked
    (build t query positiveUpper) e
  cases verdict : check (build t query positiveUpper) retained.oracle e with
  | fit =>
    simp only [verdict, Verdict.Claim, feasible_iff] at claim
    exact claim
  | excluded =>
    simp only [verdict, Verdict.Claim, feasible_iff] at claim
    exact claim
  | rejected => trivial

end

end Max.BranchHeatDropFiber
