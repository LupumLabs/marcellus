import Max.Heat.BranchHeatRealProjection
import Max.Heat.BranchHeatVirtualSubstitution

/-! # Reconstruct the sign program from the admitted branch-heat transcript -/

namespace Max.BranchHeatRealDecision

open BranchHeatProjection (Endpoints HeatScale)
open BranchHeatRealProjection (Domain Reading Transcript denominator floorResidual heat pairResidual)
open BranchHeatVirtualSubstitution (feasibleAt)
open BranchHeatVirtualSubstitution.Param (Family Requirement value value_C)
open Polynomial

set_option autoImplicit false

noncomputable section

structure Limit where
  watts : ℚ
  nonnegative : 0 ≤ watts

inductive Query
  | commonFit
  | atMost (limit : Limit)
  | above (limit : Limit)

def Query.allows (query : Query) (watts : ℝ) : Prop :=
  match query with
  | .commonFit => True
  | .atMost limit => watts ≤ (limit.watts : ℝ)
  | .above limit => (limit.watts : ℝ) < watts

private def strict (tag : Endpoints) : Bool :=
  match tag with
  | .closed => false
  | .openInterval => true

private theorem strict_iff (tag : Endpoints) (v : ℝ) :
    (if strict tag then v < 0 else v ≤ 0) ↔ tag.allows v 0 := by
  cases tag <;> rfl

private def den (r : Reading) : ℚ[X] := 1 + C r.change * X

private theorem den_degree (r : Reading) : (den r).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans (max_le (by simp) _)
  exact (natDegree_C_mul_le ..).trans (by simp)

@[simp] private theorem value_X (a : ℝ) : value a (X : ℚ[X]) = a := by
  simp [value]

@[simp] private theorem den_at (r : Reading) (a : ℝ) : value a (den r) = denominator a r := by
  simp only [den, denominator, map_add, map_one, map_mul, value_C, value_X]
  rw [mul_comm (r.change : ℝ) a]

private def pair (scale : HeatScale) (i j : Reading) : Requirement where
  strict := strict (i.lowerTag.pair j.upperTag)
  q :=
    { a := -scale.value * (i.change - j.change)
      b := 0
      c := C (i.lower - j.upper) * (den i * den j)
      db := by simp
      dc := (natDegree_C_mul_le ..).trans
        (natDegree_mul_le.trans (Nat.add_le_add (den_degree i) (den_degree j)))
      linear := by simp }

private def floor (scale : HeatScale) (j : Reading) : Requirement where
  strict := strict j.upperTag
  q :=
    { a := -scale.value
      b := C scale.value * den j
      c := -(C j.upper * (X * den j))
      db := (natDegree_C_mul_le ..).trans (den_degree j)
      dc := by
        rw [natDegree_neg]
        exact (natDegree_C_mul_le ..).trans
          (natDegree_mul_le.trans (Nat.add_le_add (by simp) (den_degree j)))
      linear := fun h => (scale.positive.ne' (neg_eq_zero.mp h)).elim }

private def affine (b : ℚ) (c : ℚ[X]) (degree : c.natDegree ≤ 2) : Family :=
  ⟨0, C b, c, by simp, degree, by simp⟩

private def geometry : List Requirement :=
  [⟨affine 0 (-X) (by simp), true⟩,
   ⟨affine 0 (X - 1) ((natDegree_sub_le ..).trans (by simp)), false⟩,
   ⟨affine (-1) 0 (by simp), false⟩,
   ⟨affine 1 (X - 1) ((natDegree_sub_le ..).trans (by simp)), false⟩]

private def constantCoefficients (a c : ℚ) : Family :=
  ⟨a, 0, C c, by simp, by simp, by simp⟩

private def threshold (scale : HeatScale) : Query → List Requirement
  | .commonFit => []
  | .atMost limit => [⟨constantCoefficients scale.value (-limit.watts), false⟩]
  | .above limit => [⟨constantCoefficients (-scale.value) limit.watts, true⟩]

variable {n : ℕ}

def requirements (t : Transcript n) (query : Query) : List Requirement :=
  ((List.ofFn fun i => List.ofFn fun j => pair t.scale (t.reading i) (t.reading j)).flatten) ++
    (List.ofFn fun j => floor t.scale (t.reading j)) ++ geometry ++ threshold t.scale query

private def passes (p : Requirement) (a z : ℝ) : Prop :=
  let atom := p.specialize a
  if atom.strict then atom.q.eval z < 0 else atom.q.eval z ≤ 0

private theorem pair_passes (scale : HeatScale) (i j : Reading) (a z : ℝ) :
    passes (pair scale i j) a z ↔ (i.lowerTag.pair j.upperTag).allows (pairResidual scale a z i j) 0 := by
  have eq : ((pair scale i j).specialize a).q.eval z = pairResidual scale a z i j := by
    simp [pair, Requirement.specialize, Family.specialize, BranchHeatVirtualSubstitution.Quad.eval,
      pairResidual, heat]
    ring
  simp only [passes]
  rw [eq]
  exact strict_iff _ _

private theorem floor_passes (scale : HeatScale) (j : Reading) (a z : ℝ) :
    passes (floor scale j) a z ↔ j.upperTag.allows (floorResidual scale a z j) 0 := by
  have eq : ((floor scale j).specialize a).q.eval z = floorResidual scale a z j := by
    simp [floor, Requirement.specialize, Family.specialize, BranchHeatVirtualSubstitution.Quad.eval,
      floorResidual, heat]
    ring
  simp only [passes]
  rw [eq]
  exact strict_iff _ _

private theorem geometry_passes (a z : ℝ) : (∀ p ∈ geometry, passes p a z) ↔ Domain a z := by
  simp [geometry, passes, affine, Requirement.specialize, Family.specialize,
    BranchHeatVirtualSubstitution.Quad.eval]
  constructor
  · rintro ⟨aPos, _, zPos, cap⟩
    exact ⟨by linarith only [aPos], by linarith only [zPos], by linarith only [cap]⟩
  · intro h
    exact ⟨by linarith only [h.positiveCompliance], by linarith only [h.cap, h.nonnegativeDrop],
      by linarith only [h.nonnegativeDrop], by linarith only [h.cap]⟩

private theorem threshold_passes (scale : HeatScale) (query : Query) (a z : ℝ) :
    (∀ p ∈ threshold scale query, passes p a z) ↔ query.allows (heat scale z) := by
  cases query <;> simp [threshold, passes, constantCoefficients, Requirement.specialize,
    Family.specialize, BranchHeatVirtualSubstitution.Quad.eval, Query.allows, heat]

private theorem forall_ofFn {T : Type*} {k : ℕ} (f : Fin k → T) (ok : T → Prop) :
    (∀ x ∈ List.ofFn f, ok x) ↔ ∀ i, ok (f i) := by
  simp only [List.mem_ofFn]
  exact ⟨fun h i => h _ ⟨i, rfl⟩, fun h _ ⟨i, eq⟩ => eq ▸ h i⟩

theorem requirements_iff (t : Transcript n) (query : Query) (a z : ℝ) :
    feasibleAt ((requirements t query).map (fun p => p.specialize a)) z ↔
      Domain a z ∧ t.Projected a z ∧ query.allows (heat t.scale z) := by
  change (∀ p ∈ (requirements t query).map (fun p => p.specialize a),
    if p.strict then p.q.eval z < 0 else p.q.eval z ≤ 0) ↔ _
  simp only [List.forall_mem_map, requirements, List.forall_mem_append]
  change (((∀ p ∈ _, passes p a z) ∧ (∀ p ∈ _, passes p a z)) ∧
    (∀ p ∈ geometry, passes p a z)) ∧ (∀ p ∈ threshold t.scale query, passes p a z) ↔ _
  simp only [List.forall_mem_flatten, forall_ofFn, pair_passes, floor_passes, geometry_passes,
    threshold_passes, Transcript.Projected]
  tauto

theorem at_compliance (t : Transcript n) (query : Query) (a : ℝ) :
    BranchHeatVirtualSubstitution.Param.evaluate (requirements t query)
      (BranchHeatVirtualSubstitution.Param.actual a) = true ↔
      ∃ z b, Domain a z ∧ t.Fits a z b ∧ query.allows (heat t.scale z) := by
  rw [BranchHeatVirtualSubstitution.Param.evaluate_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨domain, projected, side⟩ := (requirements_iff t query a z).mp hz
    obtain ⟨b, fit⟩ := (t.projected_iff domain).mp projected
    exact ⟨z, b, domain, fit, side⟩
  · rintro ⟨z, b, domain, fit, side⟩
    exact ⟨z, (requirements_iff t query a z).mpr ⟨domain, (t.projected_iff domain).mpr ⟨b, fit⟩, side⟩⟩

end

end Max.BranchHeatRealDecision
