import Max.Whitney.WhitneyPatchTwoCellMesh
import Max.Whitney.WhitneyPatchPhysicalSoundness

/-! A signed work test condenses two physical two-coordinate patches to one shared scalar each. -/

namespace Max.WhitneyPatchTwoCell

open WhitneyPatchTwoCellMesh WhitneyPatchPhysicalSoundness WhitneyPatchPhysicalWork WhitneyPatchPhysicalCurl
open WhitneyPatchFrame WhitneyTetrahedralMoments AffineTetrahedralOverlap PatchCurlChartSoundness
open PatchCurlChartSoundness.ActiveEdges WorkCurlCondensation
open scoped Classical

set_option autoImplicit false
noncomputable section

private def weights : Fin 3 → ℚ := ![1, -1/2, -1/2]
def tests (_ : Unit) (e : Fin 3) : ℝ := weights e
private def tip (p : Bool) : Fin 3 := if p then 2 else 1
private abbrev S (p : Bool) := support frame id p
private theorem singleton_owned (p : Bool) : owned id p = {p} := by ext c; simp [owned]

private theorem active_iff (p : Bool) (e : Fin 3) : e ∈ S p ↔ e = 0 ∨ e = tip p := by
  simp only [S, support, Frame.active, singleton_owned, Set.mem_setOf_eq, Finset.mem_singleton,
    exists_eq_left]
  exact (by decide +kernel : ∀ p e, (frame.incident p e).isSome = true ↔ e = 0 ∨ e = tip p) p e

private def shared (p : Bool) : S p := ⟨0, (active_iff p 0).mpr (Or.inl rfl)⟩
private def axial (p : Bool) : S p := ⟨tip p, (active_iff p _).mpr (Or.inr rfl)⟩
private def seam : (S false ∩ S true : Set (Fin 3)) := ⟨0, (shared false).property, (shared true).property⟩

private theorem seam_zero (e : (S false ∩ S true : Set (Fin 3))) : e.val = 0 := by
  have l := (active_iff false _).mp e.property.1
  have r := (active_iff true _).mp e.property.2
  rcases l with he | he
  · exact he
  rcases r with hr | hr
  · exact hr
  simp [tip, he] at hr

/-- Exact work columns and Cartesian curls computed directly from the registered vertices and incidences. -/
private def columns (p : Bool) : Fin 3 → Fin 3 → ℚ :=
  if p then ![![0,2,2], ![0,0,0], ![2,-2,0]] else ![![0,-2,2], ![-2,2,0], ![0,0,0]]

private theorem tables :
    (∀ p f, (∑ e, weights e * cellWorkQ frame p e f) = if f = 0 then (1/16 : ℚ) else 0) ∧
    (∀ p e k, curlColumnQ (cells p) (frame.incident p e) k = columns p e k) ∧
    (∀ p, volumeQ (cells p) = 1/6) := by decide +kernel

theorem work_row (p : Bool) (x : S p → ℝ) (w : Unit) :
    localWork frame tests (owned id p) 1 x w = x (shared p) / 16 := by
  change targetWork frame tests (owned id p) 1 (extend (S p) x) w = _
  rw [targetWork_apply, singleton_owned, Finset.sum_singleton, one_mul, Finset.sum_comm]
  have row (f : Fin 3) : (∑ e, tests w e * (cellWorkQ frame p e f : ℝ)) =
      if f = 0 then (1 / 16 : ℝ) else 0 := by
    simpa only [tests, Rat.cast_sum, Rat.cast_mul, apply_ite Rat.cast, Rat.cast_zero,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using congrArg (fun z : ℚ => (z : ℝ)) (tables.1 p f)
  simp_rw [← Finset.sum_mul, row]
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, extend_apply, dif_pos (show 0 ∈ S p from (shared p).property)]
    change (1 / 16 : ℝ) * x (shared p) = _
    ring
  · intro f _ hf
    rw [if_neg hf, zero_mul]
  · simp

theorem curl_gram (p : Bool) (x y : S p → ℝ) :
    localCurl frame (owned id p) 1 x y =
      (4*x (shared p)*y (shared p) - 2*x (shared p)*y (axial p) -
        2*x (axial p)*y (shared p) + 4*x (axial p)*y (axial p))/3 := by
  have full (c : Bool) (u v : Fin 3 → ℝ) : patchCurlForm cells frame.incident (owned id c) 1 u v =
      (4*u 0*v 0 - 2*u 0*v (tip c) - 2*u (tip c)*v 0 + 4*u (tip c)*v (tip c))/3 := by
    rw [patchCurlForm_apply, singleton_owned, Finset.sum_singleton, tables.2.2]
    simp only [curlRow, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, tables.2.1]
    cases c <;> norm_num [Fin.sum_univ_three, columns, Matrix.cons_val_three, Matrix.cons_val_two, tip] <;> ring
  change patchCurlForm cells frame.incident (owned id p) 1 (extend (S p) x) (extend (S p) y) = _
  rw [full]
  simp only [extend_apply, dif_pos (show 0 ∈ S p from (shared p).property),
    dif_pos (show tip p ∈ S p from (axial p).property)]
  rfl

private def projection (p : Bool) : (S p → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (shared p)
private def lift (p : Bool) : ℝ →ₗ[ℝ] (S p → ℝ) := LinearMap.pi fun e =>
  if e.val = 0 then LinearMap.id else (1/2 : ℝ) • LinearMap.id

private theorem lift_shared (p : Bool) (s : ℝ) : lift p s (shared p) = s := by simp [lift, shared]
private theorem lift_axial (p : Bool) (s : ℝ) : lift p s (axial p) = s/2 := by
  cases p <;> simp [lift, axial, tip, div_eq_mul_inv, mul_comm]

private def trace (p : Bool) : (S p → ℝ) →ₗ[ℝ] ((S false ∩ S true : Set _) → ℝ) :=
  LinearMap.funLeft ℝ ℝ fun e => ⟨e.val, by cases p; exact e.property.1; exact e.property.2⟩

private theorem trace_at (p : Bool) (v : S p → ℝ) (e) : trace p v e = v (shared p) :=
  congrArg v (Subtype.ext (seam_zero e))

private def chart (p : Bool) : Chart (localCurl frame (owned id p) 1) (trace p)
    (localWork frame tests (owned id p) 1) (projection p) where
  lift := lift p
  project := lift_shared p
  traceFactor v := by ext e; simp only [trace_at, lift_shared, projection, LinearMap.proj_apply]
  workFactor v := by ext w; simp only [work_row, lift_shared, projection, LinearMap.proj_apply]
  energyFactor s v := by simp only [curl_gram, lift_shared, lift_axial, projection, LinearMap.proj_apply]; ring

def leftChart : LeftChart frame tests id 1 (projection false) := chart false
def rightChart : RightChart frame tests id 1 (projection true) := chart true

/-- Each owner keeps one scalar from two active physical edge coordinates. -/
theorem chart_ranks (p : Bool) :
    Module.finrank ℝ (S p → ℝ) = 2 ∧ Module.finrank ℝ (LinearMap.range (projection p)) = 1 := by
  classical
  have distinct : (0 : Fin 3) ≠ tip p := by cases p <;> decide
  let enum : Bool ≃ S p :=
    { toFun := fun b => if b then axial p else shared p
      invFun := fun e => decide (e.val ≠ 0)
      left_inv := by rintro ⟨⟩ <;> simp [shared, axial, distinct.symm]
      right_inv := by
        intro e
        rcases (active_iff p _).mp e.property with a | a
        · apply Subtype.ext
          simp [a, shared]
        · apply Subtype.ext
          simp [a, axial, distinct.symm] }
  have surj : Function.Surjective (projection p) := fun s => ⟨lift p s, lift_shared p s⟩
  rw [Module.finrank_fintype_fun_eq_card, ← Fintype.card_congr enum, LinearMap.range_eq_top.mpr surj]
  simp

private theorem reduced_energy (p : Bool) (s : ℝ) : (chart p).sectionOf.reducedForm s s = s^2 := by
  change localCurl frame (owned id p) 1 (lift p s) (lift p s) = _
  rw [curl_gram, lift_shared, lift_axial]
  ring

/-- At the signed receipt 1/8, equality of the shared trace forces both retained scalars to one.
The two stationary lifts each contribute one unit of squared weak-curl energy. -/
theorem exact_budget (β : ℝ) : Feasible frame tests 1 (fun _ => 1/8) β ↔ 2 ≤ β := by
  rw [budget_iff frame tests id 1 mesh leftChart rightChart]
  change (∃ s q, trace false (lift false s) = trace true (lift true q) ∧
    localWork frame tests (owned id false) 1 (lift false s) +
      localWork frame tests (owned id true) 1 (lift true q) = (fun _ => 1/8) ∧
    (chart false).sectionOf.reducedForm s s + (chart true).sectionOf.reducedForm q q ≤ β) ↔ _
  constructor
  · rintro ⟨s,q,ht,hw,he⟩
    have eq := congrFun ht seam
    have receipt := congrFun hw ()
    simp only [trace_at, lift_shared] at eq
    simp only [Pi.add_apply, work_row, lift_shared] at receipt
    simp only [reduced_energy] at he
    obtain rfl : s = q := eq
    have hs : s = 1 := by linarith
    norm_num [hs] at he
    exact he
  · intro hb
    refine ⟨1, 1, funext (fun e => ?_), funext (fun w => ?_), ?_⟩
    · simp only [trace_at, lift_shared]
    · norm_num [Pi.add_apply, work_row, lift_shared]
    · rw [reduced_energy, reduced_energy]
      norm_num
      exact hb

private def originalQ : Fin 3 → ℚ := ![1,0,0]
def original (e : Fin 3) : ℝ := originalQ e

/-- The self-overlap certificate identifies the prescribed signed receipt with the source integral. -/
theorem source_receipt : sourceIntegral frame frame tests original 1 = fun _ => 1/8 := by
  have checked : (∑ i, ∑ j, ∑ e, ∑ f,
      weights f * crossWorkQ frame frame cells id id i j e f * originalQ e) = 1/8 := by decide +kernel
  rw [← certified_source_work frame tests 1 overlap frame original (by norm_num)]
  funext w
  rw [originalWork_apply, one_mul]
  simpa only [tests, original, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    congrArg (fun z : ℚ => (z : ℝ)) checked

theorem original_exact_budget (β : ℝ) :
    Feasible frame tests 1 (sourceIntegral frame frame tests original 1) β ↔ 2 ≤ β := by
  rw [source_receipt, exact_budget]

end
end Max.WhitneyPatchTwoCell

/-- info: 'Max.WhitneyPatchTwoCell.exact_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTwoCell.exact_budget

/-- info: 'Max.WhitneyPatchTwoCell.original_exact_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTwoCell.original_exact_budget
