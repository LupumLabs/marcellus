import Mhd.NativeCt.NativeCt
import Mhd.Hall.NativeHallGuide
import Mathlib.Tactic.Eval

/-!
# Two native Hall midpoint steps from the same field

The two midpoint fields on the unit `3 × 3 × 1` torus are specified by periodic
edge primitives. They differ from a common center by `±256` times the curl of
two unit edges. At step size two the inverse midpoint equation sends both to the
same starting field. The signed guide work distinguishes the resulting endpoints.
-/

namespace Mhd.HallMidpointBranchWitness

open Mhd.HallAdjoint (Triple dot hallCross)
open Mhd.HallAdjoint.Periodic (cartesian Field)
open Mhd.NativeHallGuide

abbrev Site := Fin 3 × Fin 3 × Fin 1
private abbrev wraps := cartesian 3 3 1

noncomputable def grid : Grid Site := ⟨wraps, (1, 1, 1), by norm_num⟩
noncomputable def guide : Triple := (1, 0, 0)

/-- A single low-coefficient cell at the origin. -/
def coefficientQ (p : Site) : ℚ := if p = (0, 0, 0) then 1 else 2
noncomputable def coefficient (p : Site) : ℝ := coefficientQ p

private abbrev QField := NativeCt.FieldOf ℚ Site
private abbrev Perm := Equiv.Perm Site

private def average (s : Perm) (a : Site → ℚ) (p : Site) : ℚ := (a p + a (s p)) / 2

private def faceAverage (b : QField) : QField :=
  NativeCt.Field.ofComponents (average wraps.x (NativeCt.Field.x b))
    (average wraps.y (NativeCt.Field.y b)) (average wraps.z (NativeCt.Field.z b))

private def gatherQ (b : QField) : QField :=
  NativeCt.Field.ofComponents (average wraps.y (average wraps.z (NativeCt.Field.x b)))
    (average wraps.z (average wraps.x (NativeCt.Field.y b)))
    (average wraps.x (average wraps.y (NativeCt.Field.z b)))

private def scatterQ (b : QField) : QField :=
  NativeCt.Field.ofComponents (average wraps.z.symm (average wraps.y.symm (NativeCt.Field.x b)))
    (average wraps.x.symm (average wraps.z.symm (NativeCt.Field.y b)))
    (average wraps.y.symm (average wraps.x.symm (NativeCt.Field.z b)))

private def crossQ (k : ℚ) (u v : NativeCt.TripleOf ℚ) : NativeCt.TripleOf ℚ :=
  (k * (u.2.1 * v.2.2 - u.2.2 * v.2.1), k * (u.2.2 * v.1 - u.1 * v.2.2),
    k * (u.1 * v.2.1 - u.2.1 * v.1))

private def emfQ (b : QField) : QField :=
  let j := gatherQ (NativeCt.curlT wraps b)
  let v := gatherQ (scatterQ (faceAverage b))
  scatterQ fun p ↦ crossQ (coefficientQ p) (j p) (v p)

private noncomputable def realize (a : QField) : Density Site :=
  fun p ↦ ((a p).1, (a p).2.1, (a p).2.2)

private theorem realize_curl (a : QField) :
    curl grid (realize a) = realize (NativeCt.curl wraps a) := by
  funext p
  simp [curl, grid, realize, Field.ofComponents, Field.x, Field.y, Field.z, NativeCt.curl,
    NativeCt.d, NativeCt.Field.ofComponents, NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z]

private theorem realize_current (a : QField) :
    current grid (realize a) = realize (NativeCt.curlT wraps a) := by
  funext p
  simp [current, grid, realize, Field.ofComponents, Field.x, Field.y, Field.z, NativeCt.curlT,
    NativeCt.dT, NativeCt.d, NativeCt.Field.ofComponents, NativeCt.Field.x, NativeCt.Field.y,
    NativeCt.Field.z, Prod.ext_iff]
  (repeat' apply And.intro) <;> ring

private theorem realize_faces (a : QField) : gatherFaces grid (realize a) = realize (faceAverage a) := by
  funext p
  simp [gatherFaces, grid, realize, Field.ofComponents, Field.x, Field.y, Field.z, faceAverage,
    average, NativeCt.Field.ofComponents, NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z]

private theorem realize_gather (a : QField) : gatherEdges grid (realize a) = realize (gatherQ a) := by
  funext p
  simp [gatherEdges, grid, realize, Field.ofComponents, Field.x, Field.y, Field.z, gatherQ,
    average, Module.End.mul_apply, NativeCt.Field.ofComponents, NativeCt.Field.x,
    NativeCt.Field.y, NativeCt.Field.z]

private theorem realize_scatter (a : QField) : scatter grid (realize a) = realize (scatterQ a) := by
  funext p
  simp [scatter, grid, realize, Field.ofComponents, Field.x, Field.y, Field.z, scatterQ,
    average, Module.End.mul_apply, NativeCt.Field.ofComponents, NativeCt.Field.x, NativeCt.Field.y,
    NativeCt.Field.z]

private theorem realize_emf (a : QField) : electricField grid coefficient (realize a) = realize (emfQ a) := by
  unfold electricField pairing emfQ
  simp only [LinearMap.comp_apply, realize_current, realize_faces, realize_scatter, realize_gather]
  rw [← realize_scatter]
  congr 1
  funext p
  simp [coefficient, hallCross, crossQ, realize]

/-- The in-plane edge components have denominator 1215. The third component
is the integer stream function for the two in-plane face components. -/
private def centerPotential (p : Site) : NativeCt.TripleOf ℚ :=
  let i := p.1
  let j := p.2.1
  let ax : Fin 3 → Fin 3 → ℚ := ![![-78848, 154016, 0], ![70336, 4112, 0], ![-12032, -26848, 0]]
  let ay : Fin 3 → Fin 3 → ℚ := ![![12912, 0, 0], ![100704, 0, 0], ![0, 0, 0]]
  let az : Fin 3 → Fin 3 → ℚ := ![![8, 8, -8], ![4, -4, -4], ![0, 0, 0]]
  (ax i j / 1215, ay i j / 1215, az i j)

private def directionPotential (p : Site) : NativeCt.TripleOf ℚ :=
  (if p = (2, 1, 0) then 1 else 0, if p = (1, 0, 0) then 1 else 0, 0)

private def potentialQ (plus : Bool) : QField :=
  centerPotential + (if plus then (256 : ℚ) else -256) • directionPotential

private def midpointQ (plus : Bool) : QField :=
  NativeCt.curl wraps (potentialQ plus) + fun _ ↦ (1, 0, 0)

private def beforeQ (plus : Bool) : QField :=
  midpointQ plus + NativeCt.curl wraps (emfQ (midpointQ plus))

/- Reify the nine rational rows one stencil layer at a time. Each table, including
the two gathered fields used by the cross product, is checked by kernel reduction. -/
private abbrev Samples := Array (NativeCt.TripleOf ℚ)
private def samples (a : QField) : Samples :=
  Array.ofFn fun i : Fin 9 ↦ a (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩, 0)
private def readSamples (a : Samples) (p : Site) : NativeCt.TripleOf ℚ :=
  a[p.1.val * 3 + p.2.1.val]!
private def branchSamples (f : Bool → QField) := (samples (f true), samples (f false))
private def readBranches (rows : Samples × Samples) (s : Bool) : QField :=
  readSamples (if s then rows.1 else rows.2)

local macro "tabulate% " f:term : term => `(readBranches (eval% branchSamples $f))

private def midRows : Bool → QField := tabulate% midpointQ
private def currentRows : Bool → QField :=
  tabulate% (fun s ↦ gatherQ (NativeCt.curlT wraps (midRows s)))
private def magneticRows : Bool → QField :=
  tabulate% (fun s ↦ gatherQ (scatterQ (faceAverage (midRows s))))
private def electricRows : Bool → QField :=
  tabulate% (fun s ↦ scatterQ fun p ↦ crossQ (coefficientQ p) (currentRows s p) (magneticRows s p))

private theorem checked_mid_rows : ∀ s, midpointQ s = midRows s := by decide +kernel
private theorem checked_current_rows :
    ∀ s, gatherQ (NativeCt.curlT wraps (midRows s)) = currentRows s := by decide +kernel
private theorem checked_magnetic_rows :
    ∀ s, gatherQ (scatterQ (faceAverage (midRows s))) = magneticRows s := by decide +kernel
private theorem checked_electric_rows :
    ∀ s, (scatterQ fun p ↦ crossQ (coefficientQ p) (currentRows s p) (magneticRows s p)) =
      electricRows s := by decide +kernel

private theorem emf_rows (s : Bool) : emfQ (midpointQ s) = electricRows s := by
  simp only [emfQ, checked_mid_rows, checked_current_rows, checked_magnetic_rows, checked_electric_rows]

private theorem same_before : beforeQ true = beforeQ false := by
  simp only [beforeQ, emf_rows]
  simp only [checked_mid_rows]
  decide +kernel

private theorem signed_work :
    4 * (∑ p, (emfQ (midpointQ true) p).1) = -2581552 / 6075 ∧
    4 * (∑ p, (emfQ (midpointQ false) p).1) = 17325008 / 6075 := by
  simp only [emf_rows]
  decide +kernel

/-- The proposed midpoint on each branch is a periodic curl plus the common guide. -/
noncomputable def stage (plus : Bool) : Density Site :=
  totalField grid guide (realize (potentialQ plus))

noncomputable def stageEMF (plus : Bool) : Density Site := electricField grid coefficient (stage plus)

noncomputable def startPrimitive : Density Site := realize (potentialQ true) + stageEMF true

noncomputable def endpointPrimitive (plus : Bool) : Density Site := realize (potentialQ plus) - stageEMF plus

/-- The full starting field, including all staggered face samples. -/
noncomputable def start : Density Site := totalField grid guide startPrimitive

noncomputable def endpoint (plus : Bool) : Density Site := totalField grid guide (endpointPrimitive plus)

/-- Flux through the x-cut at `i`, the y-cut at `j`, and the unique z-cut.
Each face has unit area. -/
noncomputable def cutFlux (b : Density Site) (i j : Fin 3) : Triple :=
  (∑ y, (b (i, y, 0)).1, ∑ x, (b (x, j, 0)).2.1,
    ∑ x, ∑ y, (b (x, y, 0)).2.2)

private theorem cutFlux_total (a : Density Site) (i j : Fin 3) :
    cutFlux (totalField grid guide a) i j = (3, 0, 0) := by
  simp [cutFlux, totalField, curl, grid, guide, constant, Field.ofComponents,
    Field.x, Field.y, Field.z, cartesian, Fin.sum_univ_succ]
  (repeat' apply And.intro) <;> ring

/-- All periodic cuts have the same fluxes at the shared start and at both endpoints. -/
theorem common_cut_flux (i j : Fin 3) :
    cutFlux start i j = (3, 0, 0) ∧ ∀ plus, cutFlux (endpoint plus) i j = (3, 0, 0) :=
  ⟨cutFlux_total startPrimitive i j, fun plus ↦ cutFlux_total (endpointPrimitive plus) i j⟩

private theorem realize_add (a b : QField) : realize (a + b) = realize a + realize b := by
  funext p
  simp [realize]

private theorem realize_guide : realize (fun _ ↦ (1, 0, 0)) = constant guide := by
  funext p
  simp [realize, constant, guide]

private theorem stage_realize (plus : Bool) : stage plus = realize (midpointQ plus) := by
  rw [stage, totalField, midpointQ, realize_add, realize_guide, realize_curl]

private theorem emf_realize (plus : Bool) : stageEMF plus = realize (emfQ (midpointQ plus)) := by
  rw [stageEMF, stage_realize, realize_emf]

private theorem before_realize (plus : Bool) :
    stage plus + curl grid (stageEMF plus) = realize (beforeQ plus) := by
  rw [beforeQ, realize_add, stage_realize, emf_realize, realize_curl]

/-- The inverse midpoint map agrees on every face, for both signs. -/
theorem start_eq (plus : Bool) : start = stage plus + curl grid (stageEMF plus) := by
  have hp : start = stage true + curl grid (stageEMF true) := by
    unfold start stage totalField startPrimitive
    rw [map_add]
    abel
  cases plus
  · exact hp.trans ((before_realize true).trans ((congrArg realize same_before).trans (before_realize false).symm))
  · exact hp

private theorem endpoint_eq (plus : Bool) : endpoint plus = stage plus - curl grid (stageEMF plus) := by
  unfold endpoint stage totalField endpointPrimitive
  rw [map_sub]
  abel

theorem stage_midpoint (plus : Bool) : midpoint start (endpoint plus) = stage plus := by
  rw [start_eq plus, endpoint_eq plus, NativeHallGuide.midpoint]
  module

/-- Each endpoint satisfies the full native Faraday equation with its own arithmetic midpoint. -/
theorem endpoint_faraday (plus : Bool) :
    endpoint plus - start =
      (-(2 : ℝ)) • curl grid (electricField grid coefficient (midpoint start (endpoint plus))) := by
  rw [stage_midpoint]
  change endpoint plus - start = (-2 : ℝ) • curl grid (stageEMF plus)
  rw [endpoint_eq plus, start_eq plus]
  module

private theorem stage_work (plus : Bool) :
    2 * 2 * wedge grid (stageEMF plus) (constant guide) =
      (if plus then -2581552 / 6075 else 17325008 / 6075) := by
  have h : 2 * 2 * wedge grid (stageEMF plus) (constant guide) =
      ((4 * ∑ p, (emfQ (midpointQ plus) p).1 : ℚ) : ℝ) := by
    rw [wedge_guide, emf_realize]
    norm_num [grid, Grid.volume, dot, guide, componentSums, Field.x, realize]
  rw [h]
  cases plus
  · rw [signed_work.2]
    norm_num
  · rw [signed_work.1]
    norm_num

/-- Both balances concern the actual native energy and fluctuation helicity. -/
theorem endpoint_balance (plus : Bool) :
    energy grid (endpoint plus) = energy grid start ∧
    helicity grid (endpointPrimitive plus) - helicity grid startPrimitive =
      (if plus then -2581552 / 6075 else 17325008 / 6075) := by
  have he : stageEMF plus = electricField grid coefficient (midpoint start (endpoint plus)) := by
    rw [stage_midpoint]
    rfl
  have hf := endpoint_faraday plus
  rw [← he] at hf
  obtain ⟨energy_eq, helicity_eq, _⟩ := accepted_hall_midpoint grid coefficient guide
    startPrimitive (endpointPrimitive plus) (stageEMF plus) 2 0
    (0 - 2 * wedge grid (stageEMF plus) (constant guide)) he hf rfl
  exact ⟨energy_eq, helicity_eq.trans (stage_work plus)⟩

/-- For the one initial total field on the fixed guide sector, the two exact
step-two endpoints have the same energy and opposite signed helicity increments. -/
theorem same_start_opposite_helicity :
    (∀ plus, endpoint plus - start = (-(2 : ℝ)) •
      curl grid (electricField grid coefficient (midpoint start (endpoint plus)))) ∧
    (∀ plus, energy grid (endpoint plus) = energy grid start) ∧
    endpoint true ≠ endpoint false ∧
    helicity grid (endpointPrimitive true) - helicity grid startPrimitive = -2581552 / 6075 ∧
    helicity grid (endpointPrimitive false) - helicity grid startPrimitive = 17325008 / 6075 ∧
    helicity grid (endpointPrimitive true) - helicity grid startPrimitive < 0 ∧
    0 < helicity grid (endpointPrimitive false) - helicity grid startPrimitive := by
  have hp := (endpoint_balance true).2
  have hm := (endpoint_balance false).2
  change helicity grid (endpointPrimitive true) - helicity grid startPrimitive = -2581552 / 6075 at hp
  change helicity grid (endpointPrimitive false) - helicity grid startPrimitive = 17325008 / 6075 at hm
  refine ⟨endpoint_faraday, fun plus ↦ (endpoint_balance plus).1, ?_, hp, hm, ?_, ?_⟩
  · intro h
    have hc : curl grid (endpointPrimitive true) = curl grid (endpointPrimitive false) :=
      add_right_cancel h
    rw [helicity_gauge_invariant grid _ _ hc, hm] at hp
    norm_num at hp
  · rw [hp]
    norm_num
  · rw [hm]
    norm_num

/-- info: 'Mhd.HallMidpointBranchWitness.same_start_opposite_helicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms same_start_opposite_helicity

end Mhd.HallMidpointBranchWitness
