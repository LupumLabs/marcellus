import Mhd.LocalHeat.DyadicGraphObstruction

/-! # Revalidating cached dyadic obstructions after material edits

A modular annihilator determines a material-dependent weighted row. Given a complete
edit set, comparing the edited coefficients suffices to establish equality of the row.
A checked change by a potential difference preserves the annihilator equations
with an updated potential. Pairing the difference with the source updates detection.
-/

namespace Mhd.DyadicObstructionReuse

open DyadicGraphObstruction LocalHeatAdjoint Matrix MidpointGridObstruction

variable {V E : Type*} {G G' : Graph V E}

private theorem incidence_eq_of_endpoints (R : Type*) [Ring R]
    (sameTail : G'.tail = G.tail) (sameHead : G'.head = G.head) :
    incidence G' R = incidence G R := by
  classical
  ext v e
  rw [incidence_apply, incidence_apply, sameHead, sameTail]

variable [Fintype E] {r r' : E → ℤ} {m : ℕ}

/-- Revalidate a cached row by comparing weighted coefficients on a complete material edit set.
The cached circulation and potential supply the two equations for the new material. -/
def revalidateUnchangedRow (a : Annihilator G r m)
    (sameTail : G'.tail = G.tail) (sameHead : G'.head = G.head)
    (material : ∀ e, (r' e : ℝ) = G'.resistance e) (edited : Finset E)
    (complete : ∀ e ∉ edited, r' e = r e)
    (checked : ∀ e ∈ edited, (r' e : ZMod m) * a.current e = a.coefficient e) :
    { a' : Annihilator G' r' m // a'.coefficient = a.coefficient } := by
  classical
  have weighted (e : E) : (r' e : ZMod m) * a.current e = a.coefficient e := by
    by_cases he : e ∈ edited
    · exact checked e he
    · rw [complete e he]
      rfl
  refine ⟨{
    odd := a.odd
    three_le := a.three_le
    resistance_eq := material
    current := a.current
    potential := a.potential
    conserved := by
      rw [incidence_eq_of_endpoints _ sameTail sameHead]
      exact a.conserved
    drop := fun e ↦ by
      rw [weighted e, sameHead, sameTail]
      exact a.drop e }, funext weighted⟩

/-- For any fixed signed source, identical weighted rows give identical detection. -/
theorem detection_eq_of_coefficient_eq {a : Annihilator G r m} {a' : Annihilator G' r' m}
    (sameRow : a'.coefficient = a.coefficient) (j : E → ℤ) :
    a'.detection j = a.detection j := by
  simp only [Annihilator.detection, sameRow]

/-- A checked potential difference preserves annihilation with the updated potential. -/
def revalidateGradientChange (a : Annihilator G r m)
    (sameTail : G'.tail = G.tail) (sameHead : G'.head = G.head)
    (material : ∀ e, (r' e : ℝ) = G'.resistance e) (δ : V → ZMod m)
    (checked : ∀ e, (r' e : ZMod m) * a.current e =
      a.coefficient e + (δ (G.head e) - δ (G.tail e))) :
    Annihilator G' r' m where
  odd := a.odd
  three_le := a.three_le
  resistance_eq := material
  current := a.current
  potential := a.potential + δ
  conserved := by
    rw [incidence_eq_of_endpoints _ sameTail sameHead]
    exact a.conserved
  drop e := by
    rw [checked e, sameHead, sameTail, Pi.add_apply, Pi.add_apply]
    have oldDrop : a.coefficient e = a.potential (G.head e) - a.potential (G.tail e) := a.drop e
    rw [oldDrop]
    abel

/-- After a gradient change the signed source must be paired with the change as well. -/
theorem gradient_change_detection (a : Annihilator G r m)
    (sameTail : G'.tail = G.tail) (sameHead : G'.head = G.head)
    (material : ∀ e, (r' e : ℝ) = G'.resistance e) (δ : V → ZMod m)
    (checked : ∀ e, (r' e : ZMod m) * a.current e =
      a.coefficient e + (δ (G.head e) - δ (G.tail e))) (j : E → ℤ) :
    (revalidateGradientChange a sameTail sameHead material δ checked).detection j =
      a.detection j + ∑ e, (δ (G.head e) - δ (G.tail e)) * (j e : ZMod m) := by
  unfold Annihilator.detection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change ((r' e : ZMod m) * a.current e) * (j e : ZMod m) = _
  rw [checked e, add_mul]

/-- An edge equation is automatic outside the current support and the edges incident to a
nonzero potential. The coverage premise comes from the admitted endpoints. -/
theorem drop_of_sparse_coverage {V E : Type*} {m : ℕ} (G : Graph V E) (r : E → ℤ)
    (y : E → ZMod m) (p : V → ZMod m) (checkedEdges : Finset E)
    (covers : ∀ e, y e ≠ 0 ∨ p (G.head e) ≠ 0 ∨ p (G.tail e) ≠ 0 → e ∈ checkedEdges)
    (checked : ∀ e ∈ checkedEdges, (r e : ZMod m) * y e = p (G.head e) - p (G.tail e)) :
    ∀ e, (r e : ZMod m) * y e = p (G.head e) - p (G.tail e) := by
  classical
  intro e
  by_cases he : e ∈ checkedEdges
  · exact checked e he
  · have hy : y e = 0 := not_ne_iff.mp fun hn ↦ he (covers e (Or.inl hn))
    have hh : p (G.head e) = 0 := not_ne_iff.mp fun hn ↦ he (covers e (Or.inr (Or.inl hn)))
    have ht : p (G.tail e) = 0 := not_ne_iff.mp fun hn ↦ he (covers e (Or.inr (Or.inr hn)))
    simp [hy, hh, ht]

namespace Triangle

/-- Edges are oriented `0 → 1 → 2 → 0`. -/
def graph (r : Fin 3 → ℤ) (positive : ∀ e, 0 < r e) : Graph (Fin 3) (Fin 3) where
  tail e := e
  head := ![1, 2, 0]
  resistance e := r e
  resistance_pos e := by exact_mod_cast positive e

def unitSource : Fin 3 → ℤ := ![1, 0, 0]

def sourceReal (e : Fin 3) : ℝ := unitSource e

def baseMaterial : Fin 3 → ℤ := ![1, 1, 1]
def rowPreservingMaterial : Fin 3 → ℤ := ![4, 1, 1]
def cutBreakingMaterial : Fin 3 → ℤ := ![1, 2, 1]
def gradientEditMaterial : Fin 3 → ℤ := ![3, 1, 2]

def baseGraph : Graph (Fin 3) (Fin 3) := graph baseMaterial (by decide)
def rowPreservingGraph : Graph (Fin 3) (Fin 3) := graph rowPreservingMaterial (by decide)
def cutBreakingGraph : Graph (Fin 3) (Fin 3) := graph cutBreakingMaterial (by decide)
def gradientEditGraph : Graph (Fin 3) (Fin 3) := graph gradientEditMaterial (by decide)

private theorem incidence_entries (r : Fin 3 → ℤ) (positive : ∀ e, 0 < r e)
    (R : Type*) [Ring R] (x : Fin 3 → R) :
    incidence (graph r positive) R *ᵥ x = ![x 2 - x 0, x 0 - x 1, x 1 - x 2] := by
  funext v
  fin_cases v <;> norm_num (config := { decide := true }) [incidence_apply, graph,
    mulVec, dotProduct, Fin.sum_univ_succ, cons_val_two]
  all_goals abel

private theorem constant_conserved (r : Fin 3 → ℤ) (positive : ∀ e, 0 < r e) {m : ℕ} (y : ZMod m) :
    incidence (graph r positive) (ZMod m) *ᵥ (fun _ ↦ y) = 0 := by
  rw [incidence_entries]
  funext e
  fin_cases e <;> exact sub_self y

private theorem divergence_zero_iff (r : Fin 3 → ℤ) (positive : ∀ e, 0 < r e) (x : Fin 3 → ℝ) :
    (graph r positive).divergence x = 0 ↔ x = fun _ ↦ x 0 := by
  change incidence (graph r positive) ℝ *ᵥ x = 0 ↔ x = fun _ ↦ x 0
  rw [incidence_entries]
  constructor
  · intro conserved
    have first : x 0 = x 1 := sub_eq_zero.mp (congrFun conserved 1)
    have second : x 1 = x 2 := sub_eq_zero.mp (congrFun conserved 2)
    funext e
    fin_cases e <;> simp [← first, ← second]
  · intro constant
    have first : x 0 - x 1 = 0 := sub_eq_zero.mpr (congrFun constant 1).symm
    have second : x 1 - x 2 = 0 :=
      sub_eq_zero.mpr ((congrFun constant 1).trans (congrFun constant 2).symm)
    have last : x 2 - x 0 = 0 := sub_eq_zero.mpr (congrFun constant 2)
    funext v
    fin_cases v
    · exact last
    · exact first
    · exact second

private theorem correction_cycle_coefficient {r : Fin 3 → ℤ} {positive : ∀ e, 0 < r e}
    {α : ℝ} (cycle_eq : ((r 0 : ℝ) + (r 1 : ℝ) + (r 2 : ℝ)) * α = (r 0 : ℝ))
    (c : Correction (graph r positive) ((graph r positive).divergence sourceReal)) :
    sourceReal - c.current = fun _ ↦ α := by
  let G := graph r positive
  let k := (sourceReal - c.current) 0
  have balanced : G.divergence (sourceReal - c.current) = 0 := by
    rw [c.corrected_divergence, sub_self]
  have circulation : sourceReal - c.current = fun _ ↦ k :=
    (divergence_zero_iff r positive _).1 balanced
  have current : c.current = fun e ↦ sourceReal e - k := by
    funext e
    have edge := congrFun circulation e
    change sourceReal e - c.current e = k at edge
    linarith only [edge]
  have cycle : G.divergence (fun _ ↦ 1) = 0 := (divergence_zero_iff r positive _).2 rfl
  have work : (∑ e, (r e : ℝ) * c.current e) = 0 := by
    change (∑ e, G.resistance e * G.gradient c.potential e) = 0
    simpa only [Graph.energyPair, mul_one] using G.cycle_orthogonal_gradient cycle c.potential
  rw [current, Fin.sum_univ_three] at work
  norm_num [sourceReal, unitSource, cons_val_two] at work
  have scaled : ((r 0 : ℝ) + (r 1 : ℝ) + (r 2 : ℝ)) * k = (r 0 : ℝ) := by
    linarith only [work]
  have h0 : 0 < (r 0 : ℝ) := by exact_mod_cast positive 0
  have h1 : 0 < (r 1 : ℝ) := by exact_mod_cast positive 1
  have h2 : 0 < (r 2 : ℝ) := by exact_mod_cast positive 2
  have total_pos : 0 < (r 0 : ℝ) + (r 1 : ℝ) + (r 2 : ℝ) := by positivity
  have shift_eq := mul_left_cancel₀ total_pos.ne' (scaled.trans cycle_eq.symm)
  simpa only [shift_eq] using circulation

/-- A zero-gap witness on a common grid for the triangle's unit source. -/
def ZeroGapOnGrid (G : Graph (Fin 3) (Fin 3)) (q : ℤ) : Prop :=
  ∃ w : Witness G (G.divergence sourceReal),
    OnCurrentGrid q w.flow ∧ OnCurrentGrid q w.gradient ∧ w.gapSq = 0

private theorem zero_gap_on_grid_of_cycle_coefficient {r : Fin 3 → ℤ} {positive : ∀ e, 0 < r e}
    {q : ℤ} (q_pos : 0 < q) (z : ℤ)
    (cycle_eq : ((r 0 : ℝ) + (r 1 : ℝ) + (r 2 : ℝ)) * ((z : ℝ) / (q : ℝ)) = (r 0 : ℝ)) :
    ZeroGapOnGrid (graph r positive) q := by
  rw [ZeroGapOnGrid, zero_gap_iff_exact_on_grid]
  let c := (graph r positive).correctionOfFeasible (x := sourceReal) rfl
  refine ⟨c, q_pos, fun e ↦ q * unitSource e - z, ?_⟩
  intro e
  have edge := congrFun (correction_cycle_coefficient cycle_eq c) e
  change sourceReal e - c.current e = (z : ℝ) / (q : ℝ) at edge
  have current : c.current e = sourceReal e - (z : ℝ) / (q : ℝ) := by linarith only [edge]
  have q_ne : (q : ℝ) ≠ 0 := by exact_mod_cast q_pos.ne'
  rw [current, mul_sub, mul_comm (q : ℝ) ((z : ℝ) / (q : ℝ)), div_mul_cancel₀ _ q_ne]
  simp [sourceReal]

def baseNine : Annihilator baseGraph baseMaterial 9 where
  odd := ⟨4, by decide⟩
  three_le := by decide
  resistance_eq _ := rfl
  current _ := 3
  potential := ![0, 3, 6]
  conserved := constant_conserved baseMaterial _ 3
  drop := by decide

def rowPreservingNine :
    { a : Annihilator rowPreservingGraph rowPreservingMaterial 9 //
      a.coefficient = baseNine.coefficient } :=
  revalidateUnchangedRow baseNine rfl rfl (fun _ ↦ rfl) {0} (by decide) (by decide)

/-- Changing the first resistance from `1` to `4` changes its residue and preserves
the weighted row, its detection, and the obstruction on every dyadic refinement. -/
theorem composite_edit_preserves_row_and_obstruction :
    rowPreservingMaterial 0 ≠ baseMaterial 0 ∧
    (rowPreservingMaterial 0 : ZMod 9) ≠ (baseMaterial 0 : ZMod 9) ∧
    rowPreservingNine.val.coefficient = baseNine.coefficient ∧
    baseNine.detection unitSource = 3 ∧ rowPreservingNine.val.detection unitSource = 3 ∧
    ∀ n, ¬ ZeroGapOnGrid rowPreservingGraph ((2 : ℤ) ^ n) := by
  have oldDetection : baseNine.detection unitSource = 3 := by decide
  have newDetection := (detection_eq_of_coefficient_eq rowPreservingNine.property unitSource).trans
    oldDetection
  have detects : rowPreservingNine.val.detection unitSource ≠ 0 := by
    rw [newDetection]
    decide
  exact ⟨by decide, by decide, rowPreservingNine.property, oldDetection, newDetection,
    rowPreservingNine.val.no_zero_gap unitSource detects⟩

private theorem cut_breaking_edit_has_no_potential :
    ¬ ∃ p : Fin 3 → ZMod 9, ∀ e,
      (cutBreakingMaterial e : ZMod 9) * baseNine.current e =
        p (cutBreakingGraph.head e) - p (cutBreakingGraph.tail e) := by
  rintro ⟨p, drop⟩
  have cycle : (∑ e, (cutBreakingMaterial e : ZMod 9) * baseNine.current e) = 0 := by
    simp only [drop, Fin.sum_univ_three, cutBreakingGraph, graph,
      cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
    abel
  exact (by decide : (∑ e, (cutBreakingMaterial e : ZMod 9) * baseNine.current e) ≠ 0) cycle

/-- Changing the second resistance leaves the source-edge read and detection at `3`.
The edit breaks the cut equation for the old circulation. The exact cycle coefficient is `1/4`. -/
theorem stale_row_after_cut_breaking_edit :
    (∀ e, unitSource e ≠ 0 → cutBreakingMaterial e = baseMaterial e) ∧
    baseNine.detection unitSource = 3 ∧
    (∑ e, (cutBreakingMaterial e : ZMod 9) * baseNine.current e * (unitSource e : ZMod 9)) = 3 ∧
    (cutBreakingMaterial 1 : ZMod 9) * baseNine.current 1 ≠ baseNine.coefficient 1 ∧
    (¬ ∃ p : Fin 3 → ZMod 9, ∀ e,
      (cutBreakingMaterial e : ZMod 9) * baseNine.current e =
        p (cutBreakingGraph.head e) - p (cutBreakingGraph.tail e)) ∧
    (∀ c : Correction cutBreakingGraph (cutBreakingGraph.divergence sourceReal),
      sourceReal - c.current = fun _ ↦ (1 / 4 : ℝ)) ∧
    ZeroGapOnGrid cutBreakingGraph ((2 : ℤ) ^ 2) := by
  refine ⟨by decide, by decide, by decide, by decide, cut_breaking_edit_has_no_potential,
    fun c ↦ ?_, ?_⟩
  · exact correction_cycle_coefficient (by norm_num [cutBreakingMaterial, cons_val_two]) c
  · exact zero_gap_on_grid_of_cycle_coefficient (by decide) 1
      (by norm_num [cutBreakingMaterial, cons_val_two])

def baseThree : Annihilator baseGraph baseMaterial 3 where
  odd := ⟨1, by decide⟩
  three_le := by decide
  resistance_eq _ := rfl
  current _ := 1
  potential := ![0, 1, 2]
  conserved := constant_conserved baseMaterial _ 1
  drop := by decide

def gradientEditedThree : Annihilator gradientEditGraph gradientEditMaterial 3 :=
  revalidateGradientChange baseThree rfl rfl (fun _ ↦ rfl) ![0, 2, 2] (by decide)

/-- The new modulus-three cut annihilates with the same circulation. Its detection drops
from `1` to `0`, and the edited graph has exact cycle coefficient `1/2`. -/
theorem gradient_edit_keeps_annihilation_but_loses_detection :
    baseThree.detection unitSource = 1 ∧ gradientEditedThree.detection unitSource = 0 ∧
    gradientEditedThree.coefficient ≠ baseThree.coefficient ∧
    (∀ c : Correction gradientEditGraph (gradientEditGraph.divergence sourceReal),
      sourceReal - c.current = fun _ ↦ (1 / 2 : ℝ)) ∧
    ZeroGapOnGrid gradientEditGraph ((2 : ℤ) ^ 1) := by
  have oldDetection : baseThree.detection unitSource = 1 := by decide
  have newDetection : gradientEditedThree.detection unitSource = 0 := by decide
  refine ⟨oldDetection, newDetection, ?_, fun c ↦ ?_, ?_⟩
  · intro same
    have sameDetection := detection_eq_of_coefficient_eq same unitSource
    rw [oldDetection, newDetection] at sameDetection
    exact (by decide : (0 : ZMod 3) ≠ 1) sameDetection
  · exact correction_cycle_coefficient (by norm_num [gradientEditMaterial, cons_val_two]) c
  · exact zero_gap_on_grid_of_cycle_coefficient (by decide) 1
      (by norm_num [gradientEditMaterial, cons_val_two])

end Triangle

namespace SparseCoverageControl

private def graph : Graph (Fin 4) (Fin 4) where
  tail := ![0, 1, 2, 0]
  head := ![1, 2, 0, 3]
  resistance _ := 3
  resistance_pos _ := by norm_num

private def resistance (_ : Fin 4) : ℤ := 3
private def current : Fin 4 → ZMod 9 := ![1, 1, 1, 0]
private def potential : Fin 4 → ZMod 9 := ![0, 3, 6, 0]
private def boundaryPotential : Fin 4 → ZMod 9 := ![0, 3, 6, 1]
private def supported : Finset (Fin 4) := {0, 1, 2}

theorem zero_endpoints_allow_omission :
    ∀ e, (resistance e : ZMod 9) * current e = potential (graph.head e) - potential (graph.tail e) := by
  exact drop_of_sparse_coverage graph resistance current potential supported (by decide) (by decide)

/-- Scanning the current support can miss a nonzero potential jump. -/
theorem omitted_boundary_equation_fails :
    (∀ e ∉ supported, current e = 0) ∧
    (∀ e ∈ supported, (resistance e : ZMod 9) * current e =
      boundaryPotential (graph.head e) - boundaryPotential (graph.tail e)) ∧
    (resistance 3 : ZMod 9) * current 3 ≠
      boundaryPotential (graph.head 3) - boundaryPotential (graph.tail 3) := by
  decide

end SparseCoverageControl

/-- info: 'Mhd.DyadicObstructionReuse.revalidateUnchangedRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms revalidateUnchangedRow

/-- info: 'Mhd.DyadicObstructionReuse.detection_eq_of_coefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms detection_eq_of_coefficient_eq

/-- info: 'Mhd.DyadicObstructionReuse.revalidateGradientChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms revalidateGradientChange

/-- info: 'Mhd.DyadicObstructionReuse.gradient_change_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gradient_change_detection

/-- info: 'Mhd.DyadicObstructionReuse.drop_of_sparse_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms drop_of_sparse_coverage

/-- info: 'Mhd.DyadicObstructionReuse.Triangle.composite_edit_preserves_row_and_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Triangle.composite_edit_preserves_row_and_obstruction

/-- info: 'Mhd.DyadicObstructionReuse.Triangle.stale_row_after_cut_breaking_edit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Triangle.stale_row_after_cut_breaking_edit

/-- info: 'Mhd.DyadicObstructionReuse.Triangle.gradient_edit_keeps_annihilation_but_loses_detection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Triangle.gradient_edit_keeps_annihilation_but_loses_detection

/-- info: 'Mhd.DyadicObstructionReuse.SparseCoverageControl.zero_endpoints_allow_omission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SparseCoverageControl.zero_endpoints_allow_omission

/-- info: 'Mhd.DyadicObstructionReuse.SparseCoverageControl.omitted_boundary_equation_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SparseCoverageControl.omitted_boundary_equation_fails

end Mhd.DyadicObstructionReuse
