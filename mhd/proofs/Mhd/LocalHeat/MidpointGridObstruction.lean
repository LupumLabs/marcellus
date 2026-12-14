import Mhd.LocalHeat.LocalHeatProjection
import Mhd.LocalHeat.MidpointSharedGrid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Exact corrections on dyadic current grids

A midpoint witness of zero gap supplies a feasible gradient current. For an oriented
cycle, the gradient condition then fixes the constant circulation removed from the
frozen current. Integer divisibility characterizes when the exact correction lies on
a common current grid. Odd-modulus annihilators certify impossibility across dyadic
refinements, and the modulus-nine example separates prime from prime-power tests.
-/

namespace Mhd.MidpointGridObstruction

open LocalHeatAdjoint Matrix

/-- A positive common denominator for all represented current words. -/
def OnCurrentGrid {Edge : Type*} (q : ℤ) (x : Edge → ℝ) : Prop :=
  0 < q ∧ ∃ z : Edge → ℤ, ∀ e, (q : ℝ) * x e = z e

theorem nonpositive_denominator_not_on_grid {Edge : Type*} {q : ℤ} (nonpositive : q ≤ 0)
    (x : Edge → ℝ) : ¬ OnCurrentGrid q x := fun grid ↦ not_lt_of_ge nonpositive grid.1

theorem invalid_denominator_regression {Edge : Type*} (x : Edge → ℝ) :
    ¬ OnCurrentGrid 0 x ∧ ¬ OnCurrentGrid (-1) x :=
  ⟨nonpositive_denominator_not_on_grid le_rfl x, nonpositive_denominator_not_on_grid (by decide) x⟩

/-- The common current-word grid gives the shared-gradient relation on the parallel pair. -/
theorem parallel_pair_grid_iff {q : ℤ} (positive : 0 < q) (s : ℝ) :
    OnCurrentGrid q ![s, MidpointSharedGrid.conductance q * s] ↔
      MidpointSharedGrid.OnSharedGrid q s := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  constructor
  · rintro ⟨_, z, hz⟩
    exact ⟨z 0, z 1, (eq_div_iff hq).2 ((mul_comm _ _).trans (hz 0)),
      (eq_div_iff hq).2 ((mul_comm _ _).trans (hz 1))⟩
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨positive, ![a, b], ?_⟩
    intro e
    fin_cases e
    · exact (mul_comm _ _).trans ((eq_div_iff hq).1 ha)
    · exact (mul_comm _ _).trans ((eq_div_iff hq).1 hb)

theorem parallel_pair_no_zero_gap {q : ℤ} {f₁ f₂ s : ℝ} (hq : 2 ≤ q)
    (feasible : f₁ + f₂ = 1)
    (grid : OnCurrentGrid q ![s, MidpointSharedGrid.conductance q * s]) :
    0 < MidpointSharedGrid.gap (MidpointSharedGrid.conductance q) f₁ f₂ s := by
  have positive := (MidpointSharedGrid.conductance_range hq).1
  exact (div_pos (pow_pos positive 2) (add_pos zero_lt_one positive)).trans_le
    (MidpointSharedGrid.shared_grid_gap_lower_bound hq feasible
      ((parallel_pair_grid_iff (by omega) s).1 grid))

/-- A zero-gap witness exists exactly when the exact correction has common-grid words. -/
theorem zero_gap_iff_exact_on_grid {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (G : Graph Vertex Edge) (b : Vertex → ℝ) (q : ℤ) :
    (∃ w : Witness G b, OnCurrentGrid q w.flow ∧ OnCurrentGrid q w.gradient ∧ w.gapSq = 0) ↔
      ∃ c : Correction G b, OnCurrentGrid q c.current := by
  constructor
  · rintro ⟨w, _, grid, zero⟩
    have same : w.flow = w.gradient := sub_eq_zero.mp ((G.energy_eq_zero_iff _).1 zero)
    have feasible : G.divergence w.gradient = b := by rw [← same, w.feasible]
    exact ⟨⟨w.potential, feasible⟩, grid⟩
  · rintro ⟨c, grid⟩
    refine ⟨⟨c.current, c.potential, c.feasible⟩, grid, grid, ?_⟩
    change G.energy (c.current - c.current) = 0
    rw [sub_self, G.energy_eq_zero_iff]

/-- For a square system with nonzero determinant, the adjugate detects membership in its integer image. -/
theorem integer_image_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (nonzero : A.det ≠ 0) (b : ι → ℤ) :
    (∃ z : ι → ℤ, A *ᵥ z = b) ↔ ∀ i, A.det ∣ (A.adjugate *ᵥ b) i := by
  constructor
  · rintro ⟨z, rfl⟩ i
    refine ⟨z i, ?_⟩
    rw [mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec]
    rfl
  · intro divisible
    choose z hz using divisible
    have equality : A.adjugate *ᵥ b = A.det • z := funext hz
    have lifted := congrArg (fun u ↦ A *ᵥ u) equality
    change A *ᵥ (A.adjugate *ᵥ b) = A *ᵥ (A.det • z) at lifted
    rw [mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul] at lifted
    refine ⟨z, funext fun i ↦ ?_⟩
    have hi : A.det * b i = A.det * (A *ᵥ z) i := congrFun lifted i
    exact (mul_left_cancel₀ nonzero hi).symm

private theorem modular_annihilator {R Row Col : Type*} [CommRing R] [Fintype Row] [Fintype Col]
    (twoUnit : IsUnit (2 : R)) (A : Matrix Row Col R) (w b : Row → R)
    (annihilates : w ᵥ* A = 0) (separates : w ⬝ᵥ b ≠ 0) (n : ℕ) (x : Col → R) :
    A *ᵥ x ≠ (2 : R)^n • b := by
  intro equality
  have vanishes : w ⬝ᵥ ((2 : R)^n • b) = 0 := by
    rw [← equality, dotProduct_mulVec, annihilates, zero_dotProduct]
  rw [dotProduct_smul] at vanishes
  change (2 : R)^n * (w ⬝ᵥ b) = 0 at vanishes
  exact separates ((twoUnit.pow n).mul_right_inj.mp (by simpa using vanishes))

/-- An annihilator modulo any odd modulus excludes all dyadic integer right-hand sides. -/
theorem dyadic_image_obstruction {Row Col : Type*} [Fintype Row] [Fintype Col]
    {m : ℕ} (odd : Odd m) (A : Matrix Row Col ℤ) (b : Row → ℤ) (w : Row → ZMod m)
    (annihilates : w ᵥ* A.map (Int.castRingHom (ZMod m)) = 0)
    (separates : w ⬝ᵥ (fun i ↦ (b i : ZMod m)) ≠ 0) (n : ℕ) :
    ¬ ∃ z : Col → ℤ, A *ᵥ z = (2 : ℤ)^n • b := by
  rintro ⟨z, solve⟩
  let cast := Int.castRingHom (ZMod m)
  have reduced : A.map cast *ᵥ (cast ∘ z) = (2 : ZMod m)^n • (cast ∘ b) := by
    funext i
    rw [← cast.map_mulVec, congrFun solve i]
    simp [cast, Function.comp_def, Pi.smul_apply, smul_eq_mul]
  have unit : IsUnit (2 : ZMod m) :=
    ZMod.isUnit_prime_of_not_dvd Nat.prime_two odd.not_two_dvd_nat
  exact modular_annihilator unit _ w _ annihilates separates n _ reduced

private theorem dyadic_scalar_obstruction {m : ℕ} (odd : Odd m) {a b : ℤ}
    (kills : (a : ZMod m) = 0) (detects : (b : ZMod m) ≠ 0) (n : ℕ) (z : ℤ) :
    a * z ≠ (2 : ℤ)^n * b := by
  intro solve
  let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ a
  have annihilates : (1 : Fin 1 → ZMod m) ᵥ* A.map (Int.castRingHom (ZMod m)) = 0 := by
    funext i
    simp [A, vecMul, dotProduct, kills]
  have separates : (1 : Fin 1 → ZMod m) ⬝ᵥ (fun _ ↦ (b : ZMod m)) ≠ 0 := by
    simpa [dotProduct, Fin.sum_univ_one] using detects
  apply dyadic_image_obstruction odd A (fun _ ↦ b) _ annihilates separates n
  refine ⟨fun _ ↦ z, ?_⟩
  funext i
  simpa [A, mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] using solve

/-- `9 z = 3 · 2^n` has no integer solution, as the modulus-nine row detects. -/
theorem modulus_nine_obstruction (n : ℕ) (z : ℤ) : 9 * z ≠ (2 : ℤ)^n * 3 :=
  dyadic_scalar_obstruction (m := 9) ⟨4, by decide⟩ (by decide) (by decide) n z

/-- Each prime modulus admits a solution of the same row at every refinement. -/
theorem prime_moduli_admit_solution {p : ℕ} (prime : p.Prime) (n : ℕ) :
    ∃ z : ZMod p, 9 * z = (2 : ZMod p)^n * 3 := by
  by_cases hp : p = 3
  · subst p
    exact ⟨0, by rw [show (3 : ZMod 3) = 0 by decide, mul_zero, mul_zero]⟩
  · have coprime : Nat.Coprime 9 p := by
      rw [Nat.coprime_comm, prime.coprime_iff_not_dvd]
      intro divides
      apply hp
      exact Nat.prime_eq_prime_of_dvd_pow prime Nat.prime_three (show p ∣ 3 ^ 2 from divides)
    have unit : IsUnit (9 : ZMod p) := (ZMod.isUnit_iff_coprime 9 p).2 coprime
    obtain ⟨u, hu⟩ := unit
    refine ⟨(↑u⁻¹ : ZMod p) * ((2 : ZMod p)^n * 3), ?_⟩
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

namespace FourCycle

/-- Edges are oriented `0 → 1 → 2 → 3 → 0`. -/
def graph (r : Fin 4 → ℤ) (positive : ∀ e, 0 < r e) : Graph (Fin 4) (Fin 4) where
  tail e := e
  head := ![1, 2, 3, 0]
  resistance e := r e
  resistance_pos e := by exact_mod_cast positive e

theorem divergence_entries (r : Fin 4 → ℤ) (positive : ∀ e, 0 < r e) (x : Fin 4 → ℝ) :
    (graph r positive).divergence x = ![x 3 - x 0, x 0 - x 1, x 1 - x 2, x 2 - x 3] := by
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  funext v
  fin_cases v <;> norm_num (config := { decide := true }) [Graph.divergence, Graph.incidence, graph,
    mulVec, dotProduct, Fin.sum_univ_succ, cons_val_two, e3]
  all_goals ring

private theorem divergence_zero_iff (r : Fin 4 → ℤ) (positive : ∀ e, 0 < r e) (x : Fin 4 → ℝ) :
    (graph r positive).divergence x = 0 ↔ ∃ k : ℝ, x = fun _ ↦ k := by
  constructor
  · intro conserved
    rw [divergence_entries] at conserved
    have h01 : x 0 = x 1 := sub_eq_zero.mp (congrFun conserved 1)
    have h12 : x 1 = x 2 := sub_eq_zero.mp (congrFun conserved 2)
    have h23 : x 2 = x 3 := sub_eq_zero.mp (congrFun conserved 3)
    refine ⟨x 0, funext fun e ↦ ?_⟩
    fin_cases e <;> simp [← h01, ← h12, ← h23]
  · rintro ⟨k, rfl⟩
    rw [divergence_entries]
    funext v
    fin_cases v <;> change k - k = 0 <;> exact sub_self k

private theorem correction_shift {r : Fin 4 → ℤ} {positive : ∀ e, 0 < r e} (j : Fin 4 → ℝ)
    (c : Correction (graph r positive) ((graph r positive).divergence j)) :
    ∃ k : ℝ, c.current = (fun e ↦ j e - k) ∧
      (∑ e, (r e : ℝ)) * k = ∑ e, (r e : ℝ) * j e := by
  let G := graph r positive
  have balanced : G.divergence (j - c.current) = 0 := by
    rw [c.corrected_divergence, sub_self]
  obtain ⟨k, constant⟩ := (divergence_zero_iff r positive (j - c.current)).1 balanced
  have shift : c.current = (fun e ↦ j e - k) := by
    funext e
    have he : j e - c.current e = k := congrFun constant e
    linarith
  have cycle : G.divergence (fun _ ↦ 1) = 0 :=
    (divergence_zero_iff r positive _).2 ⟨1, rfl⟩
  have orthogonal : (∑ e, (r e : ℝ) * c.current e) = 0 := by
    change (∑ e, G.resistance e * G.gradient c.potential e) = 0
    simpa only [Graph.energyPair, mul_one] using
      G.cycle_orthogonal_gradient cycle c.potential
  rw [shift] at orthogonal
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at orthogonal
  exact ⟨k, shift, (sub_eq_zero.mp orthogonal).symm⟩

def total (r : Fin 4 → ℤ) : ℤ := ∑ e, r e

def weighted (r j : Fin 4 → ℤ) : ℤ := ∑ e, r e * j e

/-- In a cycle the exact correction lies on the grid precisely when its removed circulation does. -/
theorem exact_correction_grid_iff {r : Fin 4 → ℤ} {positive : ∀ e, 0 < r e}
    (j : Fin 4 → ℤ) (q : ℤ)
    (c : Correction (graph r positive) ((graph r positive).divergence (fun e ↦ (j e : ℝ)))) :
    OnCurrentGrid q c.current ↔ 0 < q ∧ total r ∣ q * weighted r j := by
  obtain ⟨k, shift, work⟩ := correction_shift (fun e ↦ (j e : ℝ)) c
  have summed : (total r : ℝ) * k = (weighted r j : ℝ) := by
    simpa only [total, weighted, Int.cast_sum, Int.cast_mul] using work
  have scaledWork : (total r : ℝ) * ((q : ℝ) * k) = (q : ℝ) * (weighted r j : ℝ) := by
    rw [mul_left_comm, summed]
  constructor
  · rintro ⟨qPositive, z, words⟩
    refine ⟨qPositive, q * j 0 - z 0, ?_⟩
    have h : (q : ℝ) * ((j 0 : ℝ) - k) = (z 0 : ℝ) := by simpa only [shift] using words 0
    have shiftWord : (q : ℝ) * k = (q : ℝ) * (j 0 : ℝ) - (z 0 : ℝ) := by
      rw [← h]
      ring
    rw [shiftWord] at scaledWork
    exact_mod_cast scaledWork.symm
  · rintro ⟨qPositive, z, hz⟩
    have lifted : (q : ℝ) * (weighted r j : ℝ) = (total r : ℝ) * (z : ℝ) := by
      exact_mod_cast hz
    have rsum_pos : 0 < (total r : ℝ) := by
      simp only [total, Int.cast_sum]
      exact Finset.sum_pos (fun e _ ↦ by exact_mod_cast positive e) Finset.univ_nonempty
    have shiftWord := mul_left_cancel₀ rsum_pos.ne' (scaledWork.trans lifted)
    refine ⟨qPositive, fun e ↦ q * j e - z, ?_⟩
    intro e
    simp only [shift, Int.cast_sub, Int.cast_mul, mul_sub, shiftWord]

/-- Exact dyadic refinements require the same divisibility as any other common denominator. -/
theorem zero_gap_on_grid_iff {r : Fin 4 → ℤ} (positive : ∀ e, 0 < r e) (j : Fin 4 → ℤ) (q : ℤ) :
    (∃ w : Witness (graph r positive) ((graph r positive).divergence (fun e ↦ (j e : ℝ))),
      OnCurrentGrid q w.flow ∧ OnCurrentGrid q w.gradient ∧ w.gapSq = 0) ↔
      0 < q ∧ total r ∣ q * weighted r j := by
  rw [zero_gap_iff_exact_on_grid]
  constructor
  · rintro ⟨c, grid⟩
    exact (exact_correction_grid_iff j q c).1 grid
  · intro divides
    let c := (graph r positive).correctionOfFeasible (x := fun e ↦ (j e : ℝ)) rfl
    exact ⟨c, (exact_correction_grid_iff j q c).2 divides⟩

def inputCurrent : Fin 4 → ℤ := ![1, 0, 0, 0]

def firstResistance : Fin 4 → ℤ := ![5, 1, 1, 13]

def secondResistance : Fin 4 → ℤ := ![1, 5, 1, 13]

def firstGraph : Graph (Fin 4) (Fin 4) := graph firstResistance (by decide)

def secondGraph : Graph (Fin 4) (Fin 4) := graph secondResistance (by decide)

/-- Moving resistance `5` to the next edge changes the exact grid requirement from `4` to `20`. -/
theorem reordered_cycle_grid_requirements (q : ℤ) :
    ((∃ w : Witness firstGraph (firstGraph.divergence (fun e ↦ (inputCurrent e : ℝ))),
      OnCurrentGrid q w.flow ∧ OnCurrentGrid q w.gradient ∧ w.gapSq = 0) ↔ 0 < q ∧ 4 ∣ q) ∧
    ((∃ w : Witness secondGraph (secondGraph.divergence (fun e ↦ (inputCurrent e : ℝ))),
      OnCurrentGrid q w.flow ∧ OnCurrentGrid q w.gradient ∧ w.gapSq = 0) ↔ 0 < q ∧ 20 ∣ q) := by
  unfold firstGraph secondGraph
  simp only [zero_gap_on_grid_iff]
  have firstTotal : total firstResistance = 20 := by decide
  have secondTotal : total secondResistance = 20 := by decide
  have firstWeighted : weighted firstResistance inputCurrent = 5 := by decide
  have secondWeighted : weighted secondResistance inputCurrent = 1 := by decide
  rw [firstTotal, secondTotal, firstWeighted, secondWeighted, mul_one]
  refine ⟨?_, Iff.rfl⟩
  rw [show (20 : ℤ) = 5 * 4 by decide, mul_comm q 5, mul_dvd_mul_iff_left (by decide)]

/-- The first cycle has an exact zero-gap witness at quarter-unit resolution.
The second has no zero-gap witness at any dyadic resolution. -/
theorem reordered_cycle_dyadic_obstruction :
    (∃ w : Witness firstGraph (firstGraph.divergence (fun e ↦ (inputCurrent e : ℝ))),
      OnCurrentGrid 4 w.flow ∧ OnCurrentGrid 4 w.gradient ∧ w.gapSq = 0) ∧
    (∀ n : ℕ, ¬ ∃ w : Witness secondGraph (secondGraph.divergence (fun e ↦ (inputCurrent e : ℝ))),
      OnCurrentGrid ((2 : ℤ)^n) w.flow ∧ OnCurrentGrid ((2 : ℤ)^n) w.gradient ∧ w.gapSq = 0) := by
  refine ⟨(reordered_cycle_grid_requirements 4).1.2 ⟨by decide, dvd_rfl⟩, fun n existsWitness ↦ ?_⟩
  obtain ⟨_, z, hz⟩ := (reordered_cycle_grid_requirements ((2 : ℤ)^n)).2.1 existsWitness
  exact dyadic_scalar_obstruction (m := 5) ⟨2, by decide⟩ (a := 20) (b := 1)
    (by decide) (by decide) n z (by simpa only [mul_one] using hz.symm)

end FourCycle

/-- info: 'Mhd.MidpointGridObstruction.zero_gap_iff_exact_on_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_gap_iff_exact_on_grid

/-- info: 'Mhd.MidpointGridObstruction.integer_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_image_iff

/-- info: 'Mhd.MidpointGridObstruction.dyadic_image_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_image_obstruction

/-- info: 'Mhd.MidpointGridObstruction.modulus_nine_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modulus_nine_obstruction

/-- info: 'Mhd.MidpointGridObstruction.prime_moduli_admit_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_moduli_admit_solution

/-- info: 'Mhd.MidpointGridObstruction.FourCycle.reordered_cycle_dyadic_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourCycle.reordered_cycle_dyadic_obstruction

end Mhd.MidpointGridObstruction
