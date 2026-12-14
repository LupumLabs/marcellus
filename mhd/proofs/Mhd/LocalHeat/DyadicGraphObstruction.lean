import Mhd.LocalHeat.MidpointGridObstruction
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Graph certificates for dyadic current-grid obstructions

The modular current is conserved, and its resistance-weighted values are
oriented potential differences. Their signed product with an impressed current
can detect an obstruction on any odd modulus, including a prime power.
-/

namespace Mhd.DyadicGraphObstruction

open LocalHeatAdjoint Matrix MidpointGridObstruction

variable {Vertex Edge : Type*}

/-- The head-minus-tail incidence of the frozen graph over a coefficient ring. -/
noncomputable def incidence (G : Graph Vertex Edge) (R : Type*) [Ring R] : Matrix Vertex Edge R := by
  classical
  exact fun v e ↦ (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)

theorem incidence_apply (G : Graph Vertex Edge) (R : Type*) [Ring R] [DecidableEq Vertex]
    (v : Vertex) (e : Edge) :
    incidence G R v e = (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0) := by
  by_cases hh : G.head e = v <;> by_cases ht : G.tail e = v <;> simp [incidence, hh, ht]

theorem potential_drop (G : Graph Vertex Edge) (R : Type*) [CommRing R] [Fintype Vertex]
    (p : Vertex → R) (e : Edge) :
    ((incidence G R)ᵀ *ᵥ p) e = p (G.head e) - p (G.tail e) := by
  classical
  simp [mulVec, dotProduct, incidence, sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- A real potential with integral drops lifts to an integer potential.
Flooring commutes with each integral difference, including in disconnected graphs. -/
theorem integer_potential_of_drops (G : Graph Vertex Edge) (p : Vertex → ℝ) (d : Edge → ℤ)
    (drops : ∀ e, p (G.head e) - p (G.tail e) = (d e : ℝ)) :
    ∃ P : Vertex → ℤ, ∀ e, d e = P (G.head e) - P (G.tail e) := by
  refine ⟨fun v ↦ ⌊p v⌋, fun e ↦ ?_⟩
  have head : p (G.head e) = p (G.tail e) + (d e : ℝ) := by linarith only [drops e]
  change d e = ⌊p (G.head e)⌋ - ⌊p (G.tail e)⌋
  rw [head, Int.floor_add_intCast]
  abel

variable [Fintype Edge]

/-- Source-independent modular evidence for the exact integer material of a graph.
Positivity of the integer resistance follows from its equality with the graph resistance. -/
structure Annihilator (G : Graph Vertex Edge) (r : Edge → ℤ) (m : ℕ) where
  odd : Odd m
  three_le : 3 ≤ m
  resistance_eq : ∀ e, (r e : ℝ) = G.resistance e
  current : Edge → ZMod m
  potential : Vertex → ZMod m
  conserved : incidence G (ZMod m) *ᵥ current = 0
  drop : ∀ e, (r e : ZMod m) * current e = potential (G.head e) - potential (G.tail e)

variable {G : Graph Vertex Edge} {r : Edge → ℤ} {m : ℕ}

/-- The reusable coefficient of the signed source word on a single edge. -/
def Annihilator.coefficient (a : Annihilator G r m) (e : Edge) : ZMod m :=
  (r e : ZMod m) * a.current e

/-- The source-specific product in the very same residue ring as the checked equations. -/
def Annihilator.detection (a : Annihilator G r m) (j : Edge → ℤ) : ZMod m :=
  ∑ e, a.coefficient e * (j e : ZMod m)

private theorem cast_incidence_mulVec (G : Graph Vertex Edge) (R : Type*) [CommRing R]
    (z : Edge → ℤ) (v : Vertex) :
    (((incidence G ℤ *ᵥ z) v : ℤ) : R) = (incidence G R *ᵥ (fun e ↦ (z e : R))) v := by
  classical
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hh : G.head e = v <;> by_cases ht : G.tail e = v <;> simp [incidence, hh, ht]

variable [Fintype Vertex]

private theorem cycle_pair_drop (G : Graph Vertex Edge) (R : Type*) [CommRing R]
    (x : Edge → R) (cycle : incidence G R *ᵥ x = 0) (p : Vertex → R) :
    ∑ e, x e * (p (G.head e) - p (G.tail e)) = 0 := by
  calc
    _ = x ⬝ᵥ ((incidence G R)ᵀ *ᵥ p) := by simp only [dotProduct, potential_drop]
    _ = 0 := by rw [dotProduct_mulVec, vecMul_transpose, cycle, zero_dotProduct]

/-- Grid words for a feasible correction leave an integral circulation when subtracted
from the scaled impressed current. -/
private theorem scaled_circulation (j : Edge → ℤ) (q : ℤ)
    (c : Correction G (G.divergence (fun e ↦ (j e : ℝ)))) (z : Edge → ℤ)
    (words : ∀ e, (q : ℝ) * c.current e = z e) :
    incidence G ℤ *ᵥ (fun e ↦ q * j e - z e) = 0 := by
  have real_zero : incidence G ℝ *ᵥ (fun e ↦ ((q * j e - z e : ℤ) : ℝ)) = 0 := by
    calc
      _ = G.incidence *ᵥ ((q : ℝ) • ((fun e ↦ (j e : ℝ)) - c.current)) := by
        apply congrArg (G.incidence *ᵥ ·)
        funext e
        simp only [Int.cast_sub, Int.cast_mul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          mul_sub, words]
      _ = 0 := by
        rw [mulVec_smul]
        change (q : ℝ) • G.divergence ((fun e ↦ (j e : ℝ)) - c.current) = 0
        rw [c.corrected_divergence, sub_self, smul_zero]
  funext v
  have hz := (cast_incidence_mulVec G ℝ (fun e ↦ q * j e - z e) v).trans (congrFun real_zero v)
  exact_mod_cast (show (((incidence G ℤ *ᵥ (fun e ↦ q * j e - z e)) v : ℤ) : ℝ) = 0 from hz)

/-- Every admissible common denominator kills the signed detection product. -/
theorem Annihilator.grid_mul_detection_eq_zero (a : Annihilator G r m) (j : Edge → ℤ)
    (q : ℤ) (c : Correction G (G.divergence (fun e ↦ (j e : ℝ))))
    (grid : OnCurrentGrid q c.current) : (q : ZMod m) * a.detection j = 0 := by
  obtain ⟨_, z, words⟩ := grid
  let i : Edge → ℤ := fun e ↦ q * j e - z e
  have integral_cycle : incidence G ℤ *ᵥ i = 0 := scaled_circulation j q c z words
  have modular_cycle : incidence G (ZMod m) *ᵥ (fun e ↦ (i e : ZMod m)) = 0 := by
    funext v
    rw [← cast_incidence_mulVec, integral_cycle]
    simp
  have drops (e : Edge) :
      (q : ℝ) * c.potential (G.head e) - (q : ℝ) * c.potential (G.tail e) = (r e * z e : ℤ) := by
    have ohm : G.resistance e * c.current e = c.potential (G.head e) - c.potential (G.tail e) := by
      rw [← potential_drop G ℝ]
      change G.resistance e * (((G.incidenceᵀ *ᵥ c.potential) e) / G.resistance e) =
        (G.incidenceᵀ *ᵥ c.potential) e
      field_simp [(G.resistance_pos e).ne']
    rw [← mul_sub, ← ohm, Int.cast_mul, a.resistance_eq, ← words, mul_left_comm]
  obtain ⟨P, hP⟩ := integer_potential_of_drops G (fun v ↦ (q : ℝ) * c.potential v)
    (fun e ↦ r e * z e) drops
  have hPmod (e : Edge) : (r e : ZMod m) * (z e : ZMod m) =
      (P (G.head e) : ZMod m) - (P (G.tail e) : ZMod m) := by
    exact_mod_cast congrArg (fun t : ℤ ↦ (t : ZMod m)) (hP e)
  calc
    _ = (∑ e, a.current e * ((P (G.head e) : ZMod m) - (P (G.tail e) : ZMod m))) +
        ∑ e, (i e : ZMod m) * (a.potential (G.head e) - a.potential (G.tail e)) := by
      rw [Annihilator.detection, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rw [← hPmod, ← a.drop, Annihilator.coefficient]
      simp only [i, Int.cast_sub, Int.cast_mul]
      ring
    _ = 0 := by rw [cycle_pair_drop G _ _ a.conserved (fun v ↦ (P v : ZMod m)),
      cycle_pair_drop G _ _ modular_cycle a.potential, add_zero]

/-- Nonzero detection excludes the exact correction on every dyadic current grid. -/
theorem Annihilator.not_on_dyadic_grid (a : Annihilator G r m) (j : Edge → ℤ)
    (detects : a.detection j ≠ 0) (c : Correction G (G.divergence (fun e ↦ (j e : ℝ))))
    (k : ℕ) : ¬ OnCurrentGrid ((2 : ℤ) ^ k) c.current := by
  intro grid
  have zero := a.grid_mul_detection_eq_zero j _ c grid
  have two : IsUnit (2 : ZMod m) :=
    ZMod.isUnit_prime_of_not_dvd Nat.prime_two a.odd.not_two_dvd_nat
  apply detects
  apply (two.pow k).mul_right_inj.mp
  simpa using zero

/-- A detecting certificate rules out both on-grid currents in a zero-gap midpoint witness. -/
theorem Annihilator.no_zero_gap (a : Annihilator G r m) (j : Edge → ℤ)
    (detects : a.detection j ≠ 0) (k : ℕ) :
    ¬ ∃ w : Witness G (G.divergence (fun e ↦ (j e : ℝ))),
      OnCurrentGrid ((2 : ℤ) ^ k) w.flow ∧ OnCurrentGrid ((2 : ℤ) ^ k) w.gradient ∧
        w.gapSq = 0 := by
  rw [zero_gap_iff_exact_on_grid]
  rintro ⟨c, grid⟩
  exact a.not_on_dyadic_grid j detects c k grid

namespace ModulusNine

/-- The consistently oriented triangle with resistance three on all edges. -/
def graph : Graph (Fin 3) (Fin 3) where
  tail e := e
  head := ![1, 2, 0]
  resistance _ := 3
  resistance_pos _ := by norm_num

def resistance (_ : Fin 3) : ℤ := 3

def source : Fin 3 → ℤ := ![1, 0, 0]

/-- Constant current one has drops three and potentials zero, three, and six modulo nine. -/
def annihilator : Annihilator graph resistance 9 where
  odd := ⟨4, by decide⟩
  three_le := by decide
  resistance_eq _ := by norm_num [resistance, graph]
  current _ := 1
  potential := ![0, 3, 6]
  conserved := by
    funext v
    fin_cases v <;>
      norm_num (config := { decide := true }) [incidence, graph, mulVec, dotProduct,
        Fin.sum_univ_three, cons_val_two]
  drop e := by fin_cases e <;> decide

theorem detection_eq_three : annihilator.detection source = 3 := by decide

/-- The detection product three is a nonunit modulo nine. -/
theorem detection_nonunit : ¬ IsUnit (annihilator.detection source) := by
  rw [detection_eq_three]
  exact fun unit ↦ (by decide : ¬ Nat.Coprime 3 9) ((ZMod.isUnit_iff_coprime 3 9).1 unit)

/-- Reducing these same resistances modulo three kills every possible source product. -/
theorem mod_three_blind (a : Annihilator graph resistance 3) (j : Fin 3 → ℤ) :
    a.detection j = 0 := by
  simp [Annihilator.detection, Annihilator.coefficient, resistance, show (3 : ZMod 3) = 0 by decide]

theorem no_zero_gap (k : ℕ) :
    ¬ ∃ w : Witness graph (graph.divergence (fun e ↦ (source e : ℝ))),
      OnCurrentGrid ((2 : ℤ) ^ k) w.flow ∧ OnCurrentGrid ((2 : ℤ) ^ k) w.gradient ∧
        w.gapSq = 0 := by
  apply annihilator.no_zero_gap
  rw [detection_eq_three]
  decide

end ModulusNine

/-- info: 'Mhd.DyadicGraphObstruction.integer_potential_of_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_potential_of_drops

/-- info: 'Mhd.DyadicGraphObstruction.Annihilator.grid_mul_detection_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Annihilator.grid_mul_detection_eq_zero

/-- info: 'Mhd.DyadicGraphObstruction.Annihilator.not_on_dyadic_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Annihilator.not_on_dyadic_grid

/-- info: 'Mhd.DyadicGraphObstruction.Annihilator.no_zero_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Annihilator.no_zero_gap

/-- info: 'Mhd.DyadicGraphObstruction.ModulusNine.detection_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModulusNine.detection_eq_three

/-- info: 'Mhd.DyadicGraphObstruction.ModulusNine.detection_nonunit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModulusNine.detection_nonunit

/-- info: 'Mhd.DyadicGraphObstruction.ModulusNine.mod_three_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModulusNine.mod_three_blind

/-- info: 'Mhd.DyadicGraphObstruction.ModulusNine.no_zero_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ModulusNine.no_zero_gap

end Mhd.DyadicGraphObstruction
