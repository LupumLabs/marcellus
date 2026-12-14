import Navier.Semantics.FreeSurfaceWeightedSquareBand

/-! Finite kinetic heads and a rational 8/R bound for the viscous increment tail. -/

namespace Navier.Semantics.FreeSurfaceWeightedTemporalLattice

open Set Filter FreeSurfaceModeFamily FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace
open FreeSurfaceWeightedSquareBand
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def kineticWeight (i : Index) : ℝ := waveNumber (frequency i) / weight i ^ 2

theorem kineticWeight_nonnegative (i : Index) : 0 ≤ kineticWeight i := by
  have := waveNumber_pos (frequency i)
  unfold kineticWeight
  positivity

theorem radius_le_waveNumber (i : Index) : (radius i : ℝ) ≤ waveNumber (frequency i) := by
  have lower := radius_sq_le i
  rw [← waveNumber_sq] at lower
  nlinarith [waveNumber_pos (frequency i)]

theorem kineticWeight_le_radius (i : Index) : kineticWeight i ≤ 1 / (radius i : ℝ) ^ 3 := by
  have q := waveNumber_pos (frequency i)
  have r : 0 < (radius i : ℝ) := by exact_mod_cast radius_pos i
  have first : kineticWeight i ≤ 1 / waveNumber (frequency i) ^ 3 := by
    unfold kineticWeight weight
    rw [← waveNumber_sq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg (waveNumber (frequency i))]
  exact first.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ r.le (radius_le_waveNumber i) 3))

theorem shell_kinetic_le (n : ℕ) :
    ∑ i ∈ shell n, kineticWeight i ≤ 4 / (n + 1 : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _i ∈ shell n, 1 / (n + 1 : ℝ) ^ 3 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [(mem_shell n i).mp hi, Nat.cast_add, Nat.cast_one] using kineticWeight_le_radius i
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, shell_card]
      push_cast
      field_simp

theorem shell_kinetic_telescope (n : ℕ) (positive : 1 ≤ n) :
    ∑ i ∈ shell n, kineticWeight i ≤ 8 / (n : ℝ) - 8 / (n + 1 : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (shell_kinetic_le n).trans
  have identity : 8 / (n : ℝ) - 8 / (n + 1 : ℝ) =
      8 / ((n : ℝ) * (n + 1 : ℝ)) := by field_simp; ring
  rw [identity]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem finite_tail_le (R : ℕ) (positive : 1 ≤ R) (s : Finset Index)
    (outside : ∀ i ∈ s, i ∉ squareBand R) :
    ∑ i ∈ s, kineticWeight i ≤ 8 / (R : ℝ) := by
  classical
  have hR : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have above (i : Index) (inside : i ∈ s) : R < radius i := by
    have h := outside i inside
    rw [mem_squareBand] at h
    omega
  have maps (i : Index) (inside : i ∈ s) : radius i - 1 ∈ Finset.Ico R (s.sup radius) := by
    have lower := above i inside
    have upper := Finset.le_sup (f := radius) inside
    simp only [Finset.mem_Ico]
    omega
  calc
    _ = ∑ n ∈ Finset.Ico R (s.sup radius), ∑ i ∈ s with radius i - 1 = n, kineticWeight i :=
      (Finset.sum_fiberwise_of_maps_to maps kineticWeight).symm
    _ ≤ ∑ n ∈ Finset.Ico R (s.sup radius), ∑ i ∈ shell n, kineticWeight i := by
      apply Finset.sum_le_sum
      intro n _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have parts := Finset.mem_filter.mp hi
        have pos := radius_pos i
        exact (mem_shell n i).mpr (by omega)
      · intro i _ _
        exact kineticWeight_nonnegative i
    _ ≤ ∑ n ∈ Finset.Ico R (s.sup radius), (8 / (n : ℝ) - 8 / (n + 1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact shell_kinetic_telescope n (positive.trans (Finset.mem_Ico.mp hn).1)
    _ ≤ 8 / (R : ℝ) := by
      by_cases order : R ≤ s.sup radius
      · have telescope := Finset.sum_Ico_sub (fun n : ℕ => 8 / (n : ℝ)) order
        have identity : (∑ n ∈ Finset.Ico R (s.sup radius), (8 / (n : ℝ) - 8 / (n + 1 : ℝ))) =
            8 / (R : ℝ) - 8 / ((s.sup radius : ℕ) : ℝ) := by
          simpa only [Nat.cast_add, Nat.cast_one, ← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg telescope
        rw [identity]
        exact sub_le_self _ (by positivity)
      · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
        positivity

def headSquare (p : Point) (R : ℕ) : ℝ :=
  (2 / p.1.density) * ∑ i ∈ squareBand R, waveNumber (frequency i) ^ 3 / weight i ^ 2

def tailSquare (p : Point) (R : ℕ) : ℝ := 8 / (p.1.viscosity * (R : ℝ))

theorem headSquare_nonnegative (p : Point) (R : ℕ) : 0 ≤ headSquare p R := by
  have := p.2.density
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  have := waveNumber_pos (frequency i)
  positivity

theorem tailSquare_nonnegative (p : Point) (R : ℕ) : 0 ≤ tailSquare p R := by
  have := p.2.viscosity
  unfold tailSquare
  positivity

theorem head_mode_le_radius (i : Index) :
    waveNumber (frequency i) ^ 3 / weight i ^ 2 ≤ 1 / (radius i : ℝ) := by
  have q := waveNumber_pos (frequency i)
  have r : 0 < (radius i : ℝ) := by exact_mod_cast radius_pos i
  have first : waveNumber (frequency i) ^ 3 / weight i ^ 2 ≤ 1 / waveNumber (frequency i) := by
    unfold weight
    rw [← waveNumber_sq]
    apply (div_le_div_iff₀ (by positivity) q).mpr
    nlinarith [sq_nonneg (waveNumber (frequency i))]
  exact first.trans (one_div_le_one_div_of_le r (radius_le_waveNumber i))

theorem head_shell_le (n : ℕ) :
    ∑ i ∈ shell n, waveNumber (frequency i) ^ 3 / weight i ^ 2 ≤ 4 := by
  calc
    _ ≤ ∑ _i ∈ shell n, 1 / (n + 1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [(mem_shell n i).mp hi, Nat.cast_add, Nat.cast_one] using head_mode_le_radius i
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, shell_card]
      push_cast
      field_simp

/-- A rational envelope for the finite head; it does not assert a time-cutoff optimizer. -/
theorem headSquare_le (p : Point) (R : ℕ) : headSquare p R ≤ 8 * (R : ℝ) / p.1.density := by
  classical
  have maps (i : Index) (inside : i ∈ squareBand R) : radius i - 1 ∈ Finset.range R := by
    have upper := (mem_squareBand R i).mp inside
    have positive := radius_pos i
    simp only [Finset.mem_range]
    omega
  have sumBound : (∑ i ∈ squareBand R, waveNumber (frequency i) ^ 3 / weight i ^ 2) ≤ 4 * (R : ℝ) := by
    calc
      _ = ∑ n ∈ Finset.range R, ∑ i ∈ squareBand R with radius i - 1 = n,
          waveNumber (frequency i) ^ 3 / weight i ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to maps (fun i => waveNumber (frequency i) ^ 3 / weight i ^ 2)).symm
      _ ≤ ∑ n ∈ Finset.range R, ∑ i ∈ shell n, waveNumber (frequency i) ^ 3 / weight i ^ 2 := by
        apply Finset.sum_le_sum
        intro n _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          have parts := Finset.mem_filter.mp hi
          have positive := radius_pos i
          exact (mem_shell n i).mpr (by omega)
        · intro i _ _
          have := waveNumber_pos (frequency i)
          positivity
      _ ≤ ∑ _n ∈ Finset.range R, (4 : ℝ) := Finset.sum_le_sum (fun n _ => head_shell_le n)
      _ = _ := by simp; ring
  have rho := p.2.density
  calc
    _ ≤ (2 / p.1.density) * (4 * (R : ℝ)) :=
      mul_le_mul_of_nonneg_left sumBound (by positivity)
    _ = _ := by ring

end
end Navier.Semantics.FreeSurfaceWeightedTemporalLattice
