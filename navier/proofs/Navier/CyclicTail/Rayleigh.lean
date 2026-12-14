import Navier.CyclicTail.RayleighScan
import Navier.CyclicTail.Admissible

/-! An upper obstruction for the real-part floor of the full cyclic lattice. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace

set_option autoImplicit false

namespace Rayleigh

private theorem dot_self (k : Wave) : dot k k = weight k := by
  simp only [dot, weight, Fin.sum_univ_three, sq]

private theorem inner_cast (u v : Wave) : ⟪waveVec u, waveVec v⟫_ℝ = (dot u v : ℝ) := by
  simp only [waveVec, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, dot,
    Int.cast_add, Int.cast_mul]

private noncomputable def coeff (k : Wave) : Vec := (weight k : ℝ) • waveVec (velocity k)

private theorem off_support {k : Wave} (hk : k ∉ cube) : coeff k = 0 := by
  ext i
  simp [coeff, waveVec, outside hk]

/-- The strong coordinates, with a common factor i suppressed. -/
noncomputable def witness : Lattice :=
  ⟨coeff, memℓp_gen (by
    refine summable_of_ne_finset_zero (s := cube) fun k hk => ?_
    simp [off_support hk])⟩

theorem witness_outside {k : Wave} (hk : k ∉ cube) : witness k = 0 := off_support hk

theorem witness_transverse (k : Wave) : transverse k (witness k) := by
  change transverse k (coeff k)
  have h : ⟪waveVec k, coeff k⟫_ℝ = 0 := by
    rw [coeff, real_inner_smul_right, inner_cast, (coefficients k).1]
    simp
  simpa only [transverse, waveVec, PiLp.inner_apply, Real.inner_apply] using h

theorem witness_odd (k : Wave) : witness (-k) = -witness k := by
  change coeff (-k) = -coeff k
  ext i
  simp [coeff, weight, waveVec, (coefficients k).2]

private theorem core {k : Wave} (hk : ¬tail k) : velocity k = 0 := by
  simp only [tail, not_exists, not_lt] at hk
  refine if_neg fun h => ?_
  have hm : radius k ≤ 2 := max_le (hk 0) (max_le (hk 1) (hk 2))
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (h.1.trans hm)

theorem witness_core {k : Wave} (hk : ¬tail k) : witness k = 0 := by
  change coeff k = 0
  ext i
  simp [coeff, waveVec, core hk]

-- Only the test vector must vanish outside the cube. Its image may have a halo.
private theorem finite_pair (x : Lattice) :
    ⟪x, witness⟫_ℝ = ∑ k ∈ cube, ⟪x k, witness k⟫_ℝ := by
  rw [lp.inner_eq_tsum]
  apply tsum_eq_sum
  intro k hk
  rw [witness_outside hk, inner_zero_right]

/-- The input weight cancels the stencil denominator on every active edge. -/
theorem signed_block (k : Wave) (j : Fin 3) (s : Bool) :
    ⟪block k j s (witness (neighbor k j s)), witness k⟫_ℝ = (drift k j s : ℝ) := by
  let l := neighbor k j s
  rw [block_inner, project_of_transverse (witness_transverse k),
    project_of_transverse (witness_transverse l)]
  change edge k j s (coeff k) (coeff l) = _
  dsimp only [edge, drift]
  by_cases h : tail k ∧ tail l
  · have hb : (weight l : ℝ) ≠ 0 := by
      have h₉ : (9 : ℝ) ≤ weight l := by exact_mod_cast tail_weight h.2
      linarith
    rw [if_pos h, coeff, coeff, real_inner_smul_left, real_inner_smul_right,
      inner_cast, dot_self, div_eq_iff hb]
    simp only [PiLp.smul_apply, smul_eq_mul, waveVec]
    push_cast
    unfold l
    ring
  · rw [if_neg h]
    rcases not_and_or.mp h with hk | hl
    · simp [core hk, dot]
    · simp [core hl, dot, ← show l = neighbor k j s from rfl]

/-- Sitewise mass in strong coordinates, before summing over a chosen support. -/
theorem witness_mass_at (k : Wave) :
    ⟪witness k, witness k⟫_ℝ = ((dot k k ^ 2 * dot (velocity k) (velocity k) : ℤ) : ℝ) := by
  change ⟪coeff k, coeff k⟫_ℝ = _
  rw [coeff, real_inner_smul_left, real_inner_smul_right, inner_cast, dot_self k]
  push_cast
  ring

theorem mass : ‖witness‖ ^ 2 = 2708697674166 := by
  have h := congrArg Prod.fst totals
  rw [Prod.fst_sum] at h
  rw [← real_inner_self_eq_norm_sq, finite_pair]
  simp only [witness_mass_at, ← Int.cast_sum, h]
  norm_num

theorem pairing : ⟪Lattice.operator witness, witness⟫_ℝ = 2708697674166 - 843881291352 := by
  have h := congrArg Prod.snd totals
  rw [Prod.snd_sum] at h
  have action (k : Wave) : Lattice.operator witness k = witness k +
      ∑ j, ∑ s, block k j s (witness (neighbor k j s)) :=
    Lattice.realization.action witness k
  rw [finite_pair]
  simp only [action, inner_add_left, sum_inner, signed_block, Finset.sum_add_distrib]
  rw [← finite_pair, real_inner_self_eq_norm_sq, mass]
  simp only [← Int.cast_sum, h]
  norm_num

end Rayleigh

theorem Admissible.rayleigh_upper {γ : ℝ} (h : Admissible γ) :
    γ ≤ (2708697674166 - 843881291352) / 2708697674166 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2708697674166)).mpr
  rw [← Rayleigh.pairing, ← Rayleigh.mass]
  exact h Rayleigh.witness

theorem not_admissible_688455 : ¬ Admissible (688455 / 1000000) := by
  intro h
  have bound := h.rayleigh_upper
  norm_num at bound

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.Rayleigh.witness_odd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Rayleigh.witness_odd

/-- info: 'Navier.CyclicTail.not_admissible_688455' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.not_admissible_688455
