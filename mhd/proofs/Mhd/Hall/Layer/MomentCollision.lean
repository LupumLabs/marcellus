import Mhd.Hall.Layer.DualFlux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# A six-cell ambiguity in raw resistance

Each physical cell supplies two half-cell reciprocal values. A centered
link spans the previous cell and the current cell, hence four quarters.
All resistances and inverse energies below use units of ε / 32.
-/

namespace Mhd.HallLayer.MomentCollision

open Finset Resistance

abbrev Profile := Fin 6 → ℝ × ℝ

def uniform : Profile := fun _ ↦ (2, 2)

/-- AABBAB with A = (3, 1) and B = (1, 3). -/
def layered (i : Fin 6) : ℝ × ℝ :=
  if i.val < 2 ∨ i.val = 4 then (3, 1) else (1, 3)

/-- Exact quarter weights of the two endpoint hats. -/
def hats (ρ : Profile) (i : ℕ) : ℝ × ℝ :=
  let a := ρ ⟨(i + 5) % 6, Nat.mod_lt _ (by decide)⟩
  let b := ρ ⟨i % 6, Nat.mod_lt _ (by decide)⟩
  (7 * a.1 + 5 * a.2 + 3 * b.1 + b.2, a.1 + 3 * a.2 + 5 * b.1 + 7 * b.2)

def raw (ρ : Profile) (i : Fin 6) : ℝ := (hats ρ i.val).1 + (hats ρ i.val).2

def circuit (ρ : Profile) (start : ℕ) : ℕ → ℝ :=
  DualFlux.corrected (fun i ↦ (hats ρ (start + 2 * i)).1)
    (fun i ↦ (hats ρ (start + 2 * i)).2)

theorem raw_eq : raw uniform = raw layered ∧ raw uniform = fun _ ↦ 64 := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [raw, hats, uniform, layered]

/-- The first circuit visits centers 1, 3, 5 and the second visits 2, 4, 0. -/
theorem corrected_circuits (i : ℕ) (hi : i < 3) :
    circuit uniform 1 i = 64 ∧ circuit uniform 2 i = 64 ∧
    circuit layered 1 i = (if i = 0 then 56 else 68) ∧ circuit layered 2 i = 64 := by
  interval_cases i <;> norm_num [circuit, DualFlux.corrected, hats, uniform, layered]

def load (i : ℕ) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

def work (u : ℕ → ℝ) : ℝ := ∑ i ∈ range 3, u i * load i

/-- Two explicit periodic solutions for the same integrated load [1, -1, 0]. -/
theorem inverse_energy_gap :
    ∃ u q v p, Solution 3 (circuit uniform 1) load u q ∧
      Solution 3 (circuit layered 1) load v p ∧ work u = 128 / 3 ∧ work v = 119 / 3 := by
  let u (i : ℕ) : ℝ := if i = 1 then -128 / 3 else if i = 2 then -64 / 3 else 0
  let q (i : ℕ) : ℝ := if i = 1 then -2 / 3 else 1 / 3
  let v (i : ℕ) : ℝ := if i = 1 then -119 / 3 else if i = 2 then -119 / 6 else 0
  let p (i : ℕ) : ℝ := if i = 1 then -17 / 24 else 7 / 24
  refine ⟨u, q, v, p, ⟨rfl, rfl, ?_, ?_⟩, ⟨rfl, rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> norm_num [q, load]
  · intro i hi
    rw [(corrected_circuits i hi).1]
    interval_cases i <;> norm_num [u, q]
  · intro i hi
    interval_cases i <;> norm_num [p, load]
  · intro i hi
    rw [(corrected_circuits i hi).2.2.1]
    interval_cases i <;> norm_num [v, p]
  all_goals norm_num [work, sum_range_succ, load, u, v]

private theorem work_unique {r u q v p : ℕ → ℝ}
    (hu : Solution 3 r load u q) (hv : Solution 3 r load v p) : work u = work v := by
  have h := inverse_bilinear_eq hu hv
  simp only [sub_self, zero_mul, sum_const_zero, sum_sub_distrib, sub_eq_zero] at h
  rw [work, work, h]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The best worst-case error on this pair, even with all six raw readings. -/
theorem minimax_error {u q v p : ℕ → ℝ}
    (hu : Solution 3 (circuit uniform 1) load u q)
    (hv : Solution 3 (circuit layered 1) load v p) :
    IsLeast (Set.range fun predict : (Fin 6 → ℝ) → ℝ ↦
      max |predict (raw uniform) - work u| |predict (raw layered) - work v|) (3 / 2) := by
  obtain ⟨_, _, _, _, hu', hv', eu, ev⟩ := inverse_energy_gap
  rw [work_unique hu hu', work_unique hv hv', eu, ev, raw_eq.1]
  refine ⟨⟨fun _ ↦ 247 / 6, by norm_num⟩, ?_⟩
  rintro _ ⟨predict, rfl⟩
  by_cases h : predict (raw layered) ≤ 247 / 6
  · exact le_max_of_le_left ((show 3 / 2 ≤ -(predict (raw layered) - 128 / 3) by linarith).trans
      (neg_le_abs _))
  · exact le_max_of_le_right ((show 3 / 2 ≤ predict (raw layered) - 119 / 3 by linarith).trans
      (le_abs_self _))

end Mhd.HallLayer.MomentCollision
