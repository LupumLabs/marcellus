import Max.Fracture.CollectiveFractureDirichlet
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The score gap for an arbitrary number of parallel springs in series with one spring. -/

namespace Max.CollectiveFracture.ParallelScore

open Finset
open scoped BigOperators

set_option autoImplicit false

noncomputable def parallelCost (m : ℕ) : ℝ := 3 / (8 * ((m : ℝ) + 1))

/-- The energy with the serial spring intact and exactly `j` broken parallel springs. -/
noncomputable def objective (m j : ℕ) (u : ℝ) : ℝ :=
  ((m - j : ℕ) : ℝ) * u ^ 2 / 2 + (u - 1) ^ 2 / 2 + (j : ℝ) * parallelCost m

noncomputable def center (m j : ℕ) : ℝ := 1 / (((m - j : ℕ) : ℝ) + 1)

noncomputable def score (m j : ℕ) : ℝ :=
  ((m - j : ℕ) : ℝ) / (2 * (((m - j : ℕ) : ℝ) + 1)) + (j : ℝ) * parallelCost m

theorem objective_completedSquare (m j : ℕ) (u : ℝ) :
    objective m j u = score m j + (((m - j : ℕ) : ℝ) + 1) / 2 * (u - center m j) ^ 2 := by
  unfold objective score center
  have h : (((m - j : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h]
  ring

theorem score_attained (m j : ℕ) : objective m j (center m j) = score m j := by
  rw [objective_completedSquare]
  simp

theorem score_lower (m j : ℕ) (u : ℝ) : score m j ≤ objective m j u := by
  rw [objective_completedSquare]
  apply le_add_of_nonneg_right
  positivity

theorem score_difference (m j : ℕ) (hj : j ≤ m) :
    score m j - score m 0 =
      (j : ℝ) / (8 * ((m : ℝ) + 1)) * (3 - 4 / (((m - j : ℕ) : ℝ) + 1)) := by
  have h₀ : (m : ℝ) + 1 ≠ 0 := by positivity
  have h₁ : (((m - j : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  unfold score parallelCost
  simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
  rw [Nat.cast_sub hj] at h₁ ⊢
  field_simp [h₀, h₁]
  ring

theorem proper_group_worse (m j : ℕ) (hpositive : 0 < j) (hproper : j < m) :
    score m 0 < score m j := by
  have hremain : (1 : ℝ) ≤ ((m - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hproper
  have hdenom : 0 < (((m - j : ℕ) : ℝ) + 1) := by positivity
  have hquot : 4 / (((m - j : ℕ) : ℝ) + 1) ≤ (2 : ℝ) :=
    (div_le_iff₀ hdenom).mpr (by linarith)
  have hnum : 0 < (j : ℝ) := by exact_mod_cast hpositive
  have hfactor : 0 < (j : ℝ) / (8 * ((m : ℝ) + 1)) := by positivity
  have hdiff : 0 < score m j - score m 0 := by
    rw [score_difference m j hproper.le]
    exact mul_pos hfactor (by linarith)
  linarith

theorem all_parallel_better (m : ℕ) (hm : 0 < m) : score m m < score m 0 := by
  have hnum : 0 < (m : ℝ) := by exact_mod_cast hm
  have hfactor : 0 < (m : ℝ) / (8 * ((m : ℝ) + 1)) := by positivity
  have hdiff := score_difference m m le_rfl
  norm_num at hdiff
  linarith

theorem intact_below_serial_charge (m : ℕ) : score m 0 < (1 : ℝ) / 2 := by
  simp only [score, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
  apply (div_lt_iff₀ (by positivity : 0 < 2 * ((m : ℝ) + 1))).mpr
  ring_nf
  norm_num

theorem all_parallel_unique_minimum (m j : ℕ) (hm : 0 < m) (hj : j ≤ m) :
    score m m ≤ score m j ∧ (score m m = score m j ↔ j = m) := by
  by_cases hjm : j = m
  · subst j
    simp
  · have hlt : score m m < score m j := by
      by_cases hz : j = 0
      · subst j
        exact all_parallel_better m hm
      · exact (all_parallel_better m hm).trans
          (proper_group_worse m j (Nat.pos_of_ne_zero hz) (lt_of_le_of_ne hj hjm))
    exact ⟨hlt.le, by simp [hlt.ne, hjm]⟩


/-- One edge identity per left spring and a separate right spring. -/
def family (m : ℕ) : Instance (Fin 3) (Option (Fin m)) where
  source | none => 1 | some _ => 0
  target | none => 2 | some _ => 1
  stiffness := fun _ => 1
  cost | none => 1 / 2 | some _ => 3 / (8 * ((m : ℚ) + 1))
  stiffness_pos _ := by norm_num
  cost_pos e := by cases e <;> positivity
  current := univ
  anchor v := if v = 0 then some 0 else if v = 2 then some 1 else none

theorem energy_of_serialIntact (m : ℕ) (crack : Finset (Option (Fin m))) {u : Fin 3 → ℝ}
    (hu : (family m).Feasible u) (hn : none ∉ crack) :
    (family m).energy crack u = objective m crack.card (u 1) := by
  have u0 := hu 0 0 (by simp [family])
  have u2 := hu 2 1 (by simp [family])
  let live := (family m).current \ crack
  have serial : (none : Option (Fin m)) ∈ live := by simp [live, family, hn]
  have count : (live.erase none).card = m - crack.card := by
    rw [card_erase_of_mem serial]
    have hc : crack ⊆ (family m).current := by simp [family]
    change ((family m).current \ crack).card - 1 = _
    rw [card_sdiff_of_subset hc]
    simp only [family, card_univ, Fintype.card_option, Fintype.card_fin]
    omega
  have serialTerm :
      ((family m).stiffness none : ℝ) * (family m).drop u none ^ 2 / 2 =
        (u 1 - 1) ^ 2 / 2 := by simp [family, Instance.drop, u2]
  have parallelTerm (e : Option (Fin m)) (he : e ≠ none) :
      ((family m).stiffness e : ℝ) * (family m).drop u e ^ 2 / 2 = (u 1) ^ 2 / 2 := by
    cases e with
    | none => exact (he rfl).elim
    | some j => simp [family, Instance.drop, u0]
  have elastic : (family m).elastic live u =
      ((m - crack.card : ℕ) : ℝ) * (u 1) ^ 2 / 2 + (u 1 - 1) ^ 2 / 2 := by
    rw [Instance.elastic, ← sum_erase_add _ _ serial, serialTerm]
    have hs : (∑ e ∈ live.erase none,
        ((family m).stiffness e : ℝ) * (family m).drop u e ^ 2 / 2) =
          ∑ _e ∈ live.erase none, (u 1) ^ 2 / 2 :=
      sum_congr rfl fun e he => parallelTerm e (mem_erase.mp he).1
    rw [hs, sum_const, nsmul_eq_mul, count]
    ring
  have charge : ((family m).charge crack : ℝ) = (crack.card : ℝ) * parallelCost m := by
    rw [Instance.charge]
    calc
      _ = ∑ _e ∈ crack, parallelCost m := by
        apply sum_congr rfl
        intro e he
        cases e with
        | none => exact (hn he).elim
        | some j => simp [family, parallelCost]
      _ = _ := by simp [nsmul_eq_mul]
  exact congrArg₂ (· + ·) elastic charge

theorem energy_ge_serial_charge (m : ℕ) (crack : Finset (Option (Fin m))) (u : Fin 3 → ℝ)
    (hserial : none ∈ crack) : 1 / 2 ≤ (family m).energy crack u := by
  have charge : ((family m).cost none : ℝ) ≤ (family m).charge crack :=
    single_le_sum (fun e _ => Rat.cast_nonneg.mpr ((family m).cost_pos e).le) hserial
  have nonnegative : 0 ≤ (family m).elastic ((family m).current \ crack) u := by
    apply sum_nonneg
    intro e _
    simp only [family, Rat.cast_one, one_mul]
    positivity
  have price : ((family m).cost none : ℝ) = 1 / 2 := by simp [family]
  rw [price] at charge
  rw [Instance.energy]
  linarith

noncomputable def centerDisplacement (m j : ℕ) (v : Fin 3) : ℝ :=
  if v = 0 then 0 else if v = 2 then 1 else center m j

theorem centerDisplacement_feasible (m j : ℕ) : (family m).Feasible (centerDisplacement m j) := by
  intro v a ha
  by_cases h0 : v = 0
  · subst v
    simp [family] at ha
    simp [centerDisplacement, ← ha]
  · by_cases h2 : v = 2
    · subst v
      simp [family, h0] at ha
      simp [centerDisplacement, h0, ← ha]
    · simp [family, h0, h2] at ha

theorem graph_score_attained (m : ℕ) (crack : Finset (Option (Fin m))) (hn : none ∉ crack) :
    (family m).energy crack (centerDisplacement m crack.card) = score m crack.card := by
  rw [energy_of_serialIntact m crack (centerDisplacement_feasible m _) hn]
  have h : centerDisplacement m crack.card 1 = center m crack.card := by
    simp only [centerDisplacement, if_neg (by decide : (1 : Fin 3) ≠ 0),
      if_neg (by decide : (1 : Fin 3) ≠ 2)]
  rw [h]
  exact score_attained m crack.card

theorem proper_nonempty_crack_worse (m : ℕ) (crack : Finset (Option (Fin m))) {u : Fin 3 → ℝ}
    (hu : (family m).Feasible u) (hpositive : 0 < crack.card) (hproper : crack.card < m) :
    score m 0 < (family m).energy crack u := by
  by_cases hs : none ∈ crack
  · exact (intact_below_serial_charge m).trans_le (energy_ge_serial_charge m crack u hs)
  · rw [energy_of_serialIntact m crack hu hs]
    exact (proper_group_worse m crack.card hpositive hproper).trans_le (score_lower m crack.card _)

def allParallel (m : ℕ) : Finset (Option (Fin m)) := univ.erase none

@[simp] theorem allParallel_card (m : ℕ) : (allParallel m).card = m := by
  rw [allParallel, card_erase_of_mem (mem_univ _)]
  simp

theorem allParallel_improves (m : ℕ) (hm : 0 < m) :
    (family m).energy (allParallel m) (centerDisplacement m m) <
      (family m).energy ∅ (centerDisplacement m 0) := by
  have hall := graph_score_attained m (allParallel m) (by simp [allParallel])
  have hzero := graph_score_attained m ∅ (by simp)
  simp only [allParallel_card, card_empty] at hall hzero
  rw [hall, hzero]
  exact all_parallel_better m hm

theorem allParallel_unique_optimal_crack (m : ℕ) (hm : 0 < m)
    (crack : Finset (Option (Fin m))) {u : Fin 3 → ℝ} (hu : (family m).Feasible u) :
    score m m ≤ (family m).energy crack u ∧
      ((family m).energy crack u = score m m → crack = allParallel m) := by
  by_cases hs : none ∈ crack
  · have hlt : score m m < (family m).energy crack u :=
      ((all_parallel_better m hm).trans (intact_below_serial_charge m)).trans_le
        (energy_ge_serial_charge m crack u hs)
    exact ⟨hlt.le, fun he => (hlt.ne he.symm).elim⟩
  · have sub : crack ⊆ allParallel m := by
      intro e he
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro eq
      exact hs (eq ▸ he)
    have bound : crack.card ≤ m := by simpa using (card_le_card sub)
    have lower : score m crack.card ≤ (family m).energy crack u := by
      rw [energy_of_serialIntact m crack hu hs]
      exact score_lower m crack.card (u 1)
    obtain ⟨least, unique⟩ := all_parallel_unique_minimum m crack.card hm bound
    refine ⟨least.trans lower, fun he => ?_⟩
    have hcount : crack.card = m := unique.mp (le_antisymm least (he ▸ lower))
    exact eq_of_subset_of_card_le sub (by rw [allParallel_card, hcount])

end Max.CollectiveFracture.ParallelScore
