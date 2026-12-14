import Max.Fracture.CollectiveFractureLoadStress
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact alternating-force controls with a free-free path and affine pin data. -/

namespace Max.CollectiveFracture.LoadStressControls

open scoped BigOperators
open LoadStress

set_option autoImplicit false
noncomputable section

abbrev Vertex := Fin 8
abbrev Edge := Fin 7
abbrev Corner := Fin 3

private def row {α : Type} (values : List α) (i : Fin values.length) : α := values.get i

/-- Vertices 0 through 3 are the free path, and 4 through 7 are its pin leaves.
Edges 0 through 2 are the path links. -/
def rig : Instance Vertex Edge where
  source := row [0, 1, 2, 0, 1, 2, 3]
  target := row [1, 2, 3, 4, 5, 6, 7]
  stiffness _ := 2
  cost _ := 644
  stiffness_pos _ := by norm_num
  cost_pos _ := by norm_num
  current := Finset.univ
  anchor := row [none, none, none, none, some (-1), some 3, some (-2), some 2]

/-- Scale all four base pins by 32 at corner 1 and increase pin 5 by one at corner 2. -/
def shifts (i : Corner) (v : Vertex) : ℚ :=
  if i.val = 0 then 0
  else if i.val = 1 then row [0, 0, 0, 0, -31, 93, -62, 62] v
  else row [0, 0, 0, 0, 0, 1, 0, 0] v

def baseline : Corner → ℝ := row [1, 0, 0]

def rootForce : Edge → ℝ := row [-2, 2, -2, 2, -4, 4, -2]

private def rootLo (i : Corner) (_ : Unit) : ℝ := row [-2, -64, -2] i
private def rootHi (i : Corner) (_ : Unit) : ℝ := row [3, 96, 4] i
private def rootOffset (_ : Corner) (e : Edge) : ℝ := rootForce e ^ 2 / 4

private theorem rootValid :
    Valid rig Context.root shifts (fun _ => ()) rootLo rootHi rootForce rootOffset where
  context := by simp [Context.Valid, Context.root]
  sameBlock _ _ := rfl
  ordered i _ := by fin_cases i <;> norm_num [rootLo, rootHi, row]
  pins i v a pin := by
    fin_cases i <;> fin_cases v <;> simp [rig, row] at pin <;> subst a <;>
      norm_num [rootLo, rootHi, shifts, row, Fin.ofNat]
  balanced v free := by
    fin_cases v <;> simp [rig, row] at free <;>
      simp +decide [rig, Context.root, Instance.divergence, Fin.sum_univ_succ, rootForce,
        row, Fin.succ] <;> norm_num
  retained _ _ _ := by norm_num [rig, rootOffset]
  deleted i e _ _ := by
    fin_cases i <;> fin_cases e <;> norm_num [rig, rootLo, rootHi, rootForce, rootOffset, row]

private theorem rootCorner (i : Corner) :
    cornerBound rig Context.root (shifts i) rootForce (rootOffset i) = row [13, 819, 17] i := by
  fin_cases i <;>
    simp +decide [cornerBound, cornerWork, rig, Context.root, Instance.charge, Instance.divergence,
      Fin.sum_univ_succ, rootForce, rootOffset, shifts, row, Fin.succ] <;> norm_num

theorem root_lower (w : Corner → ℝ) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (crack : Finset Edge) (within : crack ⊆ rig.current) (u : Vertex → ℝ)
    (feasible : LoadSimplex.FeasibleAt rig shifts w u) : 13 ≤ rig.energy crack u := by
  apply lower_of_corners rig Context.root shifts (fun _ => ()) rootLo rootHi rootForce rootOffset
    rootValid 13 _ w nonneg total crack
      ⟨within, Finset.empty_subset _, Finset.disjoint_empty_left _⟩ u feasible
  intro i
  rw [rootCorner]
  fin_cases i <;> norm_num [row]

def rootWitness : Vertex → ℝ := row [0, 1, 0, 1, -1, 3, -2, 2]

theorem root_equality :
    (∀ i, 0 ≤ baseline i) ∧ (∑ i, baseline i = 1) ∧
      LoadSimplex.FeasibleAt rig shifts baseline rootWitness ∧ rig.energy (∅ : Finset Edge) rootWitness = 13 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [baseline, row]
  · norm_num [baseline, Fin.sum_univ_succ, row, Fin.succ]
  · intro v a pin
    fin_cases v <;> simp [rig, row] at pin <;> subst a <;>
      norm_num [rootWitness, shifts, baseline, Fin.sum_univ_succ, row, Fin.succ, Fin.ofNat]
  · norm_num [Instance.energy, Instance.elastic, Instance.charge, Instance.drop, rig,
      rootWitness, Fin.sum_univ_succ, row, Fin.succ]

theorem root_coupled_force (e : Edge) :
    rootForce e = 2 * rig.drop rootWitness e ∧ rootForce e ≠ 0 := by
  fin_cases e <;> norm_num [rootForce, rootWitness, rig, Instance.drop, row]

/-- Cutting the middle link disconnects the active blocks. Only the right block
still permits optional deletions. -/
def branch : Context Edge := ⟨{1}, {0, 3, 4}⟩

private def branchBlock : Vertex → Fin 2 := row [0, 0, 1, 1, 0, 0, 1, 1]
private def branchLo (i : Corner) (k : Fin 2) : ℝ :=
  if k = 0 then -1000 else row [-2, -64, -2] i
private def branchHi (i : Corner) (k : Fin 2) : ℝ :=
  if k = 0 then 1000 else row [2, 64, 2] i
private def branchForce : Edge → ℝ := row [-8 / 3, 99, -8 / 3, 8 / 3, -8 / 3, 8 / 3, -8 / 3]
private def branchOffset (_ : Corner) (e : Edge) : ℝ := branchForce e ^ 2 / 4

private theorem branchValid :
    Valid rig branch shifts branchBlock branchLo branchHi branchForce branchOffset where
  context := by decide +kernel
  sameBlock e live := by
    fin_cases e <;> simp +decide at live <;> rfl
  ordered i k := by fin_cases i <;> fin_cases k <;> norm_num [branchLo, branchHi, row]
  pins i v a pin := by
    fin_cases i <;> fin_cases v <;> simp [rig, row] at pin <;> subst a <;>
      norm_num [branchBlock, branchLo, branchHi, shifts, row, Fin.ofNat]
  balanced v free := by
    fin_cases v <;> simp [rig, row] at free <;>
      simp +decide [rig, branch, Instance.divergence, Fin.sum_univ_succ,
        branchForce, row, Fin.succ] <;> norm_num
  retained _ _ _ := by norm_num [rig, branchOffset]
  deleted i e live optional := by
    fin_cases i <;> fin_cases e <;> simp +decide at live optional <;>
      norm_num [rig, branchBlock, branchLo, branchHi, branchForce, branchOffset, row]

private theorem branchCorner (i : Corner) :
    cornerBound rig branch (shifts i) branchForce (branchOffset i) =
      row [1964 / 3, 3948 / 3, 1972 / 3] i := by
  fin_cases i <;>
    simp +decide [cornerBound, cornerWork, rig, branch, Instance.charge, Instance.divergence,
      Fin.sum_univ_succ, branchForce, branchOffset, shifts, row, Fin.succ] <;> norm_num

theorem branch_lower (w : Corner → ℝ) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (crack : Finset Edge) (covers : branch.Covers rig.current crack) (u : Vertex → ℝ)
    (feasible : LoadSimplex.FeasibleAt rig shifts w u) : 1964 / 3 ≤ rig.energy crack u := by
  apply lower_of_corners rig branch shifts branchBlock branchLo branchHi branchForce branchOffset
    branchValid (1964 / 3) _ w nonneg total crack covers u feasible
  intro i
  rw [branchCorner]
  fin_cases i <;> norm_num [row]

def branchWitness : Vertex → ℝ := row [1 / 3, 5 / 3, -2 / 3, 2 / 3, -1, 3, -2, 2]

theorem branch_equality :
    branch.Covers rig.current {1} ∧ LoadSimplex.FeasibleAt rig shifts baseline branchWitness ∧
      rig.energy ({1} : Finset Edge) branchWitness = 1964 / 3 := by
  refine ⟨by unfold Context.Covers; decide +kernel, ?_, ?_⟩
  · intro v a pin
    fin_cases v <;> simp [rig, row] at pin <;> subst a <;>
      norm_num [branchWitness, shifts, baseline, Fin.sum_univ_succ, row, Fin.succ, Fin.ofNat]
  · norm_num [Instance.energy, Instance.elastic, Instance.charge, Instance.drop, rig,
      branchWitness, Fin.sum_univ_succ, row, Fin.succ]

end

end Max.CollectiveFracture.LoadStressControls
