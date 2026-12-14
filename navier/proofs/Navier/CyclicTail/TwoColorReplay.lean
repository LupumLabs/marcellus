import Navier.CyclicTail.FiveLayout
import Navier.CyclicTail.OrbitGram
import Navier.CyclicTail.TwoColorEntry

/-! Direct replay of the twelve rational forms in the checked cube-five order. -/

namespace Navier.CyclicTail.Lattice.Relaxation.TwoColor

open Five

set_option autoImplicit false

def ordered (t : MetricTest) (σ : Sector) (codes i j : ℕ) : ℚ :=
  entry t σ (keyAt codes i) (keyAt codes j)

variable {σ : Sector}

theorem ordered_eq (t : MetricTest) (l : Layout σ) (i j : Fin l.size) :
    (ordered t σ l.codes i.val j.val : ℝ) =
      candidateEntry block.metric (971799 / 1000000) (1028201 / 1000000) (1 / 20)
        t σ (l.order i) (l.order j) :=
  (entry_eq t (indexed_valid l.checked i) (indexed_valid l.checked j)).symm

/-- Each factor is fixed for its entire triangle, including the zero entries. -/
def Checked (t : MetricTest) (σ : Sector) (l : Layout σ) : Prop :=
  ∃ raw : ℕ → ℕ, ∀ i < l.size, OrbitGram.row (ordered t σ l.codes) raw i = true

/-- Split a row without resetting the factor or dropping a partial last batch. -/
def batch (t : MetricTest) (σ : Sector) (codes : ℕ) (raw : ℕ → ℕ) (i b : ℕ) : Bool :=
  (List.range (min 32 (i + 1 - 32*b))).all fun d =>
    let j := 32*b + d
    OrbitGram.fits (ordered t σ codes i j) (OrbitFactor.dot raw i j) (i == j)

theorem checked_of_batches (t : MetricTest) (l : Layout σ) (raw : ℕ → ℕ)
    (checks : ∀ i < l.size, ∀ b ≤ i / 32, batch t σ l.codes raw i b = true) :
    Checked t σ l := by
  refine ⟨raw, fun i hi => ?_⟩
  rw [OrbitGram.row, List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  have h := checks i hi (j / 32) (by omega)
  rw [batch, List.all_eq_true] at h
  simpa only [Nat.div_add_mod] using h (j % 32) (List.mem_range.mpr (by omega))

theorem Checked.nonneg {t : MetricTest} {l : Layout σ}
    (checked : Checked t σ l) (hn : l.size ≤ 459) (x : ↥(keys σ) → ℝ) :
    0 ≤ ∑ i, ∑ j, candidateEntry block.metric (971799 / 1000000) (1028201 / 1000000)
      (1 / 20) t σ i j * x i * x j := by
  obtain ⟨raw, ok⟩ := checked
  have symm (i j : Fin l.size) :
      ordered t σ l.codes i.val j.val = ordered t σ l.codes j.val i.val := by
    apply Rat.cast_injective (α := ℝ)
    rw [ordered_eq t l i j, ordered_eq t l j i]
    exact candidateEntry_symm _ _ _ _ block.selfAdjoint _ _ _ _
  refine (OrbitGram.nonneg _ raw hn symm ok (fun i => x (l.order i))).trans_eq ?_
  simp_rw [ordered_eq t l]
  let term := fun i j => candidateEntry block.metric (971799 / 1000000)
    (1028201 / 1000000) (1 / 20) t σ i j * x i * x j
  refine Eq.trans ?_ (Equiv.sum_comp l.order (fun i => ∑ j, term i j))
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp l.order (term (l.order i))

def Checks : Prop := ∀ t σ (h : representative σ), Checked t σ (layout σ h)

theorem common (h : Checks) :
    CommonMetric block.metric (971799 / 1000000) (1028201 / 1000000) (1 / 20) := by
  refine candidate.common (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro t σ hs
  apply (h t σ hs).nonneg
  unfold layout
  simp only
  split_ifs <;> decide

theorem decay (h : Checks) {T a : ℝ} (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (1028201 / 971799) * Real.exp (-(T / 20)) := by
  convert (common h).decay (by norm_num) hT ha using 1
  congr 2 <;> norm_num
  ring

end Navier.CyclicTail.Lattice.Relaxation.TwoColor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.ordered_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.ordered_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.Checked.nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.Checked.nonneg

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.common' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.common

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.decay

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.TwoColor.checked_of_batches' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.TwoColor.checked_of_batches
