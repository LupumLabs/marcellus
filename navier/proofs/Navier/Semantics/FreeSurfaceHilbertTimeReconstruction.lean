import Navier.Semantics.FreeSurfaceHilbertDiscreteHistory
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual finite time histories with their retained interpolation defect. -/

namespace Navier.Semantics.FreeSurfaceHilbertTimeReconstruction

open Set Filter MeasureTheory FreeSurfaceHilbertTimeRegularization
  FreeSurfaceHilbertDiscreteHistory
open scoped BigOperators Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {W X V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def grid {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (k : ℕ) (bound : k ≤ n) : ℝ :=
  a + elapsed h k bound

def finish {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) : ℝ := grid h a n le_rfl

def cellStart {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) : ℝ :=
  grid h a i i.isLt.le

def cellEnd {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) : ℝ :=
  grid h a (i + 1) (Nat.succ_le_of_lt i.isLt)

def cell {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) : Set ℝ :=
  Ioc (cellStart h a i) (cellEnd h a i)

theorem grid_zero {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) :
    grid h a 0 (Nat.zero_le n) = a := by simp [grid, elapsed]

theorem grid_succ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (k : ℕ) (bound : k + 1 ≤ n) :
    grid h a (k + 1) bound = grid h a k (Nat.le_of_succ_le bound) + (h ⟨k, Nat.lt_of_succ_le bound⟩).1 := by
  change a + (∑ i : Fin (k + 1), (h (i.castLE bound)).1) =
    (a + ∑ i : Fin k, (h (i.castLE (Nat.le_of_succ_le bound))).1) + _
  rw [Fin.sum_univ_castSucc]
  abel

theorem grid_mono {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) (order : k ≤ l) : grid h a k hk ≤ grid h a l hl := by
  induction l with
  | zero =>
    have same : k = 0 := by omega
    subst k
    exact le_rfl
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le order with same | smaller
    · subst k
      exact le_rfl
    · rw [grid_succ]
      exact (ih (Nat.le_of_succ_le hl) (by omega)).trans
        (le_add_of_nonneg_right (h _).2.le)

theorem grid_strict {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) (order : k < l) : grid h a k hk < grid h a l hl := by
  have next : k + 1 ≤ n := (Nat.succ_le_of_lt order).trans hl
  have increase : grid h a k hk < grid h a (k + 1) next := by
    rw [grid_succ]
    exact lt_add_of_pos_right _ (h _).2
  exact increase.trans_le (grid_mono h a (k + 1) l next hl (Nat.succ_le_of_lt order))

theorem cellEnd_eq {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) :
    cellEnd h a i = cellStart h a i + (h i).1 := grid_succ h a i _

theorem cell_positive {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) :
    cellStart h a i < cellEnd h a i := by rw [cellEnd_eq]; exact lt_add_of_pos_right _ (h i).2

theorem cell_order {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) {i j : Fin n} (order : i < j) :
    cellEnd h a i ≤ cellStart h a j :=
  grid_mono h a (i + 1) j _ _ (Nat.succ_le_of_lt order)

theorem cell_subset {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) :
    cell h a i ⊆ Ioc a (finish h a) := by
  intro t ht
  have left := grid_mono h a 0 i (Nat.zero_le n) i.isLt.le (Nat.zero_le i)
  rw [grid_zero] at left
  have right := grid_mono h a (i + 1) n (Nat.succ_le_of_lt i.isLt) le_rfl (Nat.succ_le_of_lt i.isLt)
  exact ⟨left.trans_lt ht.1, ht.2.trans right⟩

theorem cells_disjoint {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    {i j : Fin n} (different : i ≠ j) : Disjoint (cell h a i) (cell h a j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne different with first | second
  · exact (not_lt_of_ge (hi.2.trans (cell_order h a first))) hj.1
  · exact (not_lt_of_ge (hj.2.trans (cell_order h a second))) hi.1

theorem start_le_finish {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) : a ≤ finish h a := by
  have order := grid_mono h a 0 n (Nat.zero_le n) le_rfl (Nat.zero_le n)
  simpa only [grid_zero, finish] using order

private def step {E : Type*} [AddCommGroup E] {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (values : Fin n → E) (t : ℝ) : E :=
  ∑ i, (cell h a i).indicator (fun _ => values i) t

private theorem step_on_cell {E : Type*} [AddCommGroup E] {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (values : Fin n → E) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i) : step h a values t = values i := by
  unfold step
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem member _
  · intro j _ different
    apply Set.indicator_of_notMem
    exact fun other => (Set.disjoint_left.mp (cells_disjoint h a different)) other member
  · exact fun absent => False.elim (absent (Finset.mem_univ i))

private theorem step_outside {E : Type*} [AddCommGroup E] {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (values : Fin n → E) {t : ℝ}
    (outside : t ∉ Ioc a (finish h a)) : step h a values t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact Set.indicator_of_notMem (fun member => outside (cell_subset h a i member)) _

def ramp {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  min 1 (max 0 ((t - cellStart h a i) / (h i).1))

theorem ramp_continuous {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) :
    Continuous (ramp h a i) :=
  continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

theorem ramp_before {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n)
    {t : ℝ} (before : t ≤ cellStart h a i) : ramp h a i t = 0 := by
  have ratio : (t - cellStart h a i) / (h i).1 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr before) (h i).2.le
  simp only [ramp, max_eq_left ratio, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem ramp_after {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n)
    {t : ℝ} (after : cellEnd h a i ≤ t) : ramp h a i t = 1 := by
  have ratio : 1 ≤ (t - cellStart h a i) / (h i).1 := by
    apply (one_le_div (h i).2).mpr
    rw [cellEnd_eq] at after
    linarith
  simp only [ramp, max_eq_right (zero_le_one.trans ratio), min_eq_left ratio]

theorem ramp_on_cell {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ Icc (cellStart h a i) (cellEnd h a i)) :
    ramp h a i t = (t - cellStart h a i) / (h i).1 := by
  have lower : 0 ≤ (t - cellStart h a i) / (h i).1 :=
    div_nonneg (sub_nonneg.mpr member.1) (h i).2.le
  have upper : (t - cellStart h a i) / (h i).1 ≤ 1 := by
    apply (div_le_one (h i).2).mpr
    have right := member.2
    rw [cellEnd_eq] at right
    linarith
  simp only [ramp, max_eq_right lower, min_eq_right upper]

def affineState (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a t : ℝ) : X :=
  initial + ∑ i, ramp h a i t • increment I P A self shifted h f initial i

def rightForm (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a t : ℝ) : W :=
  step h a (formState I P A self shifted h f initial) t

def stepLoad {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (a t : ℝ) : StrongDual ℝ V := step h a f t

def stepDual (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a t : ℝ) : StrongDual ℝ W :=
  step h a (dualDerivative I P A self shifted h f initial) t

def defect (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a t : ℝ) : StrongDual ℝ W :=
  pivot I (affineState I P A self shifted h f initial a t) - formPivot I (rightForm I P A self shifted h f initial a t)

theorem affineState_continuous (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    Continuous (affineState I P A self shifted h f initial a) :=
  continuous_const.add (continuous_finsetSum _ fun i _ => (ramp_continuous h a i).smul continuous_const)

theorem ramp_grid {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (i : Fin n) (k : ℕ) (bound : k ≤ n) :
    ramp h a i (grid h a k bound) = if i.val < k then 1 else 0 := by
  by_cases order : i.val < k
  · rw [if_pos order]
    exact ramp_after h a i (grid_mono h a (i + 1) k _ bound (Nat.succ_le_of_lt order))
  · rw [if_neg order]
    exact ramp_before h a i (grid_mono h a k i bound i.isLt.le (by omega))

private theorem sum_initial_segment {E : Type*} [AddCommMonoid E] {n : ℕ}
    (values : Fin n → E) (k : ℕ) (bound : k ≤ n) :
    (∑ i : Fin n, if i.val < k then values i else 0) = ∑ i : Fin k, values (i.castLE bound) := by
  classical
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ => i.castLE bound)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  · intro i _ j _ same
    exact Fin.ext (congrArg (fun z : Fin n => z.val) same)
  · intro j member
    refine ⟨⟨j.val, (Finset.mem_filter.mp member).2⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  · intro i _
    rfl

private theorem sum_increments (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (k : ℕ) (bound : k ≤ n) :
    (∑ i : Fin k, increment I P A self shifted h f initial (i.castLE bound)) = state I P A self shifted h f initial k bound - initial := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin k, increment I P A self shifted h f initial (i.castLE (Nat.le_of_succ_le bound))) +
      increment I P A self shifted h f initial ⟨k, Nat.lt_of_succ_le bound⟩ = _
    rw [ih (Nat.le_of_succ_le bound)]
    change (state I P A self shifted h f initial k _ - initial) +
      (I (formState I P A self shifted h f initial ⟨k, Nat.lt_of_succ_le bound⟩) - state I P A self shifted h f initial k _) =
      I (formState I P A self shifted h f initial ⟨k, Nat.lt_of_succ_le bound⟩) - initial
    abel

theorem affineState_grid (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) (k : ℕ) (bound : k ≤ n) :
    affineState I P A self shifted h f initial a (grid h a k bound) = state I P A self shifted h f initial k bound := by
  unfold affineState
  simp only [ramp_grid, ite_smul, one_smul, zero_smul]
  rw [sum_initial_segment (increment I P A self shifted h f initial) k bound, sum_increments I P A self shifted h f initial k bound]
  abel

theorem affineState_before (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) {t : ℝ} (before : t ≤ a) :
    affineState I P A self shifted h f initial a t = initial := by
  have coefficients : ∀ i, ramp h a i t = 0 := by
    intro i
    apply ramp_before
    have order := grid_mono h a 0 i (Nat.zero_le n) i.isLt.le (Nat.zero_le i)
    rw [grid_zero] at order
    exact before.trans order
  simp only [affineState, coefficients, zero_smul, Finset.sum_const_zero, add_zero]

theorem affineState_after (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) {t : ℝ} (after : finish h a ≤ t) :
    affineState I P A self shifted h f initial a t = state I P A self shifted h f initial n le_rfl := by
  have coefficients : ∀ i, ramp h a i t = 1 := by
    intro i
    apply ramp_after
    exact (grid_mono h a (i + 1) n (Nat.succ_le_of_lt i.isLt) le_rfl (Nat.succ_le_of_lt i.isLt)).trans after
  simp only [affineState, coefficients, one_smul]
  have increments := sum_increments I P A self shifted h f initial n le_rfl
  change (∑ i : Fin n, increment I P A self shifted h f initial i) = state I P A self shifted h f initial n le_rfl - initial at increments
  rw [increments]
  abel

private theorem ramp_cell_difference {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (i j : Fin n) {t : ℝ} (member : t ∈ Icc (cellStart h a i) (cellEnd h a i)) :
    ramp h a j t - ramp h a j (cellStart h a i) =
      if j = i then (t - cellStart h a i) / (h i).1 else 0 := by
  by_cases same : j = i
  · subst j
    rw [ramp_on_cell h a i member, ramp_before h a i le_rfl]
    simp only [if_true, sub_zero]
  · rw [if_neg same]
    rcases lt_or_gt_of_ne same with before | after
    · have order := cell_order h a before
      rw [ramp_after h a j (order.trans member.1), ramp_after h a j order, sub_self]
    · have order := cell_order h a after
      rw [ramp_before h a j (member.2.trans order),
        ramp_before h a j (member.1.trans (member.2.trans order)), sub_self]

theorem affineState_on_cell (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ Icc (cellStart h a i) (cellEnd h a i)) :
    affineState I P A self shifted h f initial a t = state I P A self shifted h f initial i i.isLt.le +
      ((t - cellStart h a i) / (h i).1) • increment I P A self shifted h f initial i := by
  have difference : affineState I P A self shifted h f initial a t - affineState I P A self shifted h f initial a (cellStart h a i) =
      ((t - cellStart h a i) / (h i).1) • increment I P A self shifted h f initial i := by
    calc
      _ = (∑ j, ramp h a j t • increment I P A self shifted h f initial j) -
          ∑ j, ramp h a j (cellStart h a i) • increment I P A self shifted h f initial j := by
        unfold affineState
        abel
      _ = ∑ j, (ramp h a j t - ramp h a j (cellStart h a i)) • increment I P A self shifted h f initial j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact (sub_smul _ _ _).symm
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · rw [ramp_cell_difference h a i i member]
          simp only [if_true]
        · intro j _ different
          rw [ramp_cell_difference h a i j member, if_neg different, zero_smul]
        · exact fun absent => False.elim (absent (Finset.mem_univ i))
  rw [show affineState I P A self shifted h f initial a (cellStart h a i) = state I P A self shifted h f initial i i.isLt.le from
    affineState_grid I P A self shifted h f initial a i i.isLt.le] at difference
  exact (sub_eq_iff_eq_add.mp difference).trans (add_comm _ _)

theorem affineState_hasDerivAt (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ Ioo (cellStart h a i) (cellEnd h a i)) :
    HasDerivAt (affineState I P A self shifted h f initial a) ((h i).1⁻¹ • increment I P A self shifted h f initial i) t := by
  have derivative := (hasDerivAt_const t (state I P A self shifted h f initial i i.isLt.le)).add
    ((((hasDerivAt_id t).sub_const (cellStart h a i)).div_const (h i).1).smul_const
      (increment I P A self shifted h f initial i))
  simp only [zero_add, one_div] at derivative
  apply derivative.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds member.1 member.2] with s hs
  exact affineState_on_cell I P A self shifted h f initial a i hs

theorem rightForm_on_cell (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i) : rightForm I P A self shifted h f initial a t = formState I P A self shifted h f initial i :=
  step_on_cell h a _ i member

theorem stepLoad_on_cell {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i) : stepLoad h f a t = f i := step_on_cell h a f i member

theorem stepDual_on_cell (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i) : stepDual I P A self shifted h f initial a t = dualDerivative I P A self shifted h f initial i :=
  step_on_cell h a _ i member

theorem steps_outside (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) {t : ℝ}
    (outside : t ∉ Ioc a (finish h a)) :
    rightForm I P A self shifted h f initial a t = 0 ∧ stepLoad h f a t = 0 ∧ stepDual I P A self shifted h f initial a t = 0 :=
  ⟨step_outside h a _ outside, step_outside h a _ outside, step_outside h a _ outside⟩

theorem step_balance (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a t : ℝ) :
    stepDual I P A self shifted h f initial a t = FreeSurfaceImplicitHilbertStep.momentum P (stepLoad h f a t) -
      A (rightForm I P A self shifted h f initial a t) := by
  unfold stepDual stepLoad rightForm step
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases member : t ∈ cell h a i
  · simp only [Set.indicator_of_mem member]
    exact dualDerivative_balance I P A self shifted h f initial i
  · simp only [Set.indicator_of_notMem member, map_zero, sub_self]

private theorem continuousOn_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (continuous : ContinuousOn f (Icc a b)) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  refine (memLp_const C).mono' (continuous.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t member
  exact bound t member

private theorem step_memL2 {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (values : Fin n → E) :
    MemLp (step h a values) 2 (timeMeasure a (finish h a)) := by
  unfold step
  exact memLp_finsetSum Finset.univ fun i _ => MemLp.indicator measurableSet_Ioc (memLp_const (values i))

theorem affineState_memL2 (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    MemLp (affineState I P A self shifted h f initial a) 2 (timeMeasure a (finish h a)) :=
  continuousOn_memL2 (affineState_continuous I P A self shifted h f initial a).continuousOn

theorem rightForm_memL2 (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    MemLp (rightForm I P A self shifted h f initial a) 2 (timeMeasure a (finish h a)) := step_memL2 h a _

theorem stepLoad_memL2 {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (a : ℝ) :
    MemLp (stepLoad h f a) 2 (timeMeasure a (finish h a)) := step_memL2 h a _

theorem stepDual_memL2 (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    MemLp (stepDual I P A self shifted h f initial a) 2 (timeMeasure a (finish h a)) := step_memL2 h a _

theorem mismatch_memL2 (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    MemLp (fun t => affineState I P A self shifted h f initial a t - I (rightForm I P A self shifted h f initial a t))
      2 (timeMeasure a (finish h a)) :=
  (affineState_memL2 I P A self shifted h f initial a).sub ((I).comp_memLp' (rightForm_memL2 I P A self shifted h f initial a))

theorem defect_memL2 (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    MemLp (defect I P A self shifted h f initial a) 2 (timeMeasure a (finish h a)) :=
  ((pivot I).comp_memLp' (affineState_memL2 I P A self shifted h f initial a)).sub
    ((formPivot I).comp_memLp' (rightForm_memL2 I P A self shifted h f initial a))

theorem integral_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (F : ℝ → E)
    (integrable : ∀ i, IntervalIntegrable F volume (cellStart h a i) (cellEnd h a i)) :
    IntervalIntegrable F volume a (finish h a) ∧
      (∑ i, ∫ t in cellStart h a i..cellEnd h a i, F t) = ∫ t in a..finish h a, F t := by
  have prefixes : ∀ k (bound : k ≤ n), IntervalIntegrable F volume a (grid h a k bound) ∧
      (∑ i : Fin k, ∫ t in cellStart h a (i.castLE bound)..cellEnd h a (i.castLE bound), F t) =
        ∫ t in a..grid h a k bound, F t := by
    intro k
    induction k with
    | zero =>
      intro bound
      simp only [grid_zero, Finset.univ_eq_empty, Finset.sum_empty, intervalIntegral.integral_same]
      exact ⟨IntervalIntegrable.refl, trivial⟩
    | succ k ih =>
      intro bound
      obtain ⟨previous, identity⟩ := ih (Nat.le_of_succ_le bound)
      let i : Fin n := ⟨k, Nat.lt_of_succ_le bound⟩
      have next := integrable i
      refine ⟨previous.trans next, ?_⟩
      rw [Fin.sum_univ_castSucc]
      change (∑ j : Fin k, ∫ t in cellStart h a (j.castLE (Nat.le_of_succ_le bound))..
        cellEnd h a (j.castLE (Nat.le_of_succ_le bound)), F t) +
        (∫ t in cellStart h a i..cellEnd h a i, F t) = _
      rw [identity]
      exact intervalIntegral.integral_add_adjacent_intervals previous next
  simpa only [finish, Fin.castLE_refl] using prefixes n le_rfl

private theorem step_quadrature {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (values : Fin n → E) :
    (∫ t, ‖step h a values t‖ ^ 2 ∂timeMeasure a (finish h a)) =
      ∑ i, (h i).1 * ‖values i‖ ^ 2 := by
  have localIntegrable : ∀ i, IntervalIntegrable (fun t => ‖step h a values t‖ ^ 2)
      volume (cellStart h a i) (cellEnd h a i) := by
    intro i
    apply (intervalIntegrable_congr_uIoo (f := fun _ : ℝ => ‖values i‖ ^ 2) ?_).mp
      (intervalIntegrable_const)
    rw [uIoo_of_le (cell_positive h a i).le]
    intro t member
    dsimp only
    rw [step_on_cell h a values i ⟨member.1, member.2.le⟩]
  have assembled := integral_cells h a (fun t => ‖step h a values t‖ ^ 2) localIntegrable
  rw [timeMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (start_le_finish h a), ← assembled.2]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∫ _ in cellStart h a i..cellEnd h a i, ‖values i‖ ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le (cell_positive h a i).le
      intro t member
      dsimp only
      rw [step_on_cell h a values i ⟨member.1, member.2.le⟩]
    _ = _ := by rw [intervalIntegral.integral_const, cellEnd_eq]; simp only [smul_eq_mul]; ring

theorem rightForm_quadrature (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    (∫ t, ‖rightForm I P A self shifted h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) =
      formEnergy I P A self shifted h f initial n le_rfl := step_quadrature h a _

theorem stepLoad_quadrature {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (a : ℝ) :
    (∫ t, ‖stepLoad h f a t‖ ^ 2 ∂timeMeasure a (finish h a)) =
      loadEnergy h f n le_rfl := step_quadrature h a _

theorem stepDual_quadrature (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    (∫ t, ‖stepDual I P A self shifted h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) =
      dualEnergy I P A self shifted h f initial n le_rfl := step_quadrature h a _

theorem mismatch_on_cell (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i) :
    affineState I P A self shifted h f initial a t - I (rightForm I P A self shifted h f initial a t) =
      ((t - cellEnd h a i) / (h i).1) • increment I P A self shifted h f initial i := by
  rw [affineState_on_cell I P A self shifted h f initial a i ⟨member.1.le, member.2⟩,
    rightForm_on_cell I P A self shifted h f initial a i member]
  have scalar : (t - cellEnd h a i) / (h i).1 = (t - cellStart h a i) / (h i).1 - 1 := by
    rw [cellEnd_eq]
    field_simp [(h i).2.ne']
    ring
  rw [scalar, sub_smul, one_smul]
  unfold increment
  abel

private theorem quadratic_integral (s h : ℝ) (positive : 0 < h) :
    (∫ t in s..s + h, ((t - (s + h)) / h) ^ 2) = h / 3 := by
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ 2), integral_pow]
  field_simp [positive.ne']
  ring

theorem mismatch_quadrature (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    (∫ t, ‖affineState I P A self shifted h f initial a t - I (rightForm I P A self shifted h f initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) =
      (1 / 3 : ℝ) * ∑ i, (h i).1 * ‖increment I P A self shifted h f initial i‖ ^ 2 := by
  let F := fun t => ‖affineState I P A self shifted h f initial a t - I (rightForm I P A self shifted h f initial a t)‖ ^ 2
  have localIdentity (i : Fin n) : (Ioo (cellStart h a i) (cellEnd h a i)).EqOn F
      (fun t => ((t - cellEnd h a i) / (h i).1) ^ 2 * ‖increment I P A self shifted h f initial i‖ ^ 2) := by
    intro t member
    dsimp only [F]
    rw [mismatch_on_cell I P A self shifted h f initial a i ⟨member.1, member.2.le⟩,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have localIntegrable (i : Fin n) : IntervalIntegrable F volume (cellStart h a i) (cellEnd h a i) := by
    apply (intervalIntegrable_congr_uIoo (f := F)
      (g := fun t => ((t - cellEnd h a i) / (h i).1) ^ 2 * ‖increment I P A self shifted h f initial i‖ ^ 2) ?_).mpr
      (((continuous_id.sub continuous_const).div_const _).pow 2 |>.mul continuous_const |>.intervalIntegrable _ _)
    rw [uIoo_of_le (cell_positive h a i).le]
    exact localIdentity i
  have assembled := integral_cells h a F localIntegrable
  change (∫ t, F t ∂timeMeasure a (finish h a)) = _
  rw [timeMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (start_le_finish h a), ← assembled.2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_congr_Ioo_of_le (cell_positive h a i).le (localIdentity i),
    intervalIntegral.integral_mul_const, cellEnd_eq, quadratic_integral _ _ (h i).2]
  ring

def mesh {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) : ℝ :=
  if inhabited : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' inhabited (fun i => (h i).1) else 0

theorem step_le_mesh {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (i : Fin n) : (h i).1 ≤ mesh h := by
  unfold mesh
  rw [dif_pos ⟨i, Finset.mem_univ _⟩]
  exact Finset.le_sup' (fun i => (h i).1) (Finset.mem_univ i)

theorem mesh_nonneg {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) : 0 ≤ mesh h := by
  by_cases inhabited : Nonempty (Fin n)
  · obtain ⟨i⟩ := inhabited
    exact (h i).2.le.trans (step_le_mesh h i)
  · have empty : ¬ (Finset.univ : Finset (Fin n)).Nonempty := fun ⟨i, _⟩ => inhabited ⟨i⟩
    simp only [mesh, dif_neg empty, le_refl]

theorem mismatch_bound (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    (∫ t, ‖affineState I P A self shifted h f initial a t - I (rightForm I P A self shifted h f initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) ≤
      mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy h f n le_rfl / 2) := by
  rw [mismatch_quadrature]
  have weighted : (∑ i, (h i).1 * ‖increment I P A self shifted h f initial i‖ ^ 2) ≤
      mesh h * incrementEnergy I P A self shifted h f initial n le_rfl := by
    change (∑ i, (h i).1 * ‖increment I P A self shifted h f initial i‖ ^ 2) ≤
      mesh h * ∑ i, ‖increment I P A self shifted h f initial i‖ ^ 2
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (step_le_mesh h i) (sq_nonneg _)
  have energy := energy_increment_bound I P A self shifted h f initial n le_rfl
  have increments : incrementEnergy I P A self shifted h f initial n le_rfl ≤
      ‖initial‖ ^ 2 + loadEnergy h f n le_rfl / 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans energy
  calc
    _ ≤ (1 / 3 : ℝ) * (mesh h * incrementEnergy I P A self shifted h f initial n le_rfl) :=
      mul_le_mul_of_nonneg_left weighted (by norm_num)
    _ ≤ (1 / 3 : ℝ) * (mesh h * (‖initial‖ ^ 2 + loadEnergy h f n le_rfl / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left increments (mesh_nonneg h)) (by norm_num)
    _ = _ := by ring

theorem rightForm_integral_bound (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    (∫ t, ‖rightForm I P A self shifted h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      ‖initial‖ ^ 2 + loadEnergy h f n le_rfl +
        elapsed h n le_rfl * (‖initial‖ ^ 2 + loadEnergy h f n le_rfl / 2) := by
  rw [rightForm_quadrature]
  exact full_form_bound I P A self shifted h f initial n le_rfl

theorem stepDual_integral_bound (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    (∫ t, ‖stepDual I P A self shifted h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      2 * ‖P‖ ^ 2 * loadEnergy h f n le_rfl + 2 * ‖A‖ ^ 2 *
        (‖initial‖ ^ 2 + loadEnergy h f n le_rfl +
          elapsed h n le_rfl * (‖initial‖ ^ 2 + loadEnergy h f n le_rfl / 2)) := by
  rw [stepDual_quadrature]
  exact dual_derivative_bound I P A self shifted h f initial n le_rfl

private theorem sum_cell_boundaries {E : Type*} [AddCommGroup E] {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (F : ℝ → E) :
    (∑ i, (F (cellEnd h a i) - F (cellStart h a i))) = F (finish h a) - F a := by
  have prefixes : ∀ k (bound : k ≤ n),
      (∑ i : Fin k, (F (cellEnd h a (i.castLE bound)) - F (cellStart h a (i.castLE bound)))) =
        F (grid h a k bound) - F a := by
    intro k
    induction k with
    | zero => intro bound; simp [grid_zero]
    | succ k ih =>
      intro bound
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin k, (F (cellEnd h a (i.castLE (Nat.le_of_succ_le bound))) -
        F (cellStart h a (i.castLE (Nat.le_of_succ_le bound))))) +
        (F (grid h a (k + 1) bound) - F (grid h a k (Nat.le_of_succ_le bound))) = _
      rw [ih (Nat.le_of_succ_le bound)]
      abel
  simpa only [finish, Fin.castLE_refl] using prefixes n le_rfl

private theorem continuous_smul_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {v : ℝ → E} {θ : ℝ → ℝ} (hv : MemLp v 2 (timeMeasure a b))
    (hθ : ContinuousOn θ (Icc a b)) : Integrable (fun t => θ t • v t) (timeMeasure a b) := by
  exact memLp_one_iff_integrable.mp
    (show MemLp (fun t => θ t • v t) 1 (timeMeasure a b) from hv.smul (continuousOn_memL2 hθ))

theorem affine_boundary_formula (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • pivot I (affineState I P A self shifted h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, θ t • stepDual I P A self shifted h f initial a t ∂timeMeasure a (finish h a)) =
      θ (finish h a) • pivot I (state I P A self shifted h f initial n le_rfl) - θ a • pivot I initial := by
  let F := fun t => deriv θ t • pivot I (affineState I P A self shifted h f initial a t) +
    θ t • stepDual I P A self shifted h f initial a t
  have localIntegrable (i : Fin n) : IntervalIntegrable F volume (cellStart h a i) (cellEnd h a i) := by
    let Q := fun t => deriv θ t • pivot I (affineState I P A self shifted h f initial a t) +
      θ t • dualDerivative I P A self shifted h f initial i
    apply (intervalIntegrable_congr_uIoo (f := F) (g := Q) ?_).mpr
      ((((smooth.continuous_deriv (by norm_num)).smul
        ((pivot I).continuous.comp (affineState_continuous I P A self shifted h f initial a))).add
        (smooth.continuous.smul continuous_const)).intervalIntegrable _ _)
    rw [uIoo_of_le (cell_positive h a i).le]
    intro t member
    dsimp only [F, Q]
    rw [stepDual_on_cell I P A self shifted h f initial a i ⟨member.1, member.2.le⟩]
  have localIdentity (i : Fin n) : (∫ t in cellStart h a i..cellEnd h a i, F t) =
      θ (cellEnd h a i) • pivot I (affineState I P A self shifted h f initial a (cellEnd h a i)) -
        θ (cellStart h a i) • pivot I (affineState I P A self shifted h f initial a (cellStart h a i)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (cell_positive h a i).le
      ((smooth.continuous.smul ((pivot I).continuous.comp
        (affineState_continuous I P A self shifted h f initial a))).continuousOn) _ (localIntegrable i)
    intro t member
    have derivative := ((smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((pivot I).hasFDerivAt.comp_hasDerivAt t (affineState_hasDerivAt I P A self shifted h f initial a i member))
    change HasDerivAt (fun s => θ s • pivot I (affineState I P A self shifted h f initial a s))
      (θ t • pivot I ((h i).1⁻¹ • increment I P A self shifted h f initial i) +
        deriv θ t • pivot I (affineState I P A self shifted h f initial a t)) t at derivative
    rw [map_smul] at derivative
    rw [add_comm] at derivative
    dsimp only [F]
    rw [stepDual_on_cell I P A self shifted h f initial a i ⟨member.1, member.2.le⟩]
    change HasDerivAt (fun s => θ s • pivot I (affineState I P A self shifted h f initial a s))
      (deriv θ t • pivot I (affineState I P A self shifted h f initial a t) +
        θ t • (h i).1⁻¹ • pivot I (increment I P A self shifted h f initial i)) t
    convert! derivative using 1
  have assembled := integral_cells h a F localIntegrable
  have boundary : (∫ t in a..finish h a, F t) =
      θ (finish h a) • pivot I (affineState I P A self shifted h f initial a (finish h a)) -
        θ a • pivot I (affineState I P A self shifted h f initial a a) := by
    rw [← assembled.2]
    simp_rw [localIdentity]
    exact sum_cell_boundaries h a (fun t => θ t • pivot I (affineState I P A self shifted h f initial a t))
  have integrableLeft := continuous_smul_integrable
    ((pivot I).comp_memLp' (affineState_memL2 I P A self shifted h f initial a))
    (smooth.continuous_deriv (by norm_num)).continuousOn
  have integrableRight := continuous_smul_integrable (stepDual_memL2 I P A self shifted h f initial a)
    smooth.continuous.continuousOn
  change Integrable (fun t => deriv θ t • pivot I (affineState I P A self shifted h f initial a t))
    (timeMeasure a (finish h a)) at integrableLeft
  rw [← integral_add integrableLeft integrableRight]
  rw [timeMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (start_le_finish h a)]
  change (∫ t in a..finish h a, F t) = _
  rw [boundary, affineState_after I P A self shifted h f initial a le_rfl, affineState_before I P A self shifted h f initial a le_rfl]

theorem boundary_formula (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • formPivot I (rightForm I P A self shifted h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, θ t • stepDual I P A self shifted h f initial a t ∂timeMeasure a (finish h a)) =
      θ (finish h a) • pivot I (state I P A self shifted h f initial n le_rfl) - θ a • pivot I initial -
        (∫ t, deriv θ t • defect I P A self shifted h f initial a t ∂timeMeasure a (finish h a)) := by
  have identity := affine_boundary_formula I P A self shifted h f initial a θ smooth
  have integrableA := continuous_smul_integrable
    ((pivot I).comp_memLp' (affineState_memL2 I P A self shifted h f initial a))
    (smooth.continuous_deriv (by norm_num)).continuousOn
  have integrableW := continuous_smul_integrable
    ((formPivot I).comp_memLp' (rightForm_memL2 I P A self shifted h f initial a))
    (smooth.continuous_deriv (by norm_num)).continuousOn
  have split : (∫ t, deriv θ t • defect I P A self shifted h f initial a t ∂timeMeasure a (finish h a)) =
      (∫ t, deriv θ t • pivot I (affineState I P A self shifted h f initial a t) ∂timeMeasure a (finish h a)) -
        (∫ t, deriv θ t • formPivot I (rightForm I P A self shifted h f initial a t) ∂timeMeasure a (finish h a)) := by
    simp_rw [defect, smul_sub]
    exact integral_sub integrableA integrableW
  rw [split]
  rw [← identity]
  abel

theorem defect_norm_le (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ V) (initial : X) (a t : ℝ) :
    ‖defect I P A self shifted h f initial a t‖ ≤
      ‖I‖ * ‖affineState I P A self shifted h f initial a t - I (rightForm I P A self shifted h f initial a t)‖ := by
  change ‖pivot I (affineState I P A self shifted h f initial a t) -
    pivot I (I (rightForm I P A self shifted h f initial a t))‖ ≤ _
  rw [← map_sub]
  exact pivot_norm_le I _

theorem defect_integral_bound (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ) :
    (∫ t, ‖defect I P A self shifted h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      ‖I‖ ^ 2 * (mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy h f n le_rfl / 2)) := by
  have estimate : (∫ t, ‖defect I P A self shifted h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      ∫ t, ‖I‖ ^ 2 * ‖affineState I P A self shifted h f initial a t - I (rightForm I P A self shifted h f initial a t)‖ ^ 2
        ∂timeMeasure a (finish h a) := by
    apply integral_mono ((defect_memL2 I P A self shifted h f initial a).integrable_norm_pow (by norm_num))
      (((mismatch_memL2 I P A self shifted h f initial a).integrable_norm_pow (by norm_num)).const_mul _)
    intro t
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (defect_norm_le I P A self shifted h f initial a t) 2
  rw [integral_const_mul] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_left (mismatch_bound I P A self shifted h f initial a) (sq_nonneg _))

theorem test_defect_bound (I : W →L[ℝ] X) (P : W →L[ℝ] V)
    (A : W →L[ℝ] StrongDual ℝ W) (self : ∀ w, A w w = ‖P w‖ ^ 2)
    (shifted : ∀ w, ‖w‖ ^ 2 ≤ ‖P w‖ ^ 2 + ‖I w‖ ^ 2) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ V) (initial : X) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    ‖∫ t, deriv θ t • defect I P A self shifted h f initial a t ∂timeMeasure a (finish h a)‖ ≤
      ‖I‖ * Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure a (finish h a)) *
        Real.sqrt (mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy h f n le_rfl / 2)) := by
  have scalar : MemLp (deriv θ) 2 (timeMeasure a (finish h a)) :=
    continuousOn_memL2 (smooth.continuous_deriv (by norm_num)).continuousOn
  have dual := defect_memL2 I P A self shifted h f initial a
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun t => norm_nonneg (deriv θ t)))
    (Eventually.of_forall (fun t => norm_nonneg (defect I P A self shifted h f initial a t)))
    (by simpa only [ENNReal.ofReal_ofNat] using scalar.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using dual.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at holder
  calc
    _ ≤ ∫ t, ‖deriv θ t • defect I P A self shifted h f initial a t‖ ∂timeMeasure a (finish h a) :=
      norm_integral_le_integral_norm _
    _ = ∫ t, ‖deriv θ t‖ * ‖defect I P A self shifted h f initial a t‖ ∂timeMeasure a (finish h a) := by
      simp only [norm_smul]
    _ ≤ _ := holder
    _ ≤ Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure a (finish h a)) *
        Real.sqrt (‖I‖ ^ 2 * (mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy h f n le_rfl / 2))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (defect_integral_bound I P A self shifted h f initial a))
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg I)]
      ring

end
end Navier.Semantics.FreeSurfaceHilbertTimeReconstruction
