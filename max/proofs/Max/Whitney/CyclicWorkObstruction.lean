import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cyclic kernel work and the sharp local leakage bound

For rows `wᵢ = gᵢ - gᵢ₊₁ + eᵢ`, the disjoint nonzero gradients let
their pairings serve as independent kernel coordinates. The finite model below
starts at those coordinates. The cavity assembly takes the scaled single-patch
pairings as inputs. The local error parameter bounds each signed coefficient
of a gradient in the adjoint. -/

namespace Max.CyclicWorkObstruction

open Finset

/-- The gradient contribution to signed work on the outgoing row at `i`.
The coordinates are the pairings against the separate patch gradients. -/
def kernelWork {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i - x (finRotate N i)

/-- Summation by parts in the declared row coordinates. -/
theorem kernel_pairing {N : ℕ} (x y : Fin N → ℝ) :
    ∑ i, y i * kernelWork x i =
      ∑ i, (y i - y ((finRotate N).symm i)) * x i := by
  simp only [kernelWork, mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    Equiv.sum_comp (finRotate N) (fun i => y ((finRotate N).symm i) * x i)

/-- An exact dual kills every gradient-coordinate work vector. -/
def ExactDual {N : ℕ} (y : Fin N → ℝ) : Prop :=
  ∀ x : Fin N → ℝ, ∑ i, y i * kernelWork x i = 0

theorem exactDual_iff_constant {n : ℕ} (y : Fin (n + 1) → ℝ) :
    ExactDual y ↔ ∀ i, y i = y 0 := by
  constructor
  · intro hy
    have hinv (j : Fin (n + 1)) : y j = y ((finRotate _).symm j) := by
      have h := hy (fun i => if i = j then 1 else 0)
      rw [kernel_pairing] at h
      simpa [mul_ite, sub_eq_zero] using h
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h := hinv (finRotate _ j.castSucc)
      have hrot : finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [Equiv.symm_apply_apply, hrot] at h
      exact h.trans ih
  · intro h x
    rw [kernel_pairing]
    exact sum_eq_zero fun i _ => by rw [h i, h ((finRotate _).symm i), sub_self, zero_mul]

theorem nonzero_exactDual_full_support {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy : ExactDual y) (hne : y ≠ 0) : ∀ i, y i ≠ 0 := by
  have hconst := (exactDual_iff_constant y).mp hy
  intro i hi
  apply hne
  funext j
  exact (hconst j).trans ((hconst i).symm.trans hi)

private def extend {N : ℕ} (b : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : k < N then b ⟨k, h⟩ else 0

private theorem extend_apply {N : ℕ} (b : Fin N → ℝ) (i : Fin N) : extend b i.val = b i := by
  simp [extend, i.isLt]

/-- The gauge used by the signed prefix solution has initial coordinate zero. -/
def signedPrefix {N : ℕ} (b : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(∑ k ∈ range i.val, extend b k)

theorem signedPrefix_solves {n : ℕ} (b : Fin (n + 1) → ℝ) (hb : ∑ i, b i = 0) :
    ∀ i, kernelWork (signedPrefix b) i = b i := by
  intro i
  by_cases h : i = Fin.last n
  · subst i
    have hsum : ∑ k ∈ range (n + 1), extend b k = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [extend_apply] using hb
    rw [sum_range_succ] at hsum
    have hlast : extend b n = b (Fin.last n) := extend_apply b (Fin.last n)
    simp only [kernelWork, finRotate_last, signedPrefix, Fin.val_last, Fin.val_zero,
      range_zero, sum_empty, neg_zero, sub_zero]
    linarith
  · simp only [kernelWork, signedPrefix, coe_finRotate_of_ne_last h, sum_range_succ,
      extend_apply]
    ring

theorem kernelWork_solvable_iff {n : ℕ} (b : Fin (n + 1) → ℝ) :
    (∃ x, ∀ i, kernelWork x i = b i) ↔ ∑ i, b i = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    calc
      ∑ i, b i = ∑ i, kernelWork x i := sum_congr rfl fun i _ => (hx i).symm
      _ = 0 := by simp only [kernelWork, sum_sub_distrib, Equiv.sum_comp, sub_self]
  · intro hb
    exact ⟨signedPrefix b, signedPrefix_solves b hb⟩

/-- Any prescribed signed work on a proper subset is realized by gradient coordinates.
The unobserved row absorbs the total imbalance. -/
theorem proper_subset_solvable {n : ℕ} (S : Finset (Fin (n + 1))) (hS : S ≠ univ)
    (b : Fin (n + 1) → ℝ) : ∃ x, ∀ i ∈ S, kernelWork x i = b i := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    exact hS (eq_univ_of_forall h)
  let corrected (i : Fin (n + 1)) := b i - if i = j then ∑ k, b k else 0
  have hz : ∑ i, corrected i = 0 := by simp [corrected, sum_sub_distrib]
  refine ⟨signedPrefix corrected, fun i hi => ?_⟩
  rw [signedPrefix_solves _ hz]
  have hij : i ≠ j := by rintro rfl; exact hj hi
  simp [corrected, hij]

/-- A run of `m` interior coefficients has zero coefficients at both adjacent rows. -/
structure BoundedRun (m : ℕ) (η : ℝ) (y : ℕ → ℝ) : Prop where
  left_zero : y 0 = 0
  right_zero : y (m + 1) = 0
  step : ∀ i < m + 1, |y (i + 1) - y i| ≤ η

/-- Integer distance of a row to the nearer zero endpoint of the run. -/
def tentHeight (m i : ℕ) : ℕ := min i (m + 1 - i)

private theorem interval_bound {m : ℕ} {η : ℝ} {y : ℕ → ℝ}
    (h : BoundedRun m η y) (a k : ℕ) (hk : a + k ≤ m + 1) :
    |y (a + k) - y a| ≤ η * (k : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h₁ := ih (by omega)
    have h₂ := h.step (a + k) (by omega)
    calc
      |y (a + (k + 1)) - y a| =
          |(y (a + k + 1) - y (a + k)) + (y (a + k) - y a)| := by
            rw [Nat.add_assoc]
            congr 1
            ring
      _ ≤ |y (a + k + 1) - y (a + k)| + |y (a + k) - y a| := abs_add_le ..
      _ ≤ η * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith

/-- The sharp pointwise envelope follows from adding the leakage increments
starting at each of the two zero rows. -/
theorem run_pointwise_bound {m i : ℕ} {η : ℝ} {y : ℕ → ℝ}
    (h : BoundedRun m η y) (hi : i ≤ m + 1) : |y i| ≤ η * (tentHeight m i : ℝ) := by
  have hl := interval_bound h 0 i (by omega)
  have hr := interval_bound h i (m + 1 - i) (by omega)
  simp only [Nat.zero_add, h.left_zero, sub_zero] at hl
  rw [show i + (m + 1 - i) = m + 1 by omega, h.right_zero, zero_sub, abs_neg] at hr
  unfold tentHeight
  rcases le_total i (m + 1 - i) with hle | hle
  · simpa only [min_eq_left hle] using hl
  · simpa only [min_eq_right hle] using hr

/-- Area of the unit-height-increment tent, summing interior rows `1,...,m`. -/
def tentArea (m : ℕ) : ℕ := ∑ k ∈ range m, tentHeight m (k + 1)

theorem run_sum_bound {m : ℕ} {η : ℝ} {y : ℕ → ℝ} (h : BoundedRun m η y) :
    |∑ k ∈ range m, y (k + 1)| ≤ η * (tentArea m : ℝ) := by
  calc
    _ ≤ ∑ k ∈ range m, |y (k + 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range m, η * (tentHeight m (k + 1) : ℝ) := by
      exact sum_le_sum fun k hk => run_pointwise_bound h (by have := mem_range.mp hk; omega)
    _ = η * (tentArea m : ℝ) := by simp [tentArea, mul_sum]

/-- The extremizer simultaneously realizes every pointwise envelope. -/
def tent (m : ℕ) (η : ℝ) (i : ℕ) : ℝ := η * (tentHeight m i : ℝ)

theorem tent_bounded (m : ℕ) {η : ℝ} (hη : 0 ≤ η) : BoundedRun m η (tent m η) := by
  refine ⟨by simp [tent, tentHeight], by simp [tent, tentHeight], ?_⟩
  intro i hi
  have hu : tentHeight m (i + 1) ≤ tentHeight m i + 1 := by unfold tentHeight; omega
  have hl : tentHeight m i ≤ tentHeight m (i + 1) + 1 := by unfold tentHeight; omega
  have hu' : (tentHeight m (i + 1) : ℝ) ≤ (tentHeight m i : ℝ) + 1 := by exact_mod_cast hu
  have hl' : (tentHeight m i : ℝ) ≤ (tentHeight m (i + 1) : ℝ) + 1 := by exact_mod_cast hl
  unfold tent
  rw [← mul_sub, abs_mul, abs_of_nonneg hη]
  have habs : |(tentHeight m (i + 1) : ℝ) - (tentHeight m i : ℝ)| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs hη

theorem tent_attains (m : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    |∑ k ∈ range m, tent m η (k + 1)| = η * (tentArea m : ℝ) := by
  have ht : ∑ k ∈ range m, tent m η (k + 1) = η * (tentArea m : ℝ) := by
    simp [tent, tentArea, mul_sum]
  rw [ht, abs_of_nonneg (mul_nonneg hη (Nat.cast_nonneg _))]

private theorem tentArea_add_two (m : ℕ) : tentArea (m + 2) = tentArea m + (m + 2) := by
  have first : tentHeight (m + 2) 1 = 1 := by unfold tentHeight; omega
  have last : tentHeight (m + 2) (m + 2) = 1 := by unfold tentHeight; omega
  have interior : ∀ k ∈ range m, tentHeight (m + 2) (k + 1 + 1) = tentHeight m (k + 1) + 1 := by
    intro k hk
    have := mem_range.mp hk
    unfold tentHeight
    omega
  unfold tentArea
  rw [sum_range_succ, sum_range_succ', first, last, sum_congr rfl interior, sum_add_distrib]
  simp
  omega

/-- Closed form for the sharp coefficient. Division here is natural-number floor division. -/
theorem tentArea_eq (m : ℕ) : tentArea m = (m + 1)^2 / 4 := by
  refine Nat.twoStepInduction (by decide) (by decide) (fun n ih _ => ?_) m
  rw [tentArea_add_two, ih, show (n + 2 + 1)^2 = (n + 1)^2 + (n + 2) * 4 by ring]
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < 4)]

/-- For disjoint kernel gradients with nonzero squared masses `q`, any required
pairing coordinate is realized by dividing its coefficient by that mass. -/
theorem realize_patch_coordinates {N : ℕ} (q x : Fin N → ℝ) (hq : ∀ i, q i ≠ 0) :
    ∃ c : Fin N → ℝ, ∀ i, q i * c i = x i := by
  exact ⟨fun i => x i / q i, fun i => by
    rw [mul_comm, div_mul_cancel₀ _ (hq i)]⟩

/-- Assembly for patch amplitudes `a`, given calibrated disjoint gradient and
test pairings `h*α` and `h*β` per unit amplitude. -/
def cavityWork {N : ℕ} (h α β : ℝ) (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  kernelWork (fun j => h * α * a j) i + h * β * a i

/-- All patch gradient work cancels in the global sum at arbitrary amplitudes. -/
theorem cavityWork_total {N : ℕ} (h α β : ℝ) (a : Fin N → ℝ) :
    ∑ i, cavityWork h α β a i = h * β * ∑ i, a i := by
  simp only [cavityWork, kernelWork, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    Equiv.sum_comp, sub_self, zero_add]

/-- A unit-amplitude cavity at each patch gives the identical signed row work `h*β`. -/
theorem replicated_cavity_work {N : ℕ} (h α β : ℝ) (i : Fin N) :
    cavityWork h α β (fun _ => 1) i = h * β := by simp [cavityWork, kernelWork]

/-- A single excited cavity has nonzero total work whenever `h*β ≠ 0`.
Arbitrary data on every proper subset are nevertheless matched by the kernel. -/
theorem single_cavity_obstruction {n : ℕ} (h α β : ℝ) (j : Fin (n + 1)) (hβ : h * β ≠ 0) :
    let b := cavityWork h α β (fun i => if i = j then 1 else 0)
    (¬ ∃ x, ∀ i, kernelWork x i = b i) ∧
      (∀ S : Finset (Fin (n + 1)), S ≠ univ → ∃ x, ∀ i ∈ S, kernelWork x i = b i) := by
  dsimp only
  constructor
  · rw [kernelWork_solvable_iff, cavityWork_total]
    simpa using hβ
  · exact fun S hS => proper_subset_solvable S hS _

/-- The row visited after `k` successive forward steps, including the first flanking zero. -/
def runRow {N : ℕ} (start : Fin N) (k : ℕ) : Fin N := (finRotate N)^[k] start

/-- The actual adjoint coefficient at the next gradient equals the increment
of the row multiplier along this run. -/
theorem runRow_step {N : ℕ} (start : Fin N) (k : ℕ) :
    (finRotate N).symm (runRow start (k + 1)) = runRow start k := by
  simp only [runRow, Function.iterate_succ_apply', Equiv.symm_apply_apply]

/-- Pairing against the replicated cavity source over the indicated run. The
leakage bound is on the signed coefficients of the separate patch gradients. -/
theorem replicated_cavity_run_bound {N m : ℕ} (start : Fin N) (h α β η : ℝ)
    (y : Fin N → ℝ) (hl : y start = 0) (hr : y (runRow start (m + 1)) = 0)
    (hleak : ∀ k < m + 1, let j := runRow start (k + 1)
      |y j - y ((finRotate N).symm j)| ≤ η) :
    |∑ k ∈ range m, y (runRow start (k + 1)) *
      cavityWork h α β (fun _ => 1) (runRow start (k + 1))| ≤
      |h * β| * (η * (((m + 1)^2 / 4 : ℕ) : ℝ)) := by
  have hrun : BoundedRun m η (fun k => y (runRow start k)) := by
    refine ⟨hl, hr, fun k hk => ?_⟩
    simpa only [runRow_step] using hleak k hk
  simp only [replicated_cavity_work, ← sum_mul, ← tentArea_eq]
  rw [abs_mul, mul_comm _ |h * β|]
  exact mul_le_mul_of_nonneg_left (run_sum_bound hrun) (abs_nonneg _)

/-- Any nonzero gradient leakage can give arbitrary signed work on an unbounded
kernel coordinate. The witness excites just the indicated gradient. -/
theorem nonzero_leakage_realizes {N : ℕ} (y : Fin N → ℝ) (j : Fin N)
    (hj : y j - y ((finRotate N).symm j) ≠ 0) (r : ℝ) :
    ∃ x, ∑ i, y i * kernelWork x i = r := by
  refine ⟨fun i => if i = j then r / (y j - y ((finRotate N).symm j)) else 0, ?_⟩
  rw [kernel_pairing]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [mul_comm, div_mul_cancel₀ _ hj]

private theorem tent_after {m i : ℕ} (η : ℝ) (hi : m + 1 ≤ i) : tent m η i = 0 := by
  simp [tent, tentHeight, Nat.sub_eq_zero_of_le hi]

private theorem tent_step_all (m : ℕ) {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    |tent m η (k + 1) - tent m η k| ≤ η := by
  by_cases hk : k < m + 1
  · exact (tent_bounded m hη).step k hk
  · simpa only [tent_after η (show m + 1 ≤ k + 1 by omega),
      tent_after η (show m + 1 ≤ k by omega), sub_zero, abs_zero] using hη

/-- Embed the extremizer on the actual ring, with zeros on all rows outside
`1,...,m`. The two flanks may be the same zero if only one row is omitted. -/
theorem ring_tent_sharp {n m : ℕ} (hm : m ≤ n) (η : ℝ) (hη : 0 ≤ η) (h α β : ℝ) :
    let y (i : Fin (n + 1)) := tent m η i.val
    (∀ i, i.val = 0 ∨ m < i.val → y i = 0) ∧
    (∀ i : Fin (n + 1), |y i - y ((finRotate _).symm i)| ≤ η) ∧
    |∑ i, y i * cavityWork h α β (fun _ => 1) i| =
      |h * β| * (η * (((m + 1)^2 / 4 : ℕ) : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases hi with hi | hi
    · rw [hi, (tent_bounded m hη).left_zero]
    · exact tent_after η hi
  · intro i
    obtain ⟨j, rfl⟩ := (finRotate (n + 1)).surjective i
    rw [Equiv.symm_apply_apply]
    by_cases hj : j = Fin.last n
    · subst j
      rw [finRotate_last, Fin.val_zero, Fin.val_last, (tent_bounded m hη).left_zero,
        ← tent_after η (Nat.succ_le_succ hm)]
      exact tent_step_all m hη n
    · rw [coe_finRotate_of_ne_last hj]
      exact tent_step_all m hη j.val
  · have hs : ∑ k ∈ range (m + 1), tent m η k = ∑ k ∈ range (n + 1), tent m η k :=
      sum_subset (range_mono (Nat.succ_le_succ hm)) (fun k _ hk => tent_after η (by
        simpa only [mem_range, not_lt] using hk))
    have hsum : |∑ i : Fin (n + 1), tent m η i.val| = η * (tentArea m : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range, ← hs, sum_range_succ', (tent_bounded m hη).left_zero,
        add_zero]
      exact tent_attains m hη
    simp only [replicated_cavity_work, ← sum_mul, ← tentArea_eq]
    rw [abs_mul, hsum, mul_comm]

/-- Patch length is 1/(2N) and each gradient has physical mass 3/N.
Multiplying the leakage field by N gives kernel pairing coordinates
3 times the differences and source energy 12. Dropping the kernel
leakage would give a false squared lower bound at least 1152/rho. -/
theorem bounded_source_leakage {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ)
    (rho : ℝ) (hrho : 0 < rho)
    (hstep : ∀ i, |y i - y ((finRotate N).symm i)| = 2 / N) (hunit : ∀ i, |y i| ≤ 1) :
    let delta := fun i => y i - y ((finRotate N).symm i)
    (3 / (N : ℝ)) * (∑ i, (delta i) ^ 2) = 12 / (N : ℝ) ^ 2 ∧
      (3 * (N : ℝ)) * (∑ i, (delta i) ^ 2) = 12 ∧
      (∑ i, y i * kernelWork (fun j => 3 * delta j) i) = 12 / N ∧
      (1152 / rho) * ((rho / (8 * (N : ℝ) ^ 3)) * (∑ i, (y i) ^ 2)) ≤
        (∑ i, y i * kernelWork (fun j => 3 * delta j) i) ^ 2 := by
  intro delta
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have square (i : Fin N) : (delta i) ^ 2 = (2 / (N : ℝ)) ^ 2 := by
    rw [← sq_abs (delta i), hstep i]
  have steps : (∑ i, (delta i) ^ 2) = 4 / (N : ℝ) := by
    simp only [square, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNreal.ne']
    ring
  have work : (∑ i, y i * kernelWork (fun j => 3 * delta j) i) = 12 / N := by
    rw [kernel_pairing]
    change (∑ i, delta i * (3 * delta i)) = _
    have term (i : Fin N) : delta i * (3 * delta i) = 3 * (delta i) ^ 2 := by ring
    simp only [term, ← mul_sum, steps]
    ring
  have coefficients : (∑ i, (y i) ^ 2) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin N, (1 : ℝ) ^ 2 :=
        sum_le_sum fun i _ => sq_le_sq.mpr (by simpa using hunit i)
      _ = N := by simp
  refine ⟨?_, ?_, work, ?_⟩
  · rw [steps]
    field_simp [hNreal.ne']
    norm_num
  · rw [steps]
    field_simp [hNreal.ne']
    norm_num
  · rw [work, ← mul_assoc]
    calc
      _ ≤ (1152 / rho * (rho / (8 * (N : ℝ) ^ 3))) * N :=
        mul_le_mul_of_nonneg_left coefficients (by positivity)
      _ = _ := by field_simp [hrho.ne', hNreal.ne']; ring

end Max.CyclicWorkObstruction
