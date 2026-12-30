import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.TraceCoordinates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The even recurrence in the coarse-cell lift of the first free trace coordinate.
The index `r` denotes the divided Legendre coefficient `d_(2r)/(4r+1)`. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MovingQuotient

open Finset Filter
open scoped Topology

/-- The physical mass in the `n` recurrence differences starting at index `m`. -/
def aMass (p : ℕ) (x : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ range n, (2 * (p : ℝ) + 1) / (4 * ((m + i : ℕ) : ℝ) + 3) *
    (x (m + i + 1) - x (m + i)) ^ 2

/-- The physical mass in `n` even `d` slots starting at index `m`. -/
def dMass (p : ℕ) (x : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ i ∈ range n, (4 * ((m + i : ℕ) : ℝ) + 1) / (2 * (p : ℝ) - 1) * x (m + i) ^ 2

private theorem den_pos {p : ℕ} (hp : 1 ≤ p) : 0 < 2 * (p : ℝ) - 1 := by
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

theorem aMass_nonneg (p : ℕ) (x : ℕ → ℝ) (m n : ℕ) : 0 ≤ aMass p x m n :=
  sum_nonneg fun i _ => by positivity

theorem dMass_nonneg {p : ℕ} (hp : 1 ≤ p) (x : ℕ → ℝ) (m n : ℕ) : 0 ≤ dMass p x m n := by
  have := den_pos hp
  exact sum_nonneg fun i _ => by positivity

private theorem sum_weights (m n : ℕ) :
    ∑ i ∈ range n, (4 * ((m + i : ℕ) : ℝ) + 3) = (n : ℝ) * (4 * m + 2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Cauchy-Schwarz for the actual reciprocal Legendre mass weights. -/
theorem displacement (p : ℕ) (x : ℕ → ℝ) (m n : ℕ) :
    (x (m + n) - x m) ^ 2 ≤ aMass p x m n * ((n : ℝ) * (4 * m + 2 * n + 1) /
      (2 * p + 1)) := by
  have ht : ∑ i ∈ range n, (x (m + i + 1) - x (m + i)) = x (m + n) - x m := by
    simpa only [Nat.add_zero, Nat.add_assoc] using sum_range_sub (fun i => x (m + i)) n
  rw [← ht, ← sum_weights, sum_div]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    positivity
  · intro i _
    positivity
  · intro i _
    apply le_of_eq
    field_simp

/-- Collect both neighbors of each interior slot while retaining both endpoint weights. -/
theorem neighbor_identity (x : ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ range n, (4 * ((m + i : ℕ) : ℝ) + 3) *
      (x (m + i) + x (m + i + 1)) ^ 2) +
    (∑ i ∈ range n, (4 * ((m + i : ℕ) : ℝ) + 3) *
      (x (m + i + 1) - x (m + i)) ^ 2) +
    2 * (4 * ((m + n : ℕ) : ℝ) + 3) * x (m + n) ^ 2 =
    4 * (∑ i ∈ range n, (4 * ((m + i + 1 : ℕ) : ℝ) + 1) * x (m + i + 1) ^ 2) +
    2 * (4 * (m : ℝ) + 3) * x m ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, Nat.add_succ]
    push_cast at ih ⊢
    linear_combination ih

/-- Weighted squared-coefficient telescope on an interval. The `d` mass excludes
the lower endpoint, whose separate contribution is explicit. -/
theorem square_telescope {p : ℕ} (hp : 1 ≤ p) (x : ℕ → ℝ) (m n : ℕ) :
    (x m ^ 2 - x (m + n) ^ 2) ^ 2 ≤ aMass p x m n *
      ((4 * (2 * (p : ℝ) - 1) * dMass p x (m + 1) n +
        2 * (4 * (m : ℝ) + 3) * x m ^ 2) / (2 * p + 1)) := by
  let W (i : ℕ) := 4 * ((m + i : ℕ) : ℝ) + 3
  let q (i : ℕ) := x (m + i) ^ 2 - x (m + i + 1) ^ 2
  let b (i : ℕ) := W i * (x (m + i) + x (m + i + 1)) ^ 2
  have htel : ∑ i ∈ range n, q i = x m ^ 2 - x (m + n) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; dsimp [q]; simp only [Nat.add_succ]; ring
  have hcs : (∑ i ∈ range n, q i) ^ 2 ≤ aMass p x m n *
      ∑ i ∈ range n, b i / (2 * (p : ℝ) + 1) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _
      positivity
    · intro i _
      dsimp [b, W]
      positivity
    · intro i _
      dsimp [q, b, W]
      apply le_of_eq
      field_simp
      ring
  have hd : (2 * (p : ℝ) - 1) * dMass p x (m + 1) n =
      ∑ i ∈ range n, (4 * ((m + i + 1 : ℕ) : ℝ) + 1) * x (m + i + 1) ^ 2 := by
    rw [dMass, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show m + 1 + i = m + i + 1 by omega]
    field_simp [(den_pos hp).ne']
  have hb : ∑ i ∈ range n, b i ≤ 4 * ((2 * (p : ℝ) - 1) * dMass p x (m + 1) n) +
      2 * (4 * (m : ℝ) + 3) * x m ^ 2 := by
    rw [hd, ← neighbor_identity]
    have hsum : 0 ≤ ∑ i ∈ range n, W i * (x (m + i + 1) - x (m + i)) ^ 2 :=
      sum_nonneg fun i _ => by dsimp [W]; positivity
    dsimp [b, W] at *
    linarith [show 0 ≤ 2 * (4 * ((m + n : ℕ) : ℝ) + 3) * x (m + n) ^ 2 by positivity]
  rw [htel, ← sum_div] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (aMass_nonneg ..))
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [mul_assoc] using hb

private theorem dMass_head {p : ℕ} (x : ℕ → ℝ) (m n : ℕ) :
    dMass p x m (n + 1) =
      (4 * (m : ℝ) + 1) / (2 * (p : ℝ) - 1) * x m ^ 2 + dMass p x (m + 1) n := by
  simp only [dMass, sum_range_succ', Nat.add_zero]
  ac_rfl

/-- On the full even chain the remaining endpoint correction is `2 x₀²/(2p+1)`. -/
theorem square_telescope_from_zero {p : ℕ} (hp : 1 ≤ p) (x : ℕ → ℝ) (n : ℕ) :
    (x 0 ^ 2 - x n ^ 2) ^ 2 ≤ aMass p x 0 n *
      ((4 * (2 * (p : ℝ) - 1) * dMass p x 0 (n + 1) + 2 * x 0 ^ 2) / (2 * p + 1)) := by
  have h := square_telescope hp x 0 n
  simp only [Nat.cast_zero, mul_zero, zero_add] at h
  rw [dMass_head]
  convert h using 1
  simp only [Nat.cast_zero, mul_zero, zero_add]
  field_simp [(den_pos hp).ne']
  ring

/-- On a tail with all later slots zero the lower endpoint alone can supply the telescope. -/
theorem tail_endpoint_control :
    let x : ℕ → ℝ := fun r => if r = 1 then 1 else 0
    (x 1 ^ 2 - x 2 ^ 2) ^ 2 >
      aMass 8 x 1 1 * (4 * (2 * 8 - 1) * dMass 8 x 2 1 / (2 * 8 + 1)) := by
  norm_num [aMass, dMass]

/-- Dropping the initial endpoint term in the collected neighbor estimate fails
already for the four values `1, 1/2, 1/4, 0`. -/
theorem neighbor_endpoint_control :
    let x : ℕ → ℝ := fun r => if r < 3 then (1 / 2 : ℝ) ^ r else 0
    (∑ i ∈ range 3, (4 * (i : ℝ) + 3) * (x i + x (i + 1)) ^ 2) >
      4 * ∑ i ∈ range 4, (4 * (i : ℝ) + 1) * x i ^ 2 := by
  norm_num [sum_range_succ]

private theorem aMass_mono (p : ℕ) (x : ℕ → ℝ) (m : ℕ) {i j : ℕ} (h : i ≤ j) :
    aMass p x m i ≤ aMass p x m j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

private theorem dMass_mono {p : ℕ} (hp : 1 ≤ p) (x : ℕ → ℝ) (m : ℕ) {i j : ℕ} (h : i ≤ j) :
    dMass p x m i ≤ dMass p x m j := by
  have := den_pos hp
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

/-- A lift with recurrence mass at most two cannot shed its unit divided coefficient
before the square-root scale. -/
theorem half_le_of_bounded_mass {p n r : ℕ} (x : ℕ → ℝ) (hx : x 0 = 1)
    (hA : aMass p x 0 n ≤ 2) (hr : r ≤ n) (hs : 16 * r ^ 2 ≤ p) : 1 / 2 ≤ x r := by
  have h := displacement p x 0 r
  simp only [zero_add, Nat.cast_zero, mul_zero, hx] at h
  have hA' := (aMass_mono p x 0 hr).trans hA
  have hs' : 16 * (r : ℝ) ^ 2 ≤ p := by exact_mod_cast hs
  have hsq : (x r - 1) ^ 2 ≤ 1 / 4 := by
    refine h.trans ((mul_le_mul_of_nonneg_right hA' (by positivity)).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp
      positivity
    · have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hpos
      nlinarith [mul_nonneg (sub_nonneg.2 h₁) (show 0 ≤ (r : ℝ) by positivity)]
  nlinarith [sq_nonneg (x r - 1 / 2)]

private theorem even_weights (m n : ℕ) :
    ∑ i ∈ range n, (4 * ((m + i : ℕ) : ℝ) + 1) = (n : ℝ) * (4 * m + 2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Mass beyond index `2R`, measured only through index `2M`. -/
theorem square_scale_tail {p n R M : ℕ} (hp : 1 ≤ p) (x : ℕ → ℝ) (hx : x 0 = 1)
    (hA : aMass p x 0 n ≤ 2) (hRM : R ≤ M) (hMn : M ≤ n) (hMp : 16 * M ^ 2 ≤ p) :
    (((M : ℝ) + 1) * (2 * M + 1) - (R + 1) * (2 * R + 1)) / (4 * (2 * p - 1)) ≤
      dMass p x (R + 1) (M - R) := by
  have hden := den_pos hp
  have hnum : (((M : ℝ) + 1) * (2 * M + 1) - (R + 1) * (2 * R + 1)) =
      ∑ i ∈ range (M - R), (4 * ((R + 1 + i : ℕ) : ℝ) + 1) := by
    rw [even_weights]
    push_cast [Nat.cast_sub hRM]
    ring
  rw [hnum, sum_div]
  apply sum_le_sum
  intro i hi
  have hle : R + 1 + i ≤ M := by have := mem_range.mp hi; omega
  have hsmall : 16 * (R + 1 + i) ^ 2 ≤ p := le_trans (by gcongr) hMp
  have hx' := half_le_of_bounded_mass x hx hA (hle.trans hMn) hsmall
  have hxs : 1 / 4 ≤ x (R + 1 + i) ^ 2 := by nlinarith [sq_nonneg (x (R + 1 + i) - 1 / 2)]
  calc
    _ = ((4 * ((R + 1 + i : ℕ) : ℝ) + 1) / (2 * (p : ℝ) - 1)) * (1 / 4) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hxs (by positivity)

/-- Beyond any fixed cutoff the even `d` tail already contains `1/128` raw mass in
a unit-quotient lift of mass at most two, at the explicit reported onset. -/
theorem finite_escape {p R : ℕ} (x : ℕ → ℝ) (hx : x 0 = 1)
    (hA : aMass p x 0 ((p - 1) / 2) ≤ 2) (hon : (8 * R + 12) ^ 2 ≤ p) :
    1 / 128 ≤ dMass p x (R + 1) (p.sqrt / 4 - R) := by
  let M := p.sqrt / 4
  have hlow := (Nat.le_sqrt').2 hon
  have hRM : 2 * R + 3 ≤ M := by dsimp [M]; omega
  have hMp : 16 * M ^ 2 ≤ p := by
    have h : 4 * M ≤ p.sqrt := by dsimp [M]; omega
    calc
      16 * M ^ 2 = (4 * M) ^ 2 := by ring
      _ ≤ p.sqrt ^ 2 := by gcongr
      _ ≤ p := Nat.sqrt_le' p
  have hMn : M ≤ (p - 1) / 2 := by
    have := Nat.sqrt_le_self p
    dsimp [M]
    omega
  have hp : 1 ≤ p := by nlinarith only [hon, Nat.zero_le R]
  have htail := square_scale_tail hp x hx hA (R := R) (M := M) (by omega) hMn hMp
  refine le_trans ?_ htail
  apply (le_div_iff₀ (mul_pos (by norm_num) (den_pos hp))).2
  have hhigh : p < (4 * (M + 1)) ^ 2 := by
    apply (Nat.lt_succ_sqrt' p).trans_le
    have h : p.sqrt.succ ≤ 4 * (M + 1) := by dsimp [M]; omega
    gcongr
  have hhigh' : (p : ℝ) < (4 * ((M : ℝ) + 1)) ^ 2 := by exact_mod_cast hhigh
  have hRM' : 2 * (R : ℝ) + 3 ≤ M := by exact_mod_cast hRM
  nlinarith [mul_nonneg (sub_nonneg.mpr hRM')
    (show 0 ≤ (M : ℝ) + 2 * R + 3 by positivity),
    show 0 ≤ (R : ℝ) by positivity]

/-- A rational comparison profile. Each step divides by one plus the reciprocal
recurrence weight. -/
def comparison (p : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 fun r previous =>
    (2 * (p : ℝ) + 1) / ((2 * p + 1) + (4 * (r : ℝ) + 3)) * previous

private theorem comparison_succ (p r : ℕ) :
    comparison p (r + 1) =
      (2 * (p : ℝ) + 1) / ((2 * p + 1) + (4 * (r : ℝ) + 3)) * comparison p r := rfl

private theorem comparison_pos (p r : ℕ) : 0 < comparison p r := by
  induction r with
  | zero => norm_num [comparison]
  | succ r ih => rw [comparison_succ]; positivity

private theorem comparison_antitone (p : ℕ) : Antitone (comparison p) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [comparison_succ]
  apply mul_le_of_le_one_left (comparison_pos p i).le
  rw [div_le_one (by positivity)]
  linarith [show 0 ≤ (i : ℝ) by positivity]

private theorem comparison_step (p r : ℕ) :
    (2 * (p : ℝ) + 1) * (comparison p r - comparison p (r + 1)) =
      (4 * (r : ℝ) + 3) * comparison p (r + 1) := by
  rw [comparison_succ]
  field_simp
  ring

private theorem comparison_weight (p r : ℕ) :
    (2 * (p : ℝ) + 1) * ((2 * (p : ℝ) + 1) / (4 * (r : ℝ) + 3) *
      (comparison p (r + 1) - comparison p r) ^ 2) =
      (4 * (r : ℝ) + 3) * comparison p (r + 1) ^ 2 := by
  have hs := congrArg (fun z : ℝ => z ^ 2) (comparison_step p r)
  field_simp
  linear_combination hs

/-- Exact energy balance for the comparison profile, including its terminal value. -/
theorem comparison_balance (p n : ℕ) :
    2 * aMass p (comparison p) 0 n +
    (∑ i ∈ range n, (comparison p (i + 1) - comparison p i) ^ 2) +
    comparison p n ^ 2 = 1 := by
  induction n with
  | zero => norm_num [aMass, comparison]
  | succ n ih =>
    simp only [aMass, sum_range_succ, zero_add] at ih ⊢
    have hstep : 2 * ((2 * (p : ℝ) + 1) / (4 * (n : ℝ) + 3) *
        (comparison p (n+1) - comparison p n) ^ 2) +
        (comparison p (n+1) - comparison p n) ^ 2 + comparison p (n+1) ^ 2 =
        comparison p n ^ 2 := by
      field_simp
      linear_combination -2 * (comparison p (n+1) - comparison p n) * comparison_step p n
    linarith only [ih, hstep]

private theorem comparison_a_le (p n : ℕ) : aMass p (comparison p) 0 n ≤ 1 / 2 := by
  have hn : 0 ≤ ∑ i ∈ range n, (comparison p (i + 1) - comparison p i) ^ 2 :=
    sum_nonneg fun i _ => sq_nonneg _
  linarith [comparison_balance p n, sq_nonneg (comparison p n)]

private theorem comparison_weight_sum (p n : ℕ) :
    ∑ i ∈ range n, (4 * (i : ℝ) + 3) * comparison p (i + 1) ^ 2 =
      (2 * (p : ℝ) + 1) * aMass p (comparison p) 0 n := by
  simp only [aMass, zero_add, mul_sum, comparison_weight]

private theorem comparison_d_identity {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (2 * (p : ℝ) - 1) * dMass p (comparison p) 0 (n + 1) =
      1 + (2 * (p : ℝ) + 1) * aMass p (comparison p) 0 n +
        2 * ∑ i ∈ range n, comparison p (i + 1) ^ 2 := by
  rw [← comparison_weight_sum, dMass_head, dMass, mul_add, mul_sum, mul_sum]
  have hterm (i : ℕ) :
      (2 * (p : ℝ) - 1) * ((4 * ((1 + i : ℕ) : ℝ) + 1) / (2 * p - 1) *
        comparison p (1 + i) ^ 2) =
      (4 * (i : ℝ) + 3) * comparison p (i + 1) ^ 2 + 2 * comparison p (i + 1) ^ 2 := by
    rw [Nat.add_comm 1 i]
    push_cast
    field_simp [(den_pos hp).ne']
    ring
  simp only [Nat.cast_zero, mul_zero, zero_add, show comparison p 0 = 1 by rfl,
    one_pow, mul_one, hterm, sum_add_distrib, mul_one_div_cancel (den_pos hp).ne']
  ring

private theorem comparison_unweighted_sum {p k n : ℕ} (hk : k ≤ n) :
    ∑ i ∈ range n, comparison p (i + 1) ^ 2 ≤
      k + ((2 * (p : ℝ) + 1) / 2) / (4 * (k : ℝ) + 3) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hhead : ∑ i ∈ range k, comparison p (i + 1) ^ 2 ≤ k := by
    calc
      _ ≤ ∑ _i ∈ range k, (1 : ℝ) := sum_le_sum fun i _ =>
        by simpa [show comparison p 0 = 1 by rfl] using
          (pow_le_pow_left₀ (comparison_pos p (i+1)).le
            (comparison_antitone p (Nat.zero_le (i+1))) 2)
      _ = _ := by simp
  have htail : (4 * (k : ℝ) + 3) * (∑ i ∈ range l, comparison p (k + i + 1) ^ 2) ≤
      (2 * (p : ℝ) + 1) / 2 := by
    calc
      _ ≤ ∑ i ∈ range l, (4 * ((k + i : ℕ) : ℝ) + 3) * comparison p (k + i + 1) ^ 2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        gcongr
        exact_mod_cast Nat.le_add_right k i
      _ ≤ ∑ i ∈ range (k + l), (4 * (i : ℝ) + 3) * comparison p (i + 1) ^ 2 := by
        rw [sum_range_add]
        exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)
      _ ≤ _ := by
        rw [comparison_weight_sum, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa using comparison_a_le p (k + l)) (by positivity)
  rw [sum_range_add]
  apply add_le_add hhead
  apply (le_div_iff₀ (by positivity)).2
  linarith only [htail]

private theorem comparison_last {p n : ℕ} (hn : 1 ≤ n) (hp : p ≤ 2 * n + 2) :
    (2 * (p : ℝ) + 1) * comparison p n ^ 2 ≤ 16 := by
  have hm : (n : ℝ) * (2 * n + 1) * comparison p n ^ 2 ≤ (2 * (p : ℝ) + 1) / 2 := by
    calc
      _ = ∑ i ∈ range n, (4 * (i : ℝ) + 3) * comparison p n ^ 2 := by
        rw [← sum_mul]
        congr 1
        simpa using (sum_weights 0 n).symm
      _ ≤ ∑ i ∈ range n, (4 * (i : ℝ) + 3) * comparison p (i + 1) ^ 2 := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (comparison_pos p n).le (comparison_antitone p (mem_range.mp hi)) 2)
          (by positivity)
      _ ≤ _ := by
        rw [comparison_weight_sum]
        linarith [mul_le_mul_of_nonneg_left (comparison_a_le p n)
          (show 0 ≤ 2 * (p : ℝ) + 1 by positivity)]
  have hp' : (p : ℝ) ≤ 2 * n + 2 := by exact_mod_cast hp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (2 * (p : ℝ) + 1) ^ 2 ≤ 32 * (n : ℝ) * (2 * n + 1) := by
    have h : (2 * (p : ℝ) + 1) ^ 2 ≤ (4 * (n : ℝ) + 5) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (n : ℝ) + 1 by positivity)]
  apply le_of_mul_le_mul_left (a := 2 * (p : ℝ) + 1) _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (comparison p n))]

/-- Index of the final even divided coefficient. -/
def lastIndex (p : ℕ) : ℕ := (p - 1) / 2

/-- Coarse mass of the even comparison lift. The corner is present at even degrees. -/
def trialMass (p : ℕ) : ℝ :=
  aMass p (comparison p) 0 (lastIndex p) + dMass p (comparison p) 0 (lastIndex p + 1) +
    if p % 2 = 0 then (2 * (p : ℝ) + 1) / (2 * p - 1) * comparison p (lastIndex p) ^ 2 else 0

/-- Finite upper comparison with a freely chosen splitting index `k`. -/
theorem trialMass_upper {p k : ℕ} (hp : 4 ≤ p) (hk : k ≤ lastIndex p) :
    trialMass p ≤ 1 + (2 * (k : ℝ) + 18 + (2 * (p : ℝ) + 1) / (4 * k + 3)) /
      (2 * p - 1) := by
  let n := lastIndex p
  have hpos := den_pos (p := p) (by omega)
  have ha := comparison_a_le p n
  have hd := comparison_d_identity (p := p) (by omega) n
  have hu := comparison_unweighted_sum (p := p) hk
  change _ ≤ (k : ℝ) + _ at hu
  have hc := comparison_last (p := p) (n := n) (by dsimp [n, lastIndex]; omega)
    (by dsimp [n, lastIndex]; omega)
  have hcorner : (if p % 2 = 0 then
        (2 * (p : ℝ) + 1) / (2 * p - 1) * comparison p n ^ 2 else 0) ≤
        (16 : ℝ) / (2 * (p : ℝ) - 1) := by
    split_ifs
    · rw [div_mul_eq_mul_div]
      exact (div_le_div_iff_of_pos_right hpos).2 hc
    · positivity
  change aMass p _ 0 n + dMass p _ 0 (n+1) + (if _ then _ else _) ≤ _
  apply le_trans (add_le_add_right hcorner _)
  apply (le_of_mul_le_mul_left (a := 2 * (p : ℝ) - 1) · hpos)
  simp only [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one]
  change (∑ i ∈ range n, comparison p (i + 1) ^ 2) ≤ _ at hu
  have hak := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4 * (p : ℝ) by positivity)
  linear_combination hd + 2 * hu + hak

/-- This admissible comparison has mass at most two at all degrees from 64 onwards. -/
theorem trialMass_le_two {p : ℕ} (hp : 64 ≤ p) : trialMass p ≤ 2 := by
  have hb := trialMass_upper (p := p) (k := 0) (by omega) (Nat.zero_le _)
  have hp' : (64 : ℝ) ≤ p := by exact_mod_cast hp
  refine hb.trans ?_
  norm_num only [Nat.cast_zero, mul_zero, zero_add]
  rw [show 1 + (18 + (2 * (p : ℝ) + 1) / 3) / (2 * p - 1) ≤ 2 ↔
    (18 + (2 * (p : ℝ) + 1) / 3) / (2 * p - 1) ≤ 1 by constructor <;> intro h <;> linarith]
  apply (div_le_iff₀ (den_pos (by omega))).2
  linarith

/-- The comparison costs at most `1 + ε` eventually, for every positive `ε`. -/
theorem trialMass_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, trialMass p ≤ 1 + ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (k : ℝ) + 18) / ε + 1)
  filter_upwards [eventually_ge_atTop (max (2 * k + 4) N)] with p hp
  have hpN : N ≤ p := le_trans (le_max_right ..) hp
  have hp' : 2 * k + 4 ≤ p := le_trans (le_max_left ..) hp
  have hb := trialMass_upper (p := p) (k := k) (by omega) (by dsimp [lastIndex]; omega)
  refine hb.trans (add_le_add (le_refl 1) ?_)
  apply (div_le_iff₀ (den_pos (by omega))).2
  have hk' := (div_lt_iff₀ hε).mp hk
  have hN' : (2 * (k : ℝ) + 18) / ε < (p : ℝ) - 1 := by
    have : (N : ℝ) ≤ p := by exact_mod_cast hpN
    linarith
  have hlarge := (div_lt_iff₀ hε).mp hN'
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have htail : (2 * (p : ℝ) + 1) / (4 * k + 3) ≤ ε * p := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hk'.le (show 0 ≤ 4 * (p : ℝ) by positivity),
      mul_nonneg hε.le (show 0 ≤ (p : ℝ) by positivity), hp4]
  linarith only [hlarge, htail]

/-- Divided even coefficients of a raw coarse `d` strip. -/
def divided (d : ℕ → ℝ) (r : ℕ) : ℝ := d (2 * r) / (4 * (r : ℝ) + 1)

/-- Coarse `a` and `d` physical mass slots in increasing Legendre coordinates. -/
def coarsePairMass (p : ℕ) (a d : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range p, a j ^ 2 / ((2 * (p : ℝ) + 1) * (2 * (j : ℝ) + 1))) +
    ∑ j ∈ range p, d j ^ 2 / ((2 * (p : ℝ) - 1) * (2 * (j : ℝ) + 1))

/-- Interior bubble rows of the coarse `a,d` strip in the original indices. -/
def Recurrence (p : ℕ) (a d : ℕ → ℝ) : Prop :=
  ∀ j, j + 2 < p → a (j + 1) / (2 * (p : ℝ) + 1) =
    d (j + 2) / (2 * ((j + 2 : ℕ) : ℝ) + 1) - d j / (2 * (j : ℝ) + 1)

private theorem sum_sample_le {g : ℕ → ℕ} (hg : Function.Injective g) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) {p n : ℕ} (h : ∀ i < n, g i < p) :
    ∑ i ∈ range n, f (g i) ≤ ∑ j ∈ range p, f j := by
  rw [← sum_image (f := f) (g := g) (fun _ _ _ _ he => hg he)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hf j)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (h i (mem_range.mp hi))

/-- The raw coarse coefficient mass contains both selected channels with their physical
weights whenever the interior bubble rows hold. Other coefficients are unrestricted. -/
theorem channelMass_le_coarsePairMass {p : ℕ} (hp : 1 ≤ p) (a d : ℕ → ℝ)
    (hrec : Recurrence p a d) :
    aMass p (divided d) 0 (lastIndex p) + dMass p (divided d) 0 (lastIndex p + 1) ≤
      coarsePairMass p a d := by
  have hd := den_pos hp
  apply add_le_add
  · have hraw (i : ℕ) (hi : i < lastIndex p) :
        (2 * (p : ℝ) + 1) / (4 * (i : ℝ) + 3) *
          (divided d (i + 1) - divided d i) ^ 2 =
        a (2*i+1) ^ 2 / ((2 * (p : ℝ) + 1) * (2 * ((2*i+1 : ℕ) : ℝ) + 1)) := by
      have h := hrec (2*i) (by dsimp [lastIndex] at hi; omega)
      have he : divided d (i + 1) - divided d i = a (2*i+1) / (2 * (p : ℝ) + 1) := by
        unfold divided
        rw [show 2*(i+1) = 2*i + 2 by omega, h]
        push_cast
        ring
      rw [he]
      push_cast
      field_simp
      ring
    simp only [aMass, zero_add]
    rw [sum_congr rfl (fun i hi => hraw i (mem_range.mp hi))]
    apply sum_sample_le (g := fun i => 2*i+1) (fun i j h => by dsimp at h; omega)
      (fun j => a j ^ 2 / ((2 * (p : ℝ) + 1) * (2 * (j : ℝ) + 1)))
      (fun j => by positivity)
    intro i hi
    dsimp [lastIndex] at hi
    omega
  · simp only [dMass, zero_add, divided]
    have hraw (i : ℕ) : (4 * (i : ℝ) + 1) / (2 * (p : ℝ) - 1) *
        (d (2*i) / (4 * (i : ℝ) + 1)) ^ 2 =
        d (2*i) ^ 2 / ((2 * (p : ℝ) - 1) * (2 * ((2*i : ℕ) : ℝ) + 1)) := by
      push_cast
      field_simp
      ring
    simp_rw [hraw]
    apply sum_sample_le (g := fun i => 2*i) (fun i j h => by dsimp at h; omega)
      (fun j => d j ^ 2 / ((2 * (p : ℝ) - 1) * (2 * (j : ℝ) + 1)))
      (fun j => by positivity)
    intro i hi
    dsimp [lastIndex] at hi
    omega

/-- A coarse lift of the unit raw load with total mass at most two carries at least
`1/256` of its mass beyond every fixed cutoff at the stated onset. -/
theorem raw_lift_normalized_escape {p R : ℕ} (a d : ℕ → ℝ) (hrec : Recurrence p a d)
    (hd : d 0 = 1) {E : ℝ} (hE : coarsePairMass p a d ≤ E) (hpos : 0 < E) (hb : E ≤ 2)
    (hon : (8 * R + 12) ^ 2 ≤ p) :
    1 / 256 ≤ dMass p (divided d) (R + 1) (p.sqrt / 4 - R) / E := by
  have hp : 1 ≤ p := by nlinarith only [hon, Nat.zero_le R]
  have hm := (channelMass_le_coarsePairMass hp a d hrec).trans (hE.trans hb)
  have htail := finite_escape (R := R) (divided d) (by simp [divided, hd]) (by
    change aMass p (divided d) 0 (lastIndex p) ≤ 2
    linarith [dMass_nonneg hp (divided d) 0 (lastIndex p + 1)]) hon
  apply (le_div_iff₀ hpos).2
  linarith only [htail, hb]

private theorem dMass_add (p : ℕ) (x : ℕ → ℝ) (m n : ℕ) :
    dMass p x 0 (m+n) = dMass p x 0 m + dMass p x m n := by
  simp [dMass, sum_range_add]

private theorem aMass_add (p : ℕ) (x : ℕ → ℝ) (m n : ℕ) :
    aMass p x 0 (m+n) = aMass p x 0 m + aMass p x m n := by
  simp [aMass, sum_range_add]

/-- A bounded even `d` mass has a small endpoint in the distant quarter of the
available degree range. -/
theorem exists_small_endpoint {p : ℕ} (hp : 8 ≤ p) (x : ℕ → ℝ)
    (hD : dMass p x 0 (lastIndex p + 1) ≤ 2) :
    ∃ r, (p + 3) / 4 ≤ r ∧ r ≤ lastIndex p ∧ x r ^ 2 ≤ 32 / (p : ℝ) := by
  let m := (p + 3) / 4
  let n := lastIndex p + 1 - m
  have hlen : m + n = lastIndex p + 1 := by dsimp [m, n, lastIndex]; omega
  have hcount : p ≤ 8 * n := by dsimp [m, n, lastIndex]; omega
  have hnon : 0 < n := by omega
  have hm : p ≤ 4 * m := by dsimp [m]; omega
  have hden := den_pos (p := p) (by omega)
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  by_contra! he
  have hall (i : ℕ) (hi : i < n) :
      16 / (p : ℝ) < (4 * ((m + i : ℕ) : ℝ) + 1) / (2 * (p : ℝ) - 1) * x (m+i) ^ 2 := by
    have hx := he (m+i) (by change m ≤ m+i; omega) (by omega)
    have hw : (1 / 2 : ℝ) ≤ (4 * ((m + i : ℕ) : ℝ) + 1) / (2 * (p : ℝ) - 1) := by
      apply (le_div_iff₀ hden).2
      have h : (p : ℝ) ≤ 4 * m := by exact_mod_cast hm
      push_cast
      linarith [show 0 ≤ (i : ℝ) by positivity]
    calc
      _ = (1/2 : ℝ) * (32 / (p : ℝ)) := by ring
      _ < _ := mul_lt_mul_of_pos_left hx (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have hsum : (∑ _i ∈ range n, 16 / (p : ℝ)) < dMass p x m n :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hnon.ne') fun i hi => hall i (mem_range.mp hi)
  have hcnt : (p : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast hcount
  have hlo : 2 ≤ ∑ _i ∈ range n, 16 / (p : ℝ) := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hpos).2
    linarith
  rw [← hlen, dMass_add] at hD
  linarith [dMass_nonneg (p := p) (by omega) x 0 m]

/-- A finite bound on the total even energy and on the imbalance of its two channels.
The correction term comes from the unit divided coefficient at zero. -/
theorem even_energy_imbalance {p : ℕ} (hp : 64 ≤ p) (x : ℕ → ℝ) (hx : x 0 = 1)
    (hD : dMass p x 0 (lastIndex p + 1) ≤ 2) :
    let A := aMass p x 0 (lastIndex p)
    let D := dMass p x 0 (lastIndex p + 1)
    (1 - 32 / (p : ℝ)) ^ 2 + (A - D) ^ 2 ≤ (A + D) ^ 2 + 2 * A / (2 * p + 1) := by
  dsimp only
  obtain ⟨r, _, hr, hend⟩ := exists_small_endpoint (p := p) (by omega) x hD
  have h := square_telescope_from_zero (p := p) (by omega) x r
  rw [hx, one_pow, mul_one] at h
  have hp' : (64 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : 0 ≤ 1 - 32 / (p : ℝ) := by
    have : (32 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  have hleft := pow_le_pow_left₀ hs (show 1 - 32 / (p : ℝ) ≤ 1 - x r ^ 2 by linarith) 2
  have ha := aMass_mono p x 0 hr
  have hd := dMass_mono (p := p) (by omega) x 0 (Nat.succ_le_succ hr)
  have hd₀ := dMass_nonneg (p := p) (by omega) x 0 (lastIndex p+1)
  have hden := den_pos (p := p) (by omega)
  have hrhs : (4 * (2 * (p : ℝ) - 1) * dMass p x 0 (r+1) + 2) / (2 * p + 1) ≤
      4 * dMass p x 0 (lastIndex p+1) + 2 / (2 * p + 1) := by
    apply (div_le_iff₀ (by positivity)).2
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * (2 * (p : ℝ) - 1) by positivity)]
  have hall := hleft.trans (h.trans (mul_le_mul ha hrhs (by
    have := dMass_nonneg (p := p) (by omega) x 0 (r+1)
    positivity) (aMass_nonneg ..)))
  linear_combination hall

/-- Every bounded unit lift obeys an order-`1/p` lower mass estimate. -/
theorem even_mass_lower {p : ℕ} (hp : 64 ≤ p) (x : ℕ → ℝ) (hx : x 0 = 1)
    (hE : aMass p x 0 (lastIndex p) + dMass p x 0 (lastIndex p+1) ≤ 2) :
    1 - 64 / (p : ℝ) - 4 / (2 * p + 1) ≤
      aMass p x 0 (lastIndex p) + dMass p x 0 (lastIndex p+1) := by
  let A := aMass p x 0 (lastIndex p)
  let D := dMass p x 0 (lastIndex p+1)
  have hA : 0 ≤ A := aMass_nonneg ..
  have hD : 0 ≤ D := dMass_nonneg (by omega) ..
  change A + D ≤ 2 at hE
  have h := even_energy_imbalance hp x hx (show D ≤ 2 by linarith)
  change _ + (A-D)^2 ≤ (A+D)^2 + 2*A/(2*(p:ℝ)+1) at h
  change _ ≤ A + D
  by_cases h₁ : A + D ≤ 1
  · have hsmall : (A+D)^2 ≤ A+D := by
      nlinarith [mul_nonneg (add_nonneg hA hD) (sub_nonneg.mpr h₁)]
    have hc : 2*A/(2*(p:ℝ)+1) ≤ 4/(2*(p:ℝ)+1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hfirst : 1 - 64 / (p : ℝ) ≤ (1 - 32 / (p : ℝ)) ^ 2 := by
      linear_combination sq_nonneg ((32 : ℝ) / p)
    linarith only [hfirst, h, hsmall, hc, sq_nonneg (A-D)]
  · linarith [show 0 ≤ (64 : ℝ)/p by positivity, show 0 ≤ 4/(2*(p:ℝ)+1) by positivity]

private def evenValue (x : ℕ → ℝ) (j : ℕ) : ℝ := if j % 2 = 0 then x (j / 2) else 0

private theorem evenValue_even (x : ℕ → ℝ) (i : ℕ) : evenValue x (2*i) = x i := by
  simp [evenValue]

private theorem evenValue_odd (x : ℕ → ℝ) (i : ℕ) : evenValue x (2*i+1) = 0 := by
  simp [evenValue, Nat.add_mod]

/-- Reconstructed raw `d` coefficients. -/
def liftD (x : ℕ → ℝ) (j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * evenValue x j

/-- Reconstructed raw `a` coefficients with the independent terminal corner. -/
def liftA (p : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j + 1 = p then -(2 * (p : ℝ) + 1) * evenValue x (p - 2)
  else if j % 2 = 1 then (2 * (p : ℝ) + 1) * (x (j / 2 + 1) - x (j / 2)) else 0

private theorem liftD_div (x : ℕ → ℝ) (j : ℕ) :
    liftD x j / (2 * (j : ℝ) + 1) = evenValue x j := by
  rw [liftD, mul_div_cancel_left₀ _ (by positivity)]

/-- The synthesized strips satisfy all interior bubble rows and the independent
terminal corner in either parity. The other two coarse strips are identically zero. -/
theorem lift_recurrence_corner {p : ℕ} (hp : 2 ≤ p) (x : ℕ → ℝ) :
    Recurrence p (liftA p x) (liftD x) ∧
      liftA p x (p-1) / (2 * (p : ℝ) + 1) = -liftD x (p-2) / (2 * p - 3) := by
  constructor
  · intro j hj
    rw [liftD_div, liftD_div, liftA, if_neg (by omega)]
    by_cases he : j % 2 = 0
    · have hj' : j = 2 * (j/2) := by omega
      rw [if_pos (by omega), show j + 2 = 2*(j/2+1) by omega, evenValue_even,
        show evenValue x j = x (j/2) by conv_lhs => rw [hj', evenValue_even]]
      rw [show (j+1)/2 = j/2 by omega, mul_div_cancel_left₀ _ (by positivity)]
    · rw [if_neg (by omega), zero_div, show j+2 = 2*(j/2+1)+1 by omega, evenValue_odd,
        show evenValue x j = 0 by rw [show j = 2*(j/2)+1 by omega, evenValue_odd], sub_zero]
  · rw [liftA, if_pos (by omega), neg_mul, neg_div, neg_div, mul_div_cancel_left₀ _ (by positivity)]
    have he : 2 * ((p-2 : ℕ) : ℝ) + 1 = 2 * (p : ℝ) - 3 := by
      push_cast [Nat.cast_sub hp]
      ring
    rw [← he, liftD_div]

/-- Physical quotient of a coarse-only pair with both trace indices below the cap. -/
def coarseTrace (p : ℕ) (_hp : 2 ≤ p) (a d : ℕ → ℝ) : LocalQuotients ℝ :=
  ![![0, d 0, 0, d 1 - 3 * a 0 / (2 * (p : ℝ) + 1)], 0, 0, 0, 0]

/-- Unit load in the coarse `t₂` slot, first in the existing free-coordinate order. -/
def unitLoad : Fin 15 → ℝ := fun i => if i = 0 then 1 else 0

/-- All five registered native trace rows vanish and the free quotient is nonzero. -/
theorem lift_native_trace {p : ℕ} (hp : 2 ≤ p) (x : ℕ → ℝ) (hx : x 0 = 1) (ρ : ℝ) :
    traceLoads ρ (coarseTrace p hp (liftA p x) (liftD x)) = 0 ∧
      freeTrace (coarseTrace p hp (liftA p x) (liftD x)) = unitLoad := by
  have he : coarseTrace p hp (liftA p x) (liftD x) = liftTrace ρ unitLoad := by
    have ha : liftA p x 0 = 0 := by simp [liftA, show 1 ≠ p by omega]
    have hd₀ : liftD x 0 = 1 := by simp [liftD, evenValue, hx]
    have hd₁ : liftD x 1 = 0 := by norm_num [liftD, evenValue]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [coarseTrace, ha, hd₀, hd₁, liftTrace, unitLoad, Fin.ext_iff]
  rw [he]
  exact ⟨traceLoads_liftTrace .., freeTrace_liftTrace ..⟩

private theorem parity_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (2*n), f j = (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, sum_range_succ]; ring

private theorem liftA_prefix {p n : ℕ} (h : 2*n < p) (x : ℕ → ℝ) :
    ∑ j ∈ range (2*n), liftA p x j ^ 2 / ((2 * (p : ℝ) + 1) * (2 * (j : ℝ) + 1)) =
      aMass p x 0 n := by
  rw [parity_sum]
  have he (i : ℕ) (hi : i ∈ range n) : liftA p x (2*i) = 0 := by
    have := mem_range.mp hi
    simp [liftA, show 2*i+1 ≠ p by omega]
  rw [sum_eq_zero (fun i hi => by rw [he i hi]; simp), zero_add]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp only [zero_add, liftA, if_neg (show 2*i+1+1 ≠ p by omega),
    if_pos (show (2*i+1)%2 = 1 by omega), show (2*i+1)/2 = i by omega]
  push_cast
  field_simp
  ring

private theorem liftD_prefix {p : ℕ} (hp : 1 ≤ p) (x : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (2*n), liftD x j ^ 2 / ((2 * (p : ℝ) - 1) * (2 * (j : ℝ) + 1)) =
      dMass p x 0 n := by
  rw [parity_sum]
  simp only [liftD, evenValue_odd, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
    sum_const_zero, add_zero, evenValue_even]
  apply sum_congr rfl
  intro i _
  simp only [zero_add]
  push_cast
  field_simp [(den_pos hp).ne']
  ring

/-- The physical slots of the synthesized comparison lift sum exactly to its trial
mass, including the even-degree corner and all in-cap indices. -/
theorem comparison_coarsePairMass {p : ℕ} (hp : 4 ≤ p) :
    coarsePairMass p (liftA p (comparison p)) (liftD (comparison p)) = trialMass p := by
  let n := lastIndex p
  let x := comparison p
  have hp' : 2*n < p := by dsimp [n, lastIndex]; omega
  have hn : 1 ≤ n := by dsimp [n, lastIndex]; omega
  let a (j : ℕ) := liftA p x j ^ 2 / ((2 * (p : ℝ) + 1) * (2 * (j : ℝ) + 1))
  let d (j : ℕ) := liftD x j ^ 2 / ((2 * (p : ℝ) - 1) * (2 * (j : ℝ) + 1))
  have ha : ∑ j ∈ range (2*n), a j = aMass p x 0 n := liftA_prefix hp' x
  have hd : ∑ j ∈ range (2*(n+1)), d j = dMass p x 0 (n+1) := liftD_prefix (by omega) x _
  have hz : d (2*n+1) = 0 := by simp [d, liftD, evenValue_odd]
  change (∑ j ∈ range p, a j) + (∑ j ∈ range p, d j) =
    aMass p x 0 n + dMass p x 0 (n+1) + _
  by_cases hv : p % 2 = 0
  · have he : p = 2*n+1+1 := by dsimp [n, lastIndex]; omega
    have h₀ : a (2*n) = 0 := by simp [a, liftA, show 2*n+1 ≠ p by omega]
    have hc : a (2*n+1) = (2 * (p : ℝ) + 1) / (2 * p - 1) * x n ^ 2 := by
      dsimp only [a, liftA]
      rw [if_pos he.symm, show p-2 = 2*n by omega, evenValue_even]
      have he' : 2 * ((2*n+1 : ℕ) : ℝ) + 1 = 2 * (p : ℝ) - 1 := by
        rw [he]
        push_cast
        ring
      rw [he']
      field_simp [(den_pos (p := p) (by omega)).ne']
    have hd' : (∑ j ∈ range p, d j) = dMass p x 0 (n+1) := by
      rwa [show 2*(n+1) = p by omega] at hd
    have ha' : (∑ j ∈ range p, a j) = aMass p x 0 n + a (2*n+1) := by
      conv_lhs => rw [he, sum_range_succ, sum_range_succ, h₀, add_zero, ha]
    rw [if_pos hv, hd', ha', hc]
    change _ = aMass p x 0 n + dMass p x 0 (n+1) + (2*(p:ℝ)+1)/(2*p-1)*x n^2
    ring
  · have ho : p = 2*n+1 := by dsimp [n, lastIndex]; omega
    have h₀ : a (2*n) = 0 := by
      have hodd : (p-2)%2 ≠ 0 := by omega
      simp [a, liftA, ← ho, evenValue, hodd]
    have hd' : (∑ j ∈ range p, d j) = dMass p x 0 (n+1) := by
      rwa [show 2*(n+1) = p+1 by omega, sum_range_succ, ho, hz, add_zero, ← ho] at hd
    have ha' : (∑ j ∈ range p, a j) = aMass p x 0 n := by
      conv_lhs => rw [ho, sum_range_succ, h₀, add_zero, ha]
    rw [if_neg hv, add_zero, hd', ha']

/-- The four terminal Legendre strips on each of the five intact cells.
Only indices below `p` enter the constraints and physical mass. -/
structure Patch where
  a : Fin 5 → ℕ → ℝ
  b : Fin 5 → ℕ → ℝ
  c : Fin 5 → ℕ → ℝ
  d : Fin 5 → ℕ → ℝ

/-- Physical coefficient mass, with unit coarse area and quarter fine areas. -/
def Patch.mass (u : Patch) (p : ℕ) : ℝ :=
  ∑ i, (if i = 0 then 1 else 1 / 4 : ℝ) *
    (coarsePairMass p (u.a i) (u.d i) + coarsePairMass p (u.c i) (u.b i))

/-- The physical trace uses coefficient slots zero and one on every cell. -/
def Patch.trace (u : Patch) (p : ℕ) (_hp : 2 ≤ p) : LocalQuotients ℝ :=
  fun i => ![u.b i 0, u.d i 0, u.b i 1 - 3 * u.c i 0 / (2 * (p : ℝ) + 1),
    u.d i 1 - 3 * u.a i 0 / (2 * (p : ℝ) + 1)]

/-- Both local recurrence chains and the corner on every cell, with the five trace
rows and the selected unit free load in the registered coordinate order. -/
structure InFiber (p : ℕ) (u : Patch) : Prop where
  degree : 2 ≤ p
  native : ∀ i, Recurrence p (u.a i) (u.d i) ∧ Recurrence p (u.c i) (u.b i) ∧
    (u.a i (p-1) - u.c i (p-1)) / (2 * (p : ℝ) + 1) =
      (u.b i (p-2) - u.d i (p-2)) / (2 * (p : ℝ) - 3)
  zeroRows : traceLoads ((1/2 : ℝ)^p) (u.trace p degree) = 0
  freeLoad : freeTrace (u.trace p degree) = unitLoad

@[simp] theorem not_inFiber_one (u : Patch) : ¬ InFiber 1 u :=
  fun h => (by decide : ¬ 2 ≤ 1) h.degree

@[simp] theorem not_inFiber_zero (u : Patch) : ¬ InFiber 0 u :=
  fun h => (by decide : ¬ 2 ≤ 0) h.degree

/-- Agreement of all physical coefficient slots on the five cells. -/
structure Patch.AgreesBelow (p : ℕ) (u v : Patch) : Prop where
  a : ∀ i j, j < p → u.a i j = v.a i j
  b : ∀ i j, j < p → u.b i j = v.b i j
  c : ∀ i j, j < p → u.c i j = v.c i j
  d : ∀ i j, j < p → u.d i j = v.d i j

theorem Patch.AgreesBelow.trace {p : ℕ} {u v : Patch} (h : Patch.AgreesBelow p u v) (hp : 2 ≤ p) :
    u.trace p hp = v.trace p hp := by
  funext i
  simp only [Patch.trace, h.a i 0 (by omega), h.b i 0 (by omega), h.b i 1 (by omega),
    h.c i 0 (by omega), h.d i 0 (by omega), h.d i 1 (by omega)]

theorem Patch.AgreesBelow.mass {p : ℕ} {u v : Patch} (h : Patch.AgreesBelow p u v) :
    u.mass p = v.mass p := by
  have pair {a b c d : ℕ → ℝ} (ha : ∀ j, j < p → a j = c j) (hb : ∀ j, j < p → b j = d j) :
      coarsePairMass p a b = coarsePairMass p c d := by
    unfold coarsePairMass
    congr 1 <;> apply sum_congr rfl <;> intro j hj
    · rw [ha j (mem_range.mp hj)]
    · rw [hb j (mem_range.mp hj)]
  unfold Patch.mass
  apply sum_congr rfl
  intro i _
  rw [pair (h.a i) (h.d i), pair (h.c i) (h.b i)]

/-- Altering any coefficients outside the cap preserves membership of the full fiber. -/
theorem InFiber.of_agreesBelow {p : ℕ} {u v : Patch} (h : InFiber p u) (g : Patch.AgreesBelow p u v) :
    InFiber p v where
  degree := h.degree
  native i := by
    obtain ⟨had, hcb, hc⟩ := h.native i
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
    · simpa only [g.a i (j+1) (by omega), g.d i (j+2) hj, g.d i j (by omega)] using had j hj
    · simpa only [g.c i (j+1) (by omega), g.b i (j+2) hj, g.b i j (by omega)] using hcb j hj
    · have hp := h.degree
      simpa only [g.a i (p-1) (by omega), g.c i (p-1) (by omega),
        g.b i (p-2) (by omega), g.d i (p-2) (by omega)] using hc
  zeroRows := (g.trace h.degree) ▸ h.zeroRows
  freeLoad := (g.trace h.degree) ▸ h.freeLoad

private theorem pairMass_nonneg {p : ℕ} (hp : 1 ≤ p) (a d : ℕ → ℝ) :
    0 ≤ coarsePairMass p a d := by
  have := den_pos hp
  exact add_nonneg (sum_nonneg fun j _ => by positivity) (sum_nonneg fun j _ => by positivity)

private theorem pairMass_le_patch {p : ℕ} (hp : 1 ≤ p) (u : Patch) :
    coarsePairMass p (u.a 0) (u.d 0) ≤ u.mass p := by
  have hn (i : Fin 5) : 0 ≤ (if i = 0 then 1 else 1 / 4 : ℝ) *
      (coarsePairMass p (u.a i) (u.d i) + coarsePairMass p (u.c i) (u.b i)) := by
    have hscale : (0 : ℝ) ≤ if i = 0 then 1 else 1 / 4 := by split_ifs <;> norm_num
    exact mul_nonneg hscale (add_nonneg (pairMass_nonneg hp ..) (pairMass_nonneg hp ..))
  have h := single_le_sum (s := (univ : Finset (Fin 5))) (fun i _ => hn i) (mem_univ 0)
  simp only [if_true, one_mul] at h
  exact le_trans (le_add_of_nonneg_right (pairMass_nonneg hp ..)) h

/-- The first retained quotient fixes the raw coefficient `d₀ = 1` for every representative. -/
theorem InFiber.unit_coefficient {p : ℕ} {u : Patch} (h : InFiber p u) : u.d 0 0 = 1 := by
  have he := liftTrace_freeTrace _ _ h.zeroRows
  rw [h.freeLoad] at he
  have he' := congrFun (congrFun he 0) 1
  simpa [Patch.trace, unitLoad, liftTrace] using he'.symm

/-- The explicit comparison on the coarse cell, with all four fine cells zero. -/
def comparisonPatch (p : ℕ) : Patch where
  a i := if i = 0 then liftA p (comparison p) else 0
  b _ := 0
  c _ := 0
  d i := if i = 0 then liftD (comparison p) else 0

/-- The recurrence competitor realizes the unit load at every physical degree. -/
theorem comparisonPatch_inFiber {p : ℕ} (hp : 2 ≤ p) : InFiber p (comparisonPatch p) := by
  have hrec := lift_recurrence_corner hp (comparison p)
  have ht := lift_native_trace hp (comparison p) rfl ((1/2 : ℝ)^p)
  have hid : (comparisonPatch p).trace p hp =
      coarseTrace p hp (liftA p (comparison p)) (liftD (comparison p)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp (config := { decide := true })
      [Patch.trace, comparisonPatch, coarseTrace]
  refine ⟨hp, fun i => ?_, hid ▸ ht.1, hid ▸ ht.2⟩
  by_cases hi : i = 0
  · simpa [comparisonPatch, hi, Recurrence] using hrec
  · simp [comparisonPatch, hi, Recurrence]

theorem fiber_nonempty_iff (p : ℕ) : (∃ u : Patch, InFiber p u) ↔ 2 ≤ p :=
  ⟨fun ⟨_, h⟩ => h.degree, fun hp => ⟨_, comparisonPatch_inFiber hp⟩⟩

/-- The recurrence competitor has exactly the trial mass in both parities. -/
theorem comparisonPatch_certificate {p : ℕ} (hp : 4 ≤ p) :
    InFiber p (comparisonPatch p) ∧ (comparisonPatch p).mass p = trialMass p := by
  refine ⟨comparisonPatch_inFiber (by omega), ?_⟩
  have hz : coarsePairMass p 0 0 = 0 := by simp [coarsePairMass]
  simp only [Patch.mass, comparisonPatch]
  rw [sum_eq_single (0 : Fin 5)]
  · simpa only [if_true, hz, add_zero, one_mul] using comparison_coarsePairMass hp
  · intro i _ hi
    simp [hi, hz]
  · simp

/-- At degrees `p ≥ 2`, the quotient Gram entry is the infimum of the physical
coefficient mass on the full affine fiber. The total sequence uses the empty
fiber at degrees zero and one. -/
def quotientMass (p : ℕ) : ℝ := sInf {e : ℝ | ∃ u : Patch, InFiber p u ∧ u.mass p = e}

theorem fiber_mass_lower {p : ℕ} (hp : 64 ≤ p) {u : Patch} (h : InFiber p u) :
    1 - 64 / (p : ℝ) - 4 / (2 * p + 1) ≤ u.mass p := by
  have hr := (channelMass_le_coarsePairMass (p := p) (by omega) (u.a 0) (u.d 0) (h.native 0).1).trans
    (pairMass_le_patch (p := p) (by omega) u)
  by_cases hb : u.mass p ≤ 2
  · exact (even_mass_lower hp _ (by simp [divided, h.unit_coefficient]) (hr.trans hb)).trans hr
  · linarith [show 0 ≤ (64 : ℝ)/p by positivity, show 0 ≤ 4/(2*(p:ℝ)+1) by positivity]

/-- The finite sandwich for the actual five-cell coefficient infimum. -/
theorem quotientMass_bounds {p : ℕ} (hp : 64 ≤ p) :
    1 - 64 / (p : ℝ) - 4 / (2 * p + 1) ≤ quotientMass p ∧ quotientMass p ≤ trialMass p := by
  have ht := comparisonPatch_certificate (p := p) (by omega)
  have hw : trialMass p ∈ {e : ℝ | ∃ u : Patch, InFiber p u ∧ u.mass p = e} :=
    ⟨comparisonPatch p, ht⟩
  have hl (e : ℝ) (he : e ∈ {e : ℝ | ∃ u : Patch, InFiber p u ∧ u.mass p = e}) :
      1 - 64 / (p : ℝ) - 4 / (2 * p + 1) ≤ e := by
    obtain ⟨u, hu, rfl⟩ := he
    exact fiber_mass_lower hp hu
  exact ⟨le_csInf ⟨_, hw⟩ hl, csInf_le ⟨_, hl⟩ hw⟩

private theorem reciprocal_tendsto (c : ℝ) :
    Tendsto (fun p : ℕ => c / (2*(p:ℝ)+1)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun p : ℕ => 2*p+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with p hp
    omega
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    (tendsto_const_div_atTop_nhds_zero_nat c).comp hnat

private theorem compared_mass_tendsto (e : ℕ → ℝ)
    (h : ∀ᶠ p : ℕ in atTop, 1 - 64 / (p : ℝ) - 4 / (2*p+1) ≤ e p ∧ e p ≤ trialMass p) :
    Tendsto e atTop (𝓝 1) := by
  have hb : Tendsto (fun p : ℕ => 1 - 64 / (p : ℝ) - 4 / (2*p+1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (64 : ℝ))).sub (reciprocal_tendsto 4)
  apply tendsto_order.2
  constructor
  · intro b hb'
    filter_upwards [h, (tendsto_order.1 hb).1 b hb'] with p hp hb'' using hb''.trans_le hp.1
  · intro b hb'
    have hε : 0 < (b-1)/2 := by linarith
    filter_upwards [h, trialMass_eventually_le hε] with p hp hb''
    linarith only [hp.2, hb'', hb']

/-- The physical coefficient infimum for the fixed coarse `t₂` unit load tends to one. -/
theorem quotientMass_tendsto : Tendsto quotientMass atTop (𝓝 1) :=
  compared_mass_tendsto _ ((eventually_ge_atTop 64).mono fun _ hp => quotientMass_bounds hp)

/-- Families whose masses fit below the explicit admissible competitor. This
includes every mass minimizer in the selected fiber. -/
def Compared (u : ℕ → Patch) : Prop :=
  ∀ᶠ p : ℕ in atTop, InFiber p (u p) ∧ (u p).mass p ≤ trialMass p

theorem comparisonPatch_compared : Compared comparisonPatch :=
  (eventually_ge_atTop 4).mono fun _ hp =>
    ⟨(comparisonPatch_certificate hp).1, (comparisonPatch_certificate hp).2.le⟩

theorem compared_of_minimal {u : ℕ → Patch}
    (h : ∀ᶠ p : ℕ in atTop, InFiber p (u p) ∧ ∀ v, InFiber p v → (u p).mass p ≤ v.mass p) :
    Compared u := by
  filter_upwards [h, eventually_ge_atTop 4] with p hp hp'
  obtain ⟨hc, hm⟩ := comparisonPatch_certificate hp'
  exact ⟨hp.1, (hp.2 _ hc).trans hm.le⟩

private abbrev xCoeff (u : ℕ → Patch) (p : ℕ) := divided ((u p).d 0)
private abbrev fullA (u : ℕ → Patch) (p : ℕ) := aMass p (xCoeff u p) 0 (lastIndex p)
private abbrev fullD (u : ℕ → Patch) (p : ℕ) := dMass p (xCoeff u p) 0 (lastIndex p + 1)

private theorem compared_estimates {u : ℕ → Patch} (h : Compared u) :
    ∀ᶠ p : ℕ in atTop, xCoeff u p 0 = 1 ∧ fullA u p + fullD u p ≤ (u p).mass p ∧
      (u p).mass p ≤ 2 := by
  filter_upwards [h, eventually_ge_atTop 64] with p hp hp'
  exact ⟨by simp [xCoeff, divided, hp.1.unit_coefficient],
    (channelMass_le_coarsePairMass (p := p) (by omega) _ _ (hp.1.native 0).1).trans
      (pairMass_le_patch (p := p) (by omega) _), hp.2.trans (trialMass_le_two hp')⟩

/-- Total mass tends to one for every compared family on the full coefficient fiber. -/
theorem Compared.mass_tendsto {u : ℕ → Patch} (h : Compared u) :
    Tendsto (fun p => (u p).mass p) atTop (𝓝 1) := by
  apply compared_mass_tendsto
  filter_upwards [h, eventually_ge_atTop 64] with p hp hp'
  exact ⟨fiber_mass_lower hp' hp.1, hp.2⟩

private theorem tendsto_zero_of_sq {f : ℕ → ℝ} (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero f).2
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h

/-- The two even physical channels each carry limiting mass one half. -/
theorem Compared.channel_limits {u : ℕ → Patch} (h : Compared u) :
    Tendsto (fun p => aMass p (divided ((u p).d 0)) 0 (lastIndex p)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun p => dMass p (divided ((u p).d 0)) 0 (lastIndex p+1)) atTop (𝓝 (1/2)) := by
  have hes := compared_estimates h
  have hS : Tendsto (fun p => fullA u p + fullD u p) atTop (𝓝 1) := by
    apply compared_mass_tendsto
    filter_upwards [h, hes, eventually_ge_atTop 64] with p hp he hp'
    exact ⟨even_mass_lower hp' _ he.1 (he.2.1.trans he.2.2), he.2.1.trans hp.2⟩
  have hL : Tendsto (fun p : ℕ => (1 - 32 / (p : ℝ)) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (32:ℝ))).pow 2
  have hR : Tendsto (fun p => (fullA u p + fullD u p)^2 + 4/(2*(p:ℝ)+1) -
      (1 - 32/(p:ℝ))^2) atTop (𝓝 0) := by
    simpa only [one_pow, add_zero, sub_self] using ((hS.pow 2).add (reciprocal_tendsto 4)).sub hL
  have hdiff : Tendsto (fun p => fullA u p - fullD u p) atTop (𝓝 0) := by
    apply tendsto_zero_of_sq
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hR
    filter_upwards [hes, eventually_ge_atTop 64] with p he hp
    have ha : 0 ≤ fullA u p := aMass_nonneg ..
    have hd : 0 ≤ fullD u p := dMass_nonneg (by omega) ..
    have he' := he.2.1.trans he.2.2
    have hb := even_energy_imbalance hp (xCoeff u p) he.1 (show fullD u p ≤ 2 by linarith)
    change _ + (fullA u p - fullD u p)^2 ≤ (fullA u p + fullD u p)^2 + _ at hb
    have hc : 2 * fullA u p / (2*(p:ℝ)+1) ≤ 4/(2*(p:ℝ)+1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith only [hb, hc]
  constructor
  · convert ((hS.add hdiff).div_const 2) using 1
    · funext p; ring
    · norm_num
  · convert ((hS.sub hdiff).div_const 2) using 1
    · funext p; ring
    · norm_num

private theorem fixed_coefficient {u : ℕ → Patch} (h : Compared u) (m : ℕ) :
    Tendsto (fun p => xCoeff u p m) atTop (𝓝 1) := by
  have hd : Tendsto (fun p => xCoeff u p m - 1) atTop (𝓝 0) := by
    apply tendsto_zero_of_sq
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_
      (reciprocal_tendsto (2 * ((m : ℝ) * (2 * m + 1))))
    filter_upwards [compared_estimates h, eventually_ge_atTop (2*m+2)] with p he hp
    have hp' : 1 ≤ p := by omega
    have hbound := (aMass_mono p (xCoeff u p) 0
      (show m ≤ lastIndex p by dsimp [lastIndex]; omega))
    have hD : 0 ≤ fullD u p := dMass_nonneg hp' ..
    have hA : aMass p (xCoeff u p) 0 m ≤ 2 := hbound.trans (by
      change fullA u p ≤ 2
      linarith only [hD, he.2.1, he.2.2])
    have hr := displacement p (xCoeff u p) 0 m
    simp only [zero_add, Nat.cast_zero, mul_zero, he.1] at hr
    rw [mul_div_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  simpa using hd.add_const 1

/-- The two selected channels strictly beyond a fixed initial group of divided indices. -/
def tailMass (p : ℕ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  aMass p x m (lastIndex p-m) + dMass p x (m+1) (lastIndex p-m)

private theorem tail_le {p m : ℕ} (hp : 1 ≤ p) (x : ℕ → ℝ) (hm : m ≤ lastIndex p) :
    tailMass p x m ≤ aMass p x 0 (lastIndex p) + dMass p x 0 (lastIndex p + 1) := by
  have ha := aMass_add p x m (lastIndex p-m)
  have hd := dMass_add p x (m+1) (lastIndex p-m)
  rw [show m + (lastIndex p-m) = lastIndex p by omega] at ha
  rw [show m+1 + (lastIndex p-m) = lastIndex p+1 by omega] at hd
  unfold tailMass
  linarith only [ha, hd, aMass_nonneg p x 0 m, dMass_nonneg hp x 0 (m+1)]

private theorem tail_imbalance {p m : ℕ} (hp : 64 ≤ p) (hm : m ≤ (p+3)/4) (x : ℕ → ℝ)
    (hE : aMass p x 0 (lastIndex p) + dMass p x 0 (lastIndex p+1) ≤ 2) :
    (max 0 (x m ^ 2 - 32 / (p : ℝ))) ^ 2 ≤
      tailMass p x m ^ 2 + (4 * (4 * (m : ℝ) + 3)) / (2*p+1) * x m ^ 2 := by
  have hp' : 1 ≤ p := by omega
  obtain ⟨r, hlo, hr, hend⟩ := exists_small_endpoint (p := p) (by omega) x
    (by linarith only [hE, aMass_nonneg p x 0 (lastIndex p)])
  have hmr : m ≤ r := hm.trans hlo
  let A := aMass p x m (lastIndex p-m)
  let D := dMass p x (m+1) (lastIndex p-m)
  have ht := square_telescope hp' x m (r-m)
  rw [show m+(r-m) = r by omega] at ht
  have hleft : (max 0 (x m ^ 2 - 32 / (p : ℝ))) ^ 2 ≤ (x m^2 - x r^2)^2 := by
    have h : max 0 (x m^2 - 32/(p:ℝ)) ≤ |x m^2 - x r^2| :=
      max_le (abs_nonneg _) ((sub_le_sub_left hend _).trans (le_abs_self _))
    simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) h 2
  have hA : aMass p x m (r-m) ≤ A := aMass_mono p x m (Nat.sub_le_sub_right hr m)
  have hD : dMass p x (m+1) (r-m) ≤ D := dMass_mono hp' x (m+1) (Nat.sub_le_sub_right hr m)
  have hA₀ : 0 ≤ A := aMass_nonneg ..
  have hD₀ : 0 ≤ D := dMass_nonneg hp' ..
  have hA₂ : A ≤ 2 := by
    have h := (tail_le hp' x (hmr.trans hr)).trans hE
    change A+D ≤ 2 at h
    linarith
  let w := 4 * (m : ℝ) + 3
  have hc : (4 * (2 * (p : ℝ) - 1) * dMass p x (m+1) (r-m) + 2*w*x m^2) /
      (2*p+1) ≤ 4*D + 2*w*x m^2/(2*p+1) := by
    apply (div_le_iff₀ (by positivity)).2
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    have := den_pos hp'
    nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ 4*(2*(p:ℝ)-1) by positivity)]
  have hall := hleft.trans (ht.trans (mul_le_mul hA hc (by
    have := dMass_nonneg hp' x (m+1) (r-m)
    have := den_pos hp'
    positivity) hA₀))
  have hcorr := mul_le_mul_of_nonneg_right hA₂
    (show 0 ≤ 2*w*x m^2/(2*(p:ℝ)+1) by dsimp [w]; positivity)
  change _ ≤ (A+D)^2 + 4*w/(2*(p:ℝ)+1)*x m^2
  linear_combination hall + hcorr + sq_nonneg (A-D)

/-- All the mass of a compared lift leaves every fixed initial group. The complement
of the two selected tail channels includes every other cell and strip. -/
theorem Compared.fixed_cutoff_escape {u : ℕ → Patch} (h : Compared u) (m : ℕ) :
    Tendsto (fun p => (u p).mass p - tailMass p (divided ((u p).d 0)) m) atTop (𝓝 0) := by
  let T p := tailMass p (xCoeff u p) m
  let c := 4 * (4 * (m : ℝ) + 3)
  have hx := fixed_coefficient h m
  have hT : ∀ᶠ p : ℕ in atTop, 0 ≤ T p ∧ T p ≤ (u p).mass p := by
    filter_upwards [compared_estimates h, eventually_ge_atTop (2*m+2)] with p he hp
    have hp' : 1 ≤ p := by omega
    refine ⟨add_nonneg (aMass_nonneg ..) (dMass_nonneg hp' ..), ?_⟩
    exact (tail_le hp' _ (by dsimp [lastIndex]; omega)).trans he.2.1
  have hl : Tendsto (fun p : ℕ => (max 0 (xCoeff u p m ^ 2 - 32/(p:ℝ)))^2 -
      c/(2*(p:ℝ)+1) * xCoeff u p m ^ 2) atTop (𝓝 1) := by
    have hsq := hx.pow 2
    have hmax := (tendsto_const_nhds (x := (0:ℝ))).max
      (hsq.sub (tendsto_const_div_atTop_nhds_zero_nat (32:ℝ)))
    simpa only [one_pow, sub_zero, zero_mul, max_eq_right zero_le_one] using
      (hmax.pow 2).sub ((reciprocal_tendsto c).mul hsq)
  have hs : Tendsto (fun p => T p ^ 2) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
      (by simpa only [one_pow] using h.mass_tendsto.pow 2) ?_ ?_
    · filter_upwards [compared_estimates h, eventually_ge_atTop (max 64 (4*m))] with p he hp
      have h₁ : 64 ≤ p := (le_max_left ..).trans hp
      have h₂ : 4*m ≤ p := (le_max_right ..).trans hp
      have ht := tail_imbalance h₁ (m := m) (by omega) (xCoeff u p) (he.2.1.trans he.2.2)
      change _ ≤ T p ^ 2 + c/(2*(p:ℝ)+1)*xCoeff u p m^2 at ht
      linarith only [ht]
    · exact hT.mono fun p he => pow_le_pow_left₀ he.1 he.2 2
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hs
  have htend : Tendsto T atTop (𝓝 1) := by
    rw [Real.sqrt_one] at hsqrt
    apply hsqrt.congr'
    exact hT.mono fun p he => Real.sqrt_sq he.1
  simpa only [sub_self] using h.mass_tendsto.sub htend

/-- The same escape in unit-mass normalization. -/
theorem Compared.normalized_fixed_cutoff_escape {u : ℕ → Patch} (h : Compared u) (m : ℕ) :
    Tendsto (fun p => ((u p).mass p - tailMass p (divided ((u p).d 0)) m) / (u p).mass p)
      atTop (𝓝 0) := by
  simpa only [Pi.div_def, zero_div] using (h.fixed_cutoff_escape m).div h.mass_tendsto one_ne_zero

/-- Maintaining the unit coefficient on every even index incurs mass growing linearly
in degree. The square-root lower window does not extend to the whole chain. -/
theorem constant_profile_lower {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) / 8 ≤ dMass p (fun _ => 1) 0 (lastIndex p+1) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hn : p ≤ 2 * lastIndex p + 2 := by dsimp [lastIndex]; omega
  have hn' : (p : ℝ) ≤ 2 * (lastIndex p : ℝ) + 2 := by exact_mod_cast hn
  simp only [dMass, one_pow, mul_one, ← sum_div]
  rw [even_weights]
  push_cast
  apply (le_div_iff₀ (den_pos (by omega))).2
  have hprod := mul_le_mul (show (p:ℝ)/2 ≤ (lastIndex p:ℝ)+1 by linarith)
    (show (p:ℝ)/2 ≤ 4*(0:ℝ)+2*((lastIndex p:ℝ)+1)-1 by linarith) (by positivity)
    (show 0 ≤ (lastIndex p:ℝ)+1 by positivity)
  nlinarith only [hprod, hp']

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.MovingQuotient
