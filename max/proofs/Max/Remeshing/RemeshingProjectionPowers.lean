import Max.Remeshing.RemeshingProjectionReadBudget
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Powers of orthogonal projection words

A forward/adjoint inequality for the signed defect controls every power of a
block in the physical metric. Every finite orthogonal projection word supplies
such an inequality from its two residual paths. Rational planar contractions
with a one-step firm equality can have vanishing repeated loss and nonzero
limiting signed change.
-/

namespace Max.RemeshingProjectionPowers

open Max.RemeshingProjectionCycle Max.RemeshingProjectionReadBudget
open scoped InnerProductSpace BigOperators

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Twice the physical energy drop of the given map. -/
noncomputable def drop (T : Module.End ℝ H) (x : H) : ℝ := ‖x‖ ^ 2 - ‖T x‖ ^ 2

/-- A block estimate uses the actual forward and adjoint energy drops. -/
structure PairedBound (T U : Module.End ℝ H) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  adjoint : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, U y⟫_ℝ
  forward : ∀ x, 0 ≤ drop T x
  backward : ∀ y, 0 ≤ drop U y
  bound : ∀ x y, |⟪x - T x, y⟫_ℝ| ≤ K * Real.sqrt (drop T x) * Real.sqrt (drop U y)

private theorem doubled_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f (k / 2) = 2 * ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [show (2*n)/2 = n by omega, show (2*n + 1)/2 = n by omega]
    ring

private theorem half_sums (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (n : ℕ) :
    (∑ k ∈ Finset.range n, f (k / 2)) ≤ 2 * ∑ j ∈ Finset.range n, f j ∧
    (∑ k ∈ Finset.range n, f ((k + 1) / 2)) ≤ 2 * ∑ j ∈ Finset.range n, f j := by
  rw [← doubled_sum]
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hf _)
  · cases n with
    | zero => simp
    | succ n =>
      have shift : (∑ k ∈ Finset.range (n + 1), f ((k + 1) / 2)) =
          ∑ k ∈ Finset.Ico 1 (n + 2), f (k / 2) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm 1]
      rw [shift]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf _)
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega

private theorem power_drop_sum (T : Module.End ℝ H) (n : ℕ) (x : H) :
    ∑ j ∈ Finset.range n, drop T ((T ^ j) x) = drop (T ^ n) x := by
  simp only [drop, ← Module.End.mul_apply, ← pow_succ']
  simpa using Finset.sum_range_sub' (fun j => ‖(T ^ j) x‖ ^ 2) n

private theorem power_adjoint {T U : Module.End ℝ H}
    (h : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, U y⟫_ℝ) (n : ℕ) (x y : H) :
    ⟪(T ^ n) x, y⟫_ℝ = ⟪x, (U ^ n) y⟫_ℝ := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ U, Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- A two-sided block certificate controls all powers, including zero.
Each forward and adjoint energy drop occurs at most twice in the balanced telescoping sum. -/
theorem PairedBound.power {T U : Module.End ℝ H} {K : ℝ} (c : PairedBound T U K) (n : ℕ) :
    PairedBound (T ^ n) (U ^ n) (2 * K) := by
  refine ⟨by linarith [c.nonneg], power_adjoint c.adjoint n, ?_, ?_, ?_⟩
  · intro x
    rw [← power_drop_sum]
    exact Finset.sum_nonneg fun i _ => c.forward _
  · intro y
    rw [← power_drop_sum]
    exact Finset.sum_nonneg fun i _ => c.backward _
  · intro x y
    let f (j : ℕ) := drop T ((T ^ j) x)
    let g (j : ℕ) := drop U ((U ^ j) y)
    have hf (j : ℕ) : 0 ≤ f j := c.forward _
    have hg (j : ℕ) : 0 ≤ g j := c.backward _
    have peel (k : ℕ) :
        ⟪(T ^ k) x, y⟫_ℝ - ⟪(T ^ (k+1)) x, y⟫_ℝ =
          ⟪(T ^ (k/2)) x - T ((T ^ (k/2)) x), (U ^ ((k+1)/2)) y⟫_ℝ := by
      rw [inner_sub_left, ← power_adjoint c.adjoint, ← power_adjoint c.adjoint,
        ← Module.End.mul_apply, ← pow_add, ← Module.End.mul_apply T, ← pow_succ',
        ← Module.End.mul_apply, ← pow_add]
      rw [show (k+1)/2 + k/2 = k by omega, show (k+1)/2 + (k/2 + 1) = k+1 by omega]
    have one (k : ℕ) : |⟪(T ^ k) x, y⟫_ℝ - ⟪(T ^ (k+1)) x, y⟫_ℝ| ≤
        K * (Real.sqrt (f (k/2)) * Real.sqrt (g ((k+1)/2))) := by
      rw [peel, ← mul_assoc]
      exact c.bound _ _
    have a := (half_sums f hf n).1
    have b := (half_sums g hg n).2
    have cs := Real.sum_sqrt_mul_sqrt_le (Finset.range n)
      (fun k => hf (k/2)) (fun k => hg ((k+1)/2))
    change (∑ j ∈ Finset.range n, f (j/2)) ≤ 2 * ∑ j ∈ Finset.range n, drop T ((T ^ j) x) at a
    change (∑ j ∈ Finset.range n, g ((j+1)/2)) ≤ 2 * ∑ j ∈ Finset.range n, drop U ((U ^ j) y) at b
    rw [power_drop_sum] at a b
    calc
      _ = |∑ k ∈ Finset.range n, (⟪(T ^ k) x, y⟫_ℝ - ⟪(T ^ (k+1)) x, y⟫_ℝ)| := by
        rw [Finset.sum_range_sub', inner_sub_left]; rfl
      _ ≤ ∑ k ∈ Finset.range n, |⟪(T ^ k) x, y⟫_ℝ - ⟪(T ^ (k+1)) x, y⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ K * ∑ k ∈ Finset.range n, (Real.sqrt (f (k/2)) * Real.sqrt (g ((k+1)/2))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => one k
      _ ≤ K * (Real.sqrt (2 * drop (T ^ n) x) * Real.sqrt (2 * drop (U ^ n) y)) :=
        mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul (Real.sqrt_le_sqrt a) (Real.sqrt_le_sqrt b)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) c.nonneg
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        linear_combination (K * Real.sqrt (drop (T ^ n) x) * Real.sqrt (drop (U ^ n) y)) *
          Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

private noncomputable def travel : List (Projection H) → H → ℝ
  | [], _ => 0
  | p :: w, x => ‖x - p x‖ + travel w (p x)

private theorem travel_nonneg (w : List (Projection H)) (x : H) : 0 ≤ travel w x := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons p w ih => exact add_nonneg (norm_nonneg _) (ih _)

private theorem member_residual_le (w : List (Projection H)) (x : H) {p : Projection H}
    (hp : p ∈ w) : ‖x - p x‖ ≤ travel w x := by
  induction w generalizing x with
  | nil => simp at hp
  | cons q w ih =>
    change _ ≤ ‖x - q x‖ + travel w (q x)
    rcases List.mem_cons.mp hp with h | h
    · subst p
      exact le_add_of_nonneg_right (travel_nonneg _ _)
    · calc
        _ ≤ ‖x - p (q x)‖ := p.residual_le_of_fixed _ _ (p.idempotent _)
        _ ≤ ‖x - q x‖ + ‖q x - p (q x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add_right (ih _ h) _

private theorem travel_le (w : List (Projection H)) (x : H) :
    travel w x ≤ Real.sqrt w.length * Real.sqrt (2 * loss w x) := by
  induction w generalizing x with
  | nil => simp [travel,loss]
  | cons p w ih =>
    let a := ‖x - p x‖
    let b := Real.sqrt (2 * loss w (p x))
    let m : ℝ := w.length
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 2))
      (![1, Real.sqrt m] : Fin 2 → ℝ) ![a,b]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, one_pow] at h
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hb : b ^ 2 = 2 * loss w (p x) := Real.sq_sqrt (mul_nonneg (by norm_num) (loss_nonnegative _ _))
    rw [Real.sq_sqrt hm, hb] at h
    calc
      _ ≤ a + Real.sqrt m * b := add_le_add_right (ih _) _
      _ ≤ _ := h.trans_eq (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one, loss]; dsimp [a,m]; ring_nf)

private theorem budget_le (w : List (Projection H)) (y : H) (M : ℝ)
    (h : ∀ p ∈ w, ‖y - p y‖ ≤ M) : readBudget w y ≤ w.length * M ^ 2 := by
  induction w with
  | nil => simp [readBudget]
  | cons p w ih =>
    change ‖y - p y‖ ^ 2 + readBudget w y ≤ _
    have hp := h p List.mem_cons_self
    have sq := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- The forward residuals and the reverse residuals of any actual block give a
certificate. Its constant is independent of intersection angles and dimension. -/
theorem word_pairedBound (w : List (Projection H)) :
    PairedBound (wordMap w) (wordMap w.reverse) w.length := by
  refine ⟨Nat.cast_nonneg _, wordMap_reverse_inner w,
    fun x => sub_nonneg.mpr (wordMap_sq_contraction _ _),
    fun y => sub_nonneg.mpr (wordMap_sq_contraction _ _), ?_⟩
  intro x y
  have b := budget_le w y (travel w.reverse y) (fun p hp => member_residual_le w.reverse y (by simpa using hp))
  have t := travel_le w.reverse y
  rw [List.length_reverse] at t
  have q := Real.sqrt_le_sqrt b
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (travel_nonneg _ _)] at q
  have r := q.trans (mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg _))
  rw [← mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at r
  have s := signed_read_le w y x
  rw [real_inner_comm, ← neg_sub, inner_neg_left, abs_neg] at s
  change _ ≤ (w.length : ℝ) * Real.sqrt (‖x‖ ^ 2 - ‖wordMap w x‖ ^ 2) *
    Real.sqrt (‖y‖ ^ 2 - ‖wordMap w.reverse y‖ ^ 2)
  rw [← word_loss, ← word_loss]
  exact (s.trans (mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Reusing an identical ordered block has a uniform signed-read multiplier at most
twice its length, independent of the number of repetitions or the active loss gap. -/
theorem repeated_word_read (w : List (Projection H)) (n : ℕ) (x y : H) :
    |⟪x - ((wordMap w) ^ n) x, y⟫_ℝ| ≤
      (2 * w.length) * Real.sqrt (drop ((wordMap w) ^ n) x) * ‖y‖ := by
  have c := (word_pairedBound w).power n
  have b := c.bound x y
  have r : Real.sqrt (drop ((wordMap w.reverse) ^ n) y) ≤ ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y)]
    apply Real.sqrt_le_sqrt
    exact sub_le_self _ (sq_nonneg _)
  exact b.trans (mul_le_mul_of_nonneg_left r (by positivity))

/-- The chronological projector list for `n` copies of the same block. -/
def repeatBlock (w : List (Projection H)) (n : ℕ) := (List.replicate n w).flatten

theorem repeatBlock_apply (w : List (Projection H)) (n : ℕ) (x : H) :
    wordMap (repeatBlock w n) x = (wordMap w ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change wordMap (w ++ repeatBlock w n) x = _
    rw [wordMap_append, ih, pow_succ, Module.End.mul_apply]

/-- Every registered common representative `s` can be subtracted from the fixed read.
The multiplier depends only on the length of the reused block. -/
theorem repeatBlock_registered_read (w : List (Projection H)) (n : ℕ) (x g s : H)
    (fixed : ∀ p ∈ w, p s = s) :
    |⟪g, wordMap (repeatBlock w n) x - x⟫_ℝ| ≤
      (2 * w.length) * ‖g - s‖ * Real.sqrt (2 * loss (repeatBlock w n) x) := by
  have fix : (wordMap w.reverse ^ n) s = s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, wordMap_fixes _ s (by simpa using fixed)]
  have cancel : ⟪x - (wordMap w ^ n) x, s⟫_ℝ = 0 := by
    rw [inner_sub_left, power_adjoint (wordMap_reverse_inner w), fix, sub_self]
  have b := repeated_word_read w n x (g - s)
  rw [inner_sub_right, cancel, sub_zero] at b
  rw [word_loss, repeatBlock_apply, real_inner_comm, ← neg_sub x, inner_neg_left, abs_neg]
  exact b.trans_eq (by unfold drop; ring)

open Filter
open scoped Topology

/-- The linear phase-versus-damping condition is stable under ordered
multiplication of different scalar modes. No positive damping margin is required. -/
theorem scalar_sector_product (w : List ℂ) (K : ℝ)
    (sectors : ∀ z ∈ w, ‖z‖ ≤ 1 ∧ ‖1 - z‖ ≤ K * (1 - ‖z‖)) :
    ‖w.prod‖ ≤ 1 ∧ ‖1 - w.prod‖ ≤ K * (1 - ‖w.prod‖) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha, sa⟩ := sectors a List.mem_cons_self
    obtain ⟨hb, sb⟩ := ih (fun b h => sectors b (List.mem_cons_of_mem _ h))
    rw [List.prod_cons, norm_mul]
    refine ⟨(mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans (by simpa using ha), ?_⟩
    calc
      ‖1 - a * w.prod‖ = ‖(1-a) + a*(1-w.prod)‖ := by congr 1; ring
      _ ≤ ‖1-a‖ + ‖a * (1-w.prod)‖ := norm_add_le _ _
      _ ≤ K*(1-‖a‖) + ‖a‖*(K*(1-‖w.prod‖)) := by
        rw [norm_mul]
        exact add_le_add sa (mul_le_mul_of_nonneg_left sb (norm_nonneg a))
      _ = _ := by ring

/-- A normal rational planar multiplier. It is the arithmetic mean of one and
the unit multiplier `(1 + I/n) / (1 - I/n)`. -/
noncomputable def firmMultiplier (n : ℕ) : ℂ := (1 - Complex.I / (n : ℂ))⁻¹

theorem firmMultiplier_coordinates {n : ℕ} (hn : n ≠ 0) :
    firmMultiplier n = ⟨(n : ℝ)^2 / ((n : ℝ)^2 + 1), (n : ℝ) / ((n : ℝ)^2 + 1)⟩ := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have d : (n : ℝ)^2 + 1 ≠ 0 := by positivity
  apply Complex.ext <;>
    simp [firmMultiplier, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.I_re, Complex.I_im]
    <;> field_simp [h, d]

theorem firmMultiplier_firm (n : ℕ) (x : ℂ) :
    ‖x - firmMultiplier n * x‖ ^ 2 = ‖x‖ ^ 2 - ‖firmMultiplier n * x‖ ^ 2 := by
  by_cases hn : n = 0
  · simp [hn, firmMultiplier]
  have formula := firmMultiplier_coordinates hn
  rw [show x - firmMultiplier n * x = (1 - firmMultiplier n) * x by ring, norm_mul, norm_mul,
    mul_pow, mul_pow, Complex.sq_norm (1 - _), Complex.sq_norm (firmMultiplier n), formula]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    zero_sub]
  have d : (n : ℝ)^2 + 1 ≠ 0 := by positivity
  field_simp [d]
  ring

theorem firmMultiplier_powers_tendsto :
    Tendsto (fun n => firmMultiplier n ^ n) atTop (𝓝 (Complex.exp Complex.I)) := by
  have t := (Complex.tendsto_one_add_div_pow_exp (-Complex.I)).inv₀
    (Complex.exp_ne_zero (-Complex.I))
  simpa [firmMultiplier, sub_eq_add_neg, neg_div, inv_pow, Complex.exp_neg] using t

/-- The input is always real one and the read is always its imaginary coordinate.
The one-step firm equality coexists with a positive limiting read and vanishing loss. -/
theorem firmMultiplier_no_uniform_power_read :
    ¬ ∃ C : ℝ, ∀ n : ℕ, (firmMultiplier n ^ n).im ^ 2 ≤
      C * (1 - ‖firmMultiplier n ^ n‖ ^ 2) := by
  rintro ⟨C, bound⟩
  have r := (Complex.continuous_im.tendsto _).comp firmMultiplier_powers_tendsto
  have e := firmMultiplier_powers_tendsto.norm
  have h := le_of_tendsto_of_tendsto' (r.pow 2)
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (e.pow 2))) bound
  have positive : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  simp [Complex.exp_im, Complex.norm_exp] at h
  nlinarith only [h, sq_pos_of_pos positive]

end Max.RemeshingProjectionPowers

/-- info: 'Max.RemeshingProjectionPowers.PairedBound.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPowers.PairedBound.power

/-- info: 'Max.RemeshingProjectionPowers.word_pairedBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPowers.word_pairedBound

/-- info: 'Max.RemeshingProjectionPowers.repeatBlock_registered_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPowers.repeatBlock_registered_read

/-- info: 'Max.RemeshingProjectionPowers.scalar_sector_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPowers.scalar_sector_product

/-- info: 'Max.RemeshingProjectionPowers.firmMultiplier_firm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPowers.firmMultiplier_firm

/-- info: 'Max.RemeshingProjectionPowers.firmMultiplier_no_uniform_power_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionPowers.firmMultiplier_no_uniform_power_read
