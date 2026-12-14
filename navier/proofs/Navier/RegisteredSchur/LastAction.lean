import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Navier.RegisteredSchur.ResponseTransfer

/-! The last reference action is independent of the actions that produce the response. -/

namespace Navier.RegisteredSchur.LastAction

open Matrix

noncomputable section

abbrev Node := Fin 26

def last : Node := 25

def origin (i : Node) : ℝ := if i.val = 0 then 1 else 0

def path (shift : ℝ) : Matrix Node Node ℝ := fun i j =>
  (if i.val + 1 = j.val then 1 / 2 else 0) + (if j.val + 1 = i.val then 1 / 2 else 0) +
    (if i = last ∧ j = last then shift else 0)

/-- With load `(29/80) e₀`, the Chebyshev initial response on this path is `e₀`. -/
def load : Node → ℝ := (29 / 80 : ℝ) • origin

def shiftedOperator (shift : ℝ) : Matrix Node Node ℝ := (147 / 400 : ℝ) • 1 - (29 / 80 : ℝ) • path shift

private theorem path_symmetric (shift : ℝ) (i j : Node) : path shift i j = path shift j i := by
  simp [path, and_comm, add_comm]

private theorem path_nonneg {shift : ℝ} (nonneg : 0 ≤ shift) (i j : Node) : 0 ≤ path shift i j := by
  unfold path
  split_ifs <;> linarith

private theorem half_indicator_sum_le (index : ℕ) :
    (∑ j : Node, if index = j.val then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
  rw [Fin.sum_univ_eq_sum_range (f := fun j : ℕ => if index = j then (1 / 2 : ℝ) else 0)]
  by_cases valid : index < 26
  · simp [Finset.mem_range, valid]
  · simp [Finset.mem_range, valid]

private theorem path_row_sum_le {shift : ℝ} (shift_le : shift ≤ 1 / 4) (i : Node) :
    (∑ j, path shift i j) ≤ 1 := by
  have forward := half_indicator_sum_le (i.val + 1)
  have backward : (∑ j : Node, if j.val + 1 = i.val then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
    by_cases zero : i.val = 0
    · simp [zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero zero
      have match_step (j : Node) : (j.val + 1 = i.val) ↔ k = j.val := by omega
      simpa only [match_step] using half_indicator_sum_le k
  simp only [path, Finset.sum_add_distrib]
  by_cases at_end : i = last
  · have no_forward (j : Node) : i.val + 1 ≠ j.val := by
      rw [at_end]
      change 26 ≠ j.val
      omega
    have forward_zero : (∑ j : Node, if i.val + 1 = j.val then (1 / 2 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (no_forward j)
    rw [forward_zero, zero_add]
    simp only [at_end, true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [at_end] at backward
    linarith only [backward, shift_le]
  · simp only [at_end, false_and, if_false, Finset.sum_const_zero, add_zero]
    linarith only [forward, backward]

private theorem path_energy_bound {shift : ℝ} (shift_nonneg : 0 ≤ shift) (shift_le : shift ≤ 1 / 4)
    (v : Node → ℝ) : |v ⬝ᵥ (path shift *ᵥ v)| ≤ ∑ i, v i ^ 2 := by
  have row (i : Node) : (∑ j, path shift i j * v i ^ 2) ≤ v i ^ 2 := by
    rw [← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (path_row_sum_le shift_le i) (sq_nonneg (v i))
  have column (j : Node) : (∑ i, path shift i j * v j ^ 2) ≤ v j ^ 2 := by
    simpa only [path_symmetric shift j] using row j
  have term (i j : Node) : |v i * (path shift i j * v j)| ≤
      (path shift i j * v i ^ 2 + path shift i j * v j ^ 2) / 2 := by
    have product : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have entry := mul_le_mul_of_nonneg_left product (path_nonneg shift_nonneg i j)
    rw [abs_mul, abs_mul, abs_of_nonneg (path_nonneg shift_nonneg i j)]
    linarith only [entry]
  calc
    _ = |∑ i : Node, ∑ j : Node, v i * (path shift i j * v j)| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : Node, ∑ j : Node, |v i * (path shift i j * v j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Node, ∑ j : Node, (path shift i j * v i ^ 2 + path shift i j * v j ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = ((∑ i : Node, ∑ j : Node, path shift i j * v i ^ 2) +
        (∑ j : Node, ∑ i : Node, path shift i j * v j ^ 2)) / 2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j : Node => path shift i j * v j ^ 2)]
    _ ≤ ∑ i, v i ^ 2 := by
      linarith only [Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => row i),
        Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => column j)]

theorem shiftedOperator_transpose (shift : ℝ) : (shiftedOperator shift)ᵀ = shiftedOperator shift := by
  ext i j
  simp [shiftedOperator, Matrix.one_apply, path_symmetric shift j, eq_comm]

theorem shiftedOperator_interval {shift : ℝ} (shift_nonneg : 0 ≤ shift) (shift_le : shift ≤ 1 / 4)
    (v : Node → ℝ) :
    (1 / 200) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (shiftedOperator shift *ᵥ v) ∧
      v ⬝ᵥ (shiftedOperator shift *ᵥ v) ≤ (73 / 100) * (v ⬝ᵥ v) := by
  have path_bound : |v ⬝ᵥ (path shift *ᵥ v)| ≤ v ⬝ᵥ v := by
    simpa only [dotProduct, pow_two] using path_energy_bound shift_nonneg shift_le v
  obtain ⟨lower, upper⟩ := abs_le.mp path_bound
  simp only [shiftedOperator, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor <;> linarith only [lower, upper]

theorem affine_path (shift : ℝ) :
    (147 / 145 : ℝ) • (1 : Matrix Node Node ℝ) - (80 / 29 : ℝ) • shiftedOperator shift = path shift := by
  ext i j
  simp only [shiftedOperator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem load_mass_sq : load ⬝ᵥ load = (29 / 80) ^ 2 := by
  unfold load
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have originMass : origin ⬝ᵥ origin = 1 := by
    change (∑ i : Node, (if i.val = 0 then (1 : ℝ) else 0) * (if i.val = 0 then 1 else 0)) = 1
    rw [Fin.sum_univ_eq_sum_range
      (f := fun i : ℕ => (if i = 0 then (1 : ℝ) else 0) * (if i = 0 then 1 else 0))]
    simp
  rw [originMass]
  ring

/-- The divided-difference recurrence with the same source coefficients at both parameters. -/
def response (shift : ℝ) (source : ℕ → ℝ) : ℕ → Node → ℝ
  | 0 => 0
  | 1 => origin
  | n + 2 => fun i =>
    2 * (path shift *ᵥ response shift source (n + 1)) i - response shift source n i +
      2 * source (n + 1) * origin i

private theorem path_zero_of_far (shift : ℝ) (i j : Node) (far : j.val + 1 < i.val) :
    path shift i j = 0 := by
  have separated : i ≠ j := by intro eq; subst j; omega
  have not_end : ¬(i = last ∧ j = last) := fun at_end => separated (at_end.1.trans at_end.2.symm)
  simp [path, show i.val + 1 ≠ j.val by omega, show j.val + 1 ≠ i.val by omega, not_end]

theorem response_zero (shift : ℝ) (source : ℕ → ℝ) (n : ℕ) (i : Node) (ahead : n ≤ i.val) :
    response shift source n i = 0 := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => rfl
  | one => simp [response, origin, show i.val ≠ 0 by omega]
  | more n earlier latest =>
    simp only [response, earlier i (by omega), origin, if_neg (show i.val ≠ 0 by omega), mul_zero, sub_zero, add_zero]
    suffices vanish : (path shift *ᵥ response shift source (n + 1)) i = 0 by rw [vanish, mul_zero]
    change (∑ j : Node, path shift i j * response shift source (n + 1) j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases beyond : n + 1 ≤ j.val
    · rw [latest j beyond, mul_zero]
    · rw [path_zero_of_far shift i j (by omega), zero_mul]

private theorem mulVec_at_frontier (shift : ℝ) (v : Node → ℝ) (i : Node) {n : ℕ}
    (hi : i.val = n + 1) (vanish : ∀ j : Node, n + 1 ≤ j.val → v j = 0) :
    (path shift *ᵥ v) i = (1 / 2) * v ⟨n, by omega⟩ := by
  let j₀ : Node := ⟨n, by omega⟩
  change (∑ j : Node, path shift i j * v j) = _
  rw [Finset.sum_eq_single j₀]
  · have separated : i ≠ j₀ := by intro same; have := congrArg Fin.val same; simp [j₀] at this; omega
    have not_end : ¬(i = last ∧ j₀ = last) := fun at_end => separated (at_end.1.trans at_end.2.symm)
    simp [path, j₀, hi, not_end, show n + 1 + 1 ≠ n by omega]
  · intro j _ different
    have not_n : j.val ≠ n := fun same => different (Fin.ext same)
    by_cases before : j.val < n
    · rw [path_zero_of_far shift i j (by omega), zero_mul]
    · rw [vanish j (by omega), mul_zero]
  · simp

theorem response_frontier (shift : ℝ) (source : ℕ → ℝ) (n : ℕ) (i : Node) (front : n = i.val + 1) :
    response shift source n i = 1 := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => omega
  | one => simp [response, origin, show i.val = 0 by omega]
  | more n _ latest =>
    have index : i.val = n + 1 := by omega
    simp only [response]
    rw [mulVec_at_frontier shift _ i index (response_zero shift source (n + 1))]
    rw [latest _ rfl, response_zero shift source n i (by omega)]
    simp [origin, show i.val ≠ 0 by omega]

private theorem path_difference (shift : ℝ) (v : Node → ℝ) (i : Node) :
    ((path shift - path 0) *ᵥ v) i = if i = last then shift * v last else 0 := by
  have entry (j : Node) : (path shift - path 0) i j = if i = last ∧ j = last then shift else 0 := by
    change path shift i j - path 0 i j = _
    simp only [path, ite_self, add_zero, add_sub_cancel_left]
  change (∑ j : Node, (path shift - path 0) i j * v j) = _
  simp only [entry, ite_mul, zero_mul]
  by_cases end_row : i = last <;> simp [end_row]

private theorem shiftedOperator_difference (shift : ℝ) :
    shiftedOperator shift - shiftedOperator 0 = -(29 / 80 : ℝ) • (path shift - path 0) := by
  simp [shiftedOperator, smul_sub]
  abel

theorem first_actions_equal (shift : ℝ) (source : ℕ → ℝ) {n : ℕ} (before : n ≤ 25) :
    (shiftedOperator shift - shiftedOperator 0) *ᵥ response 0 source n = 0 := by
  rw [shiftedOperator_difference, smul_mulVec]
  ext i
  have vanish := response_zero 0 source n last (by exact before)
  simp [path_difference, vanish]

private theorem path_agrees_before_last (shift : ℝ) (v : Node → ℝ) (vanish : v last = 0) :
    path shift *ᵥ v = path 0 *ᵥ v := by
  apply sub_eq_zero.mp
  rw [← sub_mulVec]
  ext i
  simp [path_difference, vanish]

theorem response_eq_through_26 (shift : ℝ) (source : ℕ → ℝ) {n : ℕ} (through : n ≤ 26) :
    response shift source n = response 0 source n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n earlier latest =>
    have vanish : response 0 source (n + 1) last = 0 := response_zero 0 source (n + 1) last (by change n + 1 ≤ 25; omega)
    funext i
    rw [response, latest (by omega), earlier (by omega), path_agrees_before_last shift _ vanish, response]

def score (shift edgeScore : ℝ) (y : Node → ℝ) : ℝ :=
  edgeScore - 2 * (load ⬝ᵥ y) + y ⬝ᵥ (shiftedOperator shift *ᵥ y)

private theorem score_difference (shift edgeScore : ℝ) (y : Node → ℝ) :
    score shift edgeScore y - score 0 edgeScore y = -(29 / 80) * shift * y last ^ 2 := by
  have entry (i : Node) : ((shiftedOperator shift - shiftedOperator 0) *ᵥ y) i =
      if i = last then -(29 / 80) * shift * y last else 0 := by
    rw [shiftedOperator_difference, smul_mulVec, Pi.smul_apply, smul_eq_mul, path_difference, mul_ite, mul_zero]
    ring_nf
  unfold score
  rw [show edgeScore - 2 * (load ⬝ᵥ y) + y ⬝ᵥ (shiftedOperator shift *ᵥ y) -
      (edgeScore - 2 * (load ⬝ᵥ y) + y ⬝ᵥ (shiftedOperator 0 *ᵥ y)) =
      y ⬝ᵥ (shiftedOperator shift *ᵥ y) - y ⬝ᵥ (shiftedOperator 0 *ᵥ y) by ring,
    ← dotProduct_sub, ← sub_mulVec]
  simp [dotProduct, entry, mul_ite]
  ring

/-- All first twenty-five reference actions can agree while the final
response is unchanged and the retained score strictly decreases. The
denominator may be the positive Chebyshev normalization at step twenty-six. -/
theorem final_action_needed (source : ℕ → ℝ) (edgeScore : ℝ) {denominator : ℝ}
    (denominator_ne : denominator ≠ 0) :
    (∀ n ≤ 25, ∀ scale : ℝ,
      (shiftedOperator (1 / 4) - shiftedOperator 0) *ᵥ (scale • response 0 source n) = 0) ∧
      response (1 / 4) source 26 = response 0 source 26 ∧
      score (1 / 4) edgeScore (denominator⁻¹ • response (1 / 4) source 26) <
        score 0 edgeScore (denominator⁻¹ • response 0 source 26) := by
  have same := response_eq_through_26 (1 / 4) source (n := 26) (by decide)
  refine ⟨?_, same, ?_⟩
  · intro n hn scale
    rw [mulVec_smul, first_actions_equal (1 / 4) source hn, smul_zero]
  · rw [same, ← sub_neg]
    rw [score_difference, Pi.smul_apply, smul_eq_mul, response_frontier 0 source 26 last rfl, mul_one]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (inv_ne_zero denominator_ne))

abbrev Eliminated := EuclideanSpace ℝ Node
abbrev Retained := EuclideanSpace ℝ (Fin 15)

/-- The shifted path matrix acting on the Euclidean eliminated space. -/
def hilbertOperator (shift : ℝ) : Eliminated →ₗ[ℝ] Eliminated :=
  let coordinates := WithLp.linearEquiv 2 ℝ (Node → ℝ)
  coordinates.symm.toLinearMap.comp ((shiftedOperator shift).mulVecLin.comp coordinates.toLinearMap)

/-- The same load at both endpoints, supported on the first retained coordinate. -/
def hilbertLoad : Retained →ₗ[ℝ] Eliminated :=
  ((LinearMap.proj (0 : Fin 15)).comp (WithLp.linearEquiv 2 ℝ (Fin 15 → ℝ)).toLinearMap).smulRight
    (WithLp.toLp 2 load)

def retainedDirection : Retained := WithLp.toLp 2 (Pi.single 0 1)

private theorem hilbertOperator_coordinates (shift : ℝ) (w : Eliminated) :
    WithLp.ofLp (hilbertOperator shift w) = shiftedOperator shift *ᵥ WithLp.ofLp w := rfl

private theorem hilbertLoad_coordinates (v : Retained) :
    WithLp.ofLp (hilbertLoad v) = WithLp.ofLp v 0 • load := rfl

private theorem retainedDirection_first : WithLp.ofLp retainedDirection 0 = 1 := by
  simp [retainedDirection]

private theorem hilbertOperator_symmetric (shift : ℝ) : (hilbertOperator shift).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hilbertOperator_coordinates]
  rw [dotProduct_comm (shiftedOperator shift *ᵥ WithLp.ofLp y) (WithLp.ofLp x)]
  simpa only [shiftedOperator_transpose] using
    Matrix.dotProduct_transpose_mulVec (shiftedOperator shift) (WithLp.ofLp y) (WithLp.ofLp x)

private theorem hilbertOperator_bounds {shift : ℝ} (h₀ : 0 ≤ shift) (h₁ : shift ≤ 1 / 4)
    (w : Eliminated) :
    (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (hilbertOperator shift w) w ∧
      inner ℝ (hilbertOperator shift w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2 := by
  simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    hilbertOperator_coordinates] using shiftedOperator_interval h₀ h₁ (WithLp.ofLp w)

private theorem hilbertLoad_norm_le (v : Retained) : ‖hilbertLoad v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  have hMass : ‖(WithLp.toLp 2 load : Eliminated)‖ = (29 / 80 : ℝ) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp] using load_mass_sq
  change ‖WithLp.ofLp v 0 • (WithLp.toLp 2 load : Eliminated)‖ ≤ (1 / 2 : ℝ) * ‖v‖
  rw [norm_smul, hMass]
  calc
    _ ≤ ‖v‖ * (29 / 80 : ℝ) := mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 0) (by norm_num)
    _ ≤ _ := by linarith only [norm_nonneg v]

private theorem responseArgument_coordinates (shift : ℝ) (w : Eliminated) :
    WithLp.ofLp (responseArgument (hilbertOperator shift) w) = path shift *ᵥ WithLp.ofLp w := by
  rw [responseArgument_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul,
    hilbertOperator_coordinates, ← affine_path shift, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec]

private theorem scaledPreferredResponse_coordinates (shift : ℝ) (n : ℕ) (v : Retained) :
    WithLp.ofLp (responseDenominator n • preferredResponse (hilbertOperator shift) hilbertLoad n v) =
      WithLp.ofLp v 0 • response shift responseDenominator n := by
  obtain ⟨hZero, hOne, hStep⟩ := scaledPreferredResponse_recurrence (hilbertOperator shift) hilbertLoad v
  dsimp only at hZero hOne hStep
  induction n using Nat.twoStepInduction with
  | zero => simp [hZero, response]
  | one =>
    rw [hOne, WithLp.ofLp_smul, hilbertLoad_coordinates]
    ext i
    simp only [response, load, Pi.smul_apply, smul_eq_mul]
    ring
  | more n earlier latest =>
    rw [hStep, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, responseArgument_coordinates,
      earlier, latest, mulVec_smul, WithLp.ofLp_smul, hilbertLoad_coordinates]
    ext i
    simp only [response, load, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- The path recurrence, divided by the registered first-kind denominator, is the actual response. -/
theorem preferredResponse_coordinates (shift : ℝ) (n : ℕ) (v : Retained) :
    WithLp.ofLp (preferredResponse (hilbertOperator shift) hilbertLoad n v) =
      (responseDenominator n)⁻¹ • (WithLp.ofLp v 0 • response shift responseDenominator n) := by
  rw [← scaledPreferredResponse_coordinates, WithLp.ofLp_smul, smul_smul,
    inv_mul_cancel₀ (responseDenominator_pos n).ne', one_smul]

private theorem hilbertDifference_coordinates (shift : ℝ) (w : Eliminated) :
    WithLp.ofLp ((hilbertOperator shift - hilbertOperator 0) w) =
      (shiftedOperator shift - shiftedOperator 0) *ᵥ WithLp.ofLp w := by
  rw [LinearMap.sub_apply, WithLp.ofLp_sub, hilbertOperator_coordinates, hilbertOperator_coordinates,
    sub_mulVec]

private theorem responseScore_coordinates (shift : ℝ) :
    responseScore (hilbertOperator shift) hilbertLoad 0
      (preferredResponse (hilbertOperator shift) hilbertLoad 26) retainedDirection =
      score shift 0 ((responseDenominator 26)⁻¹ • response shift responseDenominator 26) := by
  simp only [responseScore, score, LinearMap.zero_apply, inner_zero_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hilbertOperator_coordinates,
    hilbertLoad_coordinates, preferredResponse_coordinates, retainedDirection_first, one_smul]
  rw [dotProduct_comm load]

/-- The first twenty-five normalized action maps can vanish, with identical load,
retained form, and final polynomial response, while the score strictly decreases. -/
theorem preferred_final_action_needed :
    (∀ shift ∈ Set.Icc (0 : ℝ) (1 / 4), (hilbertOperator shift).IsSymmetric ∧
      ∀ w, (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (hilbertOperator shift w) w ∧
        inner ℝ (hilbertOperator shift w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2) ∧
    (∀ v, ‖hilbertLoad v‖ ≤ (1 / 2 : ℝ) * ‖v‖) ∧
    (∀ n ≤ 25, (hilbertOperator (1 / 4) - hilbertOperator 0).comp
      (preferredResponse (hilbertOperator 0) hilbertLoad n) = 0) ∧
    preferredResponse (hilbertOperator (1 / 4)) hilbertLoad 26 =
      preferredResponse (hilbertOperator 0) hilbertLoad 26 ∧
    (hilbertOperator (1 / 4) - hilbertOperator 0)
      (preferredResponse (hilbertOperator 0) hilbertLoad 26 retainedDirection) ≠ 0 ∧
    responseScore (hilbertOperator (1 / 4)) hilbertLoad 0
      (preferredResponse (hilbertOperator (1 / 4)) hilbertLoad 26) retainedDirection <
      responseScore (hilbertOperator 0) hilbertLoad 0
        (preferredResponse (hilbertOperator 0) hilbertLoad 26) retainedDirection := by
  have hDenom := (responseDenominator_pos 26).ne'
  obtain ⟨_, hSame, hDrop⟩ := final_action_needed responseDenominator 0 hDenom
  refine ⟨fun shift h => ⟨hilbertOperator_symmetric shift, hilbertOperator_bounds h.1 h.2⟩,
    hilbertLoad_norm_le, ?_, ?_, ?_, ?_⟩
  · intro n hn
    apply LinearMap.ext
    intro v
    apply WithLp.ofLp_injective 2
    rw [LinearMap.comp_apply, hilbertDifference_coordinates, preferredResponse_coordinates,
      mulVec_smul, mulVec_smul, first_actions_equal _ _ hn]
    simp
  · apply LinearMap.ext
    intro v
    apply WithLp.ofLp_injective 2
    rw [preferredResponse_coordinates, preferredResponse_coordinates, hSame]
  · intro zero
    have h := congrArg (fun w : Eliminated => WithLp.ofLp w last) zero
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at h
    rw [hilbertDifference_coordinates, preferredResponse_coordinates, retainedDirection_first,
      one_smul, mulVec_smul, shiftedOperator_difference, smul_mulVec, Pi.smul_apply, Pi.smul_apply,
      path_difference, if_pos rfl, response_frontier 0 responseDenominator 26 last rfl, mul_one,
      smul_eq_mul, smul_eq_mul] at h
    exact (mul_ne_zero (inv_ne_zero hDenom) (by norm_num)) h
  · rw [responseScore_coordinates, responseScore_coordinates]
    exact hDrop

end

end Navier.RegisteredSchur.LastAction

/-- info: 'Navier.RegisteredSchur.LastAction.final_action_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.LastAction.final_action_needed

/-- info: 'Navier.RegisteredSchur.LastAction.shiftedOperator_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.LastAction.shiftedOperator_interval

/--
info: 'Navier.RegisteredSchur.LastAction.preferred_final_action_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.LastAction.preferred_final_action_needed
