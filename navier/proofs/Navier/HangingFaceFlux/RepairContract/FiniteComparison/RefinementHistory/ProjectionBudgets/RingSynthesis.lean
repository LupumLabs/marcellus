import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.RingMasks
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt

/-! # The five-slot physical Gram budget

Slots are west, south, center, north, east. A boundary or constrained slot can be
absent. The geometric input identifies the physical inner products of the active
slots. The finite-dimensional lower bound is proved on the full cross. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RingMasks

noncomputable section

/-- Full-domain squared-gradient Gram matrix of the five interior hats used as the
reference stencil. A physical edit identifies its own available entries with this matrix. -/
def fiveGram : Matrix (Fin 5) (Fin 5) ℝ := (1 / 3 : ℝ) •
  !![8, -1, -1, -1, 0; -1, 8, -1, 0, -1; -1, -1, 8, -1, -1;
    -1, 0, -1, 8, -1; 0, -1, -1, -1, 8]

private def outerCycle (a : Fin 5 → ℝ) : ℝ :=
  a 0 * a 1 + a 1 * a 4 + a 4 * a 3 + a 3 * a 0

private def centerEdges (a : Fin 5 → ℝ) : ℝ :=
  a 2 * (a 0 + a 1 + a 4 + a 3)

private def outerSq (a : Fin 5 → ℝ) : ℝ := a 0 ^ 2 + a 1 ^ 2 + a 4 ^ 2 + a 3 ^ 2

private theorem splitSq (a : Fin 5 → ℝ) : coeffSq a = outerSq a + a 2 ^ 2 := by
  simp [coeffSq, outerSq, Fin.sum_univ_succ]
  ring

private theorem gram_polynomial (a : Fin 5 → ℝ) :
    a ⬝ᵥ (fiveGram *ᵥ a) = (8 * coeffSq a - 2 * (outerCycle a + centerEdges a)) / 3 := by
  simp [fiveGram, coeffSq, outerCycle, centerEdges, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem weighted_edge (r x y : ℝ) (hr : 0 < r) : 2 * x * y ≤ r * x ^ 2 + y ^ 2 / r := by
  apply (mul_le_mul_iff_right₀ hr).mp
  field_simp [hr.ne']
  nlinarith only [sq_nonneg (r * x - y)]

/-- Weight the center edges by the positive ratio `r`. The outer cycle contributes
two incidences per outer slot and the center has four incident edges. -/
private theorem five_lower_of_ratio (a : Fin 5 → ℝ) {r L : ℝ} (hr : 0 < r)
    (outer : 2 + r ≤ L) (center : 4 / r ≤ L) :
    ((8 - L) / 3) * coeffSq a ≤ a ⬝ᵥ (fiveGram *ᵥ a) := by
  have cycle : 2 * outerCycle a ≤ 2 * outerSq a := by
    unfold outerCycle outerSq
    nlinarith only [sq_nonneg (a 0 - a 1), sq_nonneg (a 1 - a 4),
      sq_nonneg (a 4 - a 3), sq_nonneg (a 3 - a 0)]
  have star : 2 * centerEdges a ≤ r * outerSq a + (4 / r) * a 2 ^ 2 := by
    unfold centerEdges outerSq
    calc
      _ = 2 * a 0 * a 2 + 2 * a 1 * a 2 + 2 * a 4 * a 2 + 2 * a 3 * a 2 := by ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add (weighted_edge r (a 0) (a 2) hr)
        (weighted_edge r (a 1) (a 2) hr)) (weighted_edge r (a 4) (a 2) hr)) (weighted_edge r (a 3) (a 2) hr)
      _ = _ := by ring
  have h₁ := mul_le_mul_of_nonneg_right outer (show 0 ≤ outerSq a by unfold outerSq; positivity)
  have h₂ := mul_le_mul_of_nonneg_right center (sq_nonneg (a 2))
  rw [gram_polynomial, splitSq]
  linarith only [cycle, star, h₁, h₂]

/-- The diagonal-dominance lower bound uses only rational weights. -/
theorem fiveGram_lower_rational (a : Fin 5 → ℝ) :
    (4 / 3) * coeffSq a ≤ a ⬝ᵥ (fiveGram *ᵥ a) := by
  convert five_lower_of_ratio a (r := 1) (L := 4) (by norm_num) (by norm_num) (by norm_num) using 1
  norm_num

/-- The sharp lower constant for the five-point cross. -/
def fiveKappa : ℝ := (7 - Real.sqrt 5) / 3

private theorem sqrt_five_bound : Real.sqrt 5 < 16 / 7 :=
  (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem fiveKappa_pos : 0 < fiveKappa := by unfold fiveKappa; linarith only [sqrt_five_bound]

/-- The center-to-outer ratio `√5 − 1` gives the lower bound for the actual five-node Gram. -/
theorem fiveGram_lower (a : Fin 5 → ℝ) : fiveKappa * coeffSq a ≤ a ⬝ᵥ (fiveGram *ᵥ a) := by
  have root := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  have hr : 0 < Real.sqrt 5 - 1 := by
    have h := (Real.lt_sqrt (by norm_num : 0 ≤ (1 : ℝ))).2 (show (1 : ℝ) ^ 2 < 5 by norm_num)
    linarith only [h]
  have hc : 4 / (Real.sqrt 5 - 1) ≤ 1 + Real.sqrt 5 := by
    apply (div_le_iff₀ hr).2
    nlinarith only [root]
  have sharp := five_lower_of_ratio a hr (L := 1 + Real.sqrt 5) (by linarith) hc
  convert sharp using 1
  unfold fiveKappa
  ring

/-- Equality is attained, with all four outer coefficients one and center `√5 − 1`. -/
theorem fiveGram_lower_attained : ∃ a : Fin 5 → ℝ, 0 < coeffSq a ∧
    a ⬝ᵥ (fiveGram *ᵥ a) = fiveKappa * coeffSq a := by
  refine ⟨![1, 1, Real.sqrt 5 - 1, 1, 1], ?_, ?_⟩
  · simp [coeffSq, Fin.sum_univ_succ]
    positivity
  · rw [gram_polynomial]
    simp [coeffSq, outerCycle, centerEdges, fiveKappa, Fin.sum_univ_succ]
    have root := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
    have cube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, root]
    nlinarith only [root, cube]

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A placement of one edit's nonzero coefficient differences in the five geometric slots.
Missing slots contribute zero, and a mode cannot occupy two slots. The supplied Gram
entries refer to the fixed ambient physical inner product. -/
structure EditStencil (modes : ι → E) (d : ι → ℝ) where
  slot : Fin 5 → Option ι
  unique_slot : ∀ {j k u}, slot j = some u → slot k = some u → j = k
  covers : ∀ u, d u ≠ 0 → ∃ j, slot j = some u
  gram : ∀ {j k u v}, slot j = some u → slot k = some v → d u ≠ 0 → d v ≠ 0 →
    inner ℝ (modes u) (modes v) = fiveGram j k

namespace EditStencil

variable {modes : ι → E} {d : ι → ℝ}

private theorem sum_slots (s : EditStencil modes d) {F : Type*} [AddCommMonoid F]
    (f : ι → F) (zero : ∀ u, d u = 0 → f u = 0) :
    (∑ j, (s.slot j).elim 0 f) = ∑ u, f u := by
  classical
  have row (j : Fin 5) : (s.slot j).elim 0 f = ∑ u, if s.slot j = some u then f u else 0 := by
    cases h : s.slot j with
    | none => simp
    | some u => simp
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : d u = 0
  · simp [zero u hu]
  obtain ⟨j, hj⟩ := s.covers u hu
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro k _ hk
    exact if_neg (fun h => hk (s.unique_slot h hj))
  · simp

/-- Filling the missing slots with zero preserves both the coefficient norm and
the physical Gram quadratic form of the edit. -/
theorem five_slot_identity (s : EditStencil modes d) :
    ∃ a : Fin 5 → ℝ, coeffSq a = coeffSq d ∧
      ‖synthesis modes d‖ ^ 2 = a ⬝ᵥ (fiveGram *ᵥ a) := by
  let a (j : Fin 5) := (s.slot j).elim 0 d
  let hats (j : Fin 5) := (s.slot j).elim 0 modes
  have hs {j k : Fin 5} (hj : a j ≠ 0) (hk : a k ≠ 0) :
      inner ℝ (hats j) (hats k) = fiveGram j k := by
    obtain h | ⟨u, hu⟩ := Option.eq_none_or_eq_some (s.slot j)
    · simp [a, h] at hj
    obtain h | ⟨v, hv⟩ := Option.eq_none_or_eq_some (s.slot k)
    · simp [a, h] at hk
    simpa only [hats, hu, hv, Option.elim_some] using
      s.gram hu hv (by simpa [a, hu] using hj) (by simpa [a, hv] using hk)
  refine ⟨a, ?_, ?_⟩
  · have entry (j : Fin 5) : a j ^ 2 = (s.slot j).elim 0 (fun u => d u ^ 2) := by
      cases h : s.slot j <;> simp [a, h]
    unfold coeffSq
    simp_rw [entry]
    exact s.sum_slots _ (fun _ h => by simp [h])
  · have represented : synthesis hats a = synthesis modes d := by
      have entry (j : Fin 5) : a j • hats j = (s.slot j).elim 0 (fun u => d u • modes u) := by
        cases h : s.slot j <;> simp [a, hats, h]
      unfold synthesis
      simp_rw [entry]
      exact s.sum_slots _ (fun _ h => by simp [h])
    rw [← represented, ← real_inner_self_eq_norm_sq,
      inner_synthesis hats hats a a (fun j k => inner ℝ (hats j) (hats k)) (fun _ _ => rfl)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hj : a j = 0
    · simp [hj]
    by_cases hk : a k = 0
    · simp [hk]
    rw [hs hj hk]

theorem lower (s : EditStencil modes d) : fiveKappa * coeffSq d ≤ ‖synthesis modes d‖ ^ 2 := by
  obtain ⟨a, hc, hf⟩ := s.five_slot_identity
  rw [← hc, hf]
  exact fiveGram_lower a

theorem lower_rational (s : EditStencil modes d) : (4 / 3) * coeffSq d ≤ ‖synthesis modes d‖ ^ 2 := by
  obtain ⟨a, hc, hf⟩ := s.five_slot_identity
  rw [← hc, hf]
  exact fiveGram_lower_rational a

end EditStencil

/-- Physical data that bind one finite edit history to fixed coefficient masks and
their five-slot local Grams. Geometric mesh admission must supply these facts. -/
structure StencilHistory (modes : ι → E) (x : ℕ → E) (n : ℕ) where
  anchor : E
  coeff : ℕ → ι → ℝ
  mask : ℕ → Finset ι
  erase_step : ∀ k < n, coeff (k + 1) = erase (mask k) (coeff k)
  represents : ∀ k ≤ n, x k = anchor + synthesis modes (coeff k)
  stencil : ∀ k < n, EditStencil modes (coeff k - coeff (k + 1))

namespace StencilHistory

variable {modes : ι → E} {x : ℕ → E} {n : ℕ}

private theorem step_change (h : StencilHistory modes x n) {k : ℕ} (hk : k < n) :
    x k - x (k + 1) = synthesis modes (h.coeff k - h.coeff (k + 1)) := by
  rw [h.represents k hk.le, h.represents (k + 1) hk, add_sub_add_left_eq_sub]
  simp only [synthesis, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The physical squared displacement for arbitrary histories with the supplied upper bound. -/
theorem endpoint_le_sharp (h : StencilHistory modes x n) {B : ℝ} (hB : 0 ≤ B)
    (upper : ∀ a, ‖synthesis modes a‖ ^ 2 ≤ B * coeffSq a) :
    ‖x 0 - x n‖ ^ 2 ≤ (B / fiveKappa) * squaredLoss x n := by
  apply endpoint_sq_le modes h.anchor h.mask h.coeff x n hB fiveKappa_pos h.erase_step h.represents upper
  intro k hk
  rw [h.step_change hk]
  exact (h.stencil k hk).lower

/-- The rational fallback uses the diagonal lower bound `4/3` and upper bound `44`. -/
theorem endpoint_le_33 (h : StencilHistory modes x n)
    (upper : ∀ a, ‖synthesis modes a‖ ^ 2 ≤ 44 * coeffSq a) :
    ‖x 0 - x n‖ ^ 2 ≤ 33 * squaredLoss x n := by
  have hb := endpoint_sq_le modes h.anchor h.mask h.coeff x n (by norm_num : (0 : ℝ) ≤ 44)
    (by norm_num : (0 : ℝ) < 4 / 3) h.erase_step h.represents upper (fun k hk => by
      rw [h.step_change hk]
      exact (h.stencil k hk).lower_rational)
  norm_num at hb
  exact hb

/-- The sharp five-hat lower bound improves the rational displacement factor to 28. -/
theorem endpoint_le_28 (h : StencilHistory modes x n)
    (upper : ∀ a, ‖synthesis modes a‖ ^ 2 ≤ 44 * coeffSq a) :
    ‖x 0 - x n‖ ^ 2 ≤ 28 * squaredLoss x n := by
  have ratio : 44 / fiveKappa ≤ 28 := by
    apply (div_le_iff₀ fiveKappa_pos).2
    unfold fiveKappa
    linarith only [sqrt_five_bound]
  exact (h.endpoint_le_sharp (by norm_num) upper).trans (mul_le_mul_of_nonneg_right ratio
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A strict positive margin survives whenever it exceeds the factor-28 physical budget. -/
theorem positive_of_margin (h : StencilHistory modes x n)
    (upper : ∀ a, ‖synthesis modes a‖ ^ 2 ≤ 44 * coeffSq a) (row : E →L[ℝ] ℝ)
    (initial : 0 < row (x 0)) (margin : ‖row‖ ^ 2 * (28 * squaredLoss x n) < row (x 0) ^ 2) :
    0 < row (x n) :=
  positive_of_endpoint_sq row (h.endpoint_le_28 upper) initial margin

/-- For a unit observation moving from `a>0` to at most `-b`, the physical loss is
at least `(a+b)²/28`. Neither mesh closure nor a bound on the word length is needed. -/
theorem reversal_loss (h : StencilHistory modes x n)
    (upper : ∀ a, ‖synthesis modes a‖ ^ 2 ≤ 44 * coeffSq a) (row : E →L[ℝ] ℝ)
    (unit : ‖row‖ = 1) (initial : 0 < row (x 0)) {b : ℝ} (hb : 0 ≤ b)
    (final : row (x n) ≤ -b) : (row (x 0) + b) ^ 2 / 28 ≤ squaredLoss x n := by
  have loss := reversal_cost row initial hb final (h.endpoint_le_28 upper)
  rw [unit, one_pow, one_mul] at loss
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 28)).2 (by linarith only [loss])

end StencilHistory

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RingMasks
