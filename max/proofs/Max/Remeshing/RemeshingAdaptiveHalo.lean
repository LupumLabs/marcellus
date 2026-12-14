import Max.BackwardEuler.PassiveFeedback

/-!
# Rational energy allocation in orthogonal remeshing directions

Each increment receives the unused squared-energy budget in the order it appears.
The contraction factor in the over-budget branch uses only field arithmetic.
-/

namespace Max.RemeshingAdaptiveHalo

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)

set_option autoImplicit false

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Keep an affordable increment and scale an unaffordable one by the ratio
of available to requested squared energy. -/
def clip (M : BilinForm K V) (b : K) (w : V) : V :=
  if M w w ≤ b then w else (b / M w w) • w

omit [IsStrictOrderedRing K] in
theorem clip_of_fits (M : BilinForm K V) {b : K} {w : V} (fits : M w w ≤ b) :
    clip M b w = w := if_pos fits

omit [IsStrictOrderedRing K] in
theorem clip_mem (M : BilinForm K V) (b : K) {U : Submodule K V} {w : V} (hw : w ∈ U) :
    clip M b w ∈ U := by
  unfold clip
  split
  · exact hw
  · exact U.smul_mem _ hw

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem energy_smul (M : BilinForm K V) (a : K) (w : V) :
    M (a • w) (a • w) = a ^ 2 * M w w := by
  rw [BilinForm.smul_left, BilinForm.smul_right]
  ring

/-- The clipped energy is at most the budget, including at zero budget. -/
theorem clip_energy_le (M : BilinForm K V) {b : K} (hb : 0 ≤ b) (w : V) :
    M (clip M b w) (clip M b w) ≤ b := by
  by_cases fits : M w w ≤ b
  · simpa only [clip_of_fits M fits] using fits
  have positive : 0 < M w w := hb.trans_lt (lt_of_not_ge fits)
  have ratio : b / M w w ≤ 1 := (div_le_one positive).2 (le_of_not_ge fits)
  simp only [clip, if_neg fits, energy_smul, pow_two, mul_assoc, div_mul_cancel₀ b positive.ne']
  exact mul_le_of_le_one_left hb ratio

/-- Budget and physical energy scale quadratically for every scalar, of either sign. -/
theorem clip_smul (M : BilinForm K V) (a b : K) (w : V) :
    clip M (a ^ 2 * b) (a • w) = a • clip M b w := by
  by_cases zero : a = 0
  · simp [zero, clip]
  have positive := sq_pos_of_ne_zero zero
  simp only [clip, energy_smul, mul_le_mul_iff_right₀ positive]
  by_cases fits : M w w ≤ b
  · simp only [if_pos fits]
  · simp only [if_neg fits, mul_div_mul_left _ _ positive.ne', smul_comm (b / M w w) a]

/-- Allocate to a finite list of supplied directions in order. An optional
preferred component in the common observation kernel can be appended last. -/
def allocate (M : BilinForm K V) (b : K) : List V → V
  | [] => 0
  | w :: ws =>
    let u := clip M b w
    u + allocate M (b - M u u) ws

omit [IsStrictOrderedRing K] in
theorem allocate_mem (M : BilinForm K V) (b : K) (ws : List V) (U : Submodule K V)
    (inside : ∀ w ∈ ws, w ∈ U) : allocate M b ws ∈ U := by
  induction ws generalizing b with
  | nil => exact U.zero_mem
  | cons w ws ih =>
    exact U.add_mem (clip_mem M b (inside w List.mem_cons_self))
      (ih _ (fun v hv => inside v (List.mem_cons_of_mem _ hv)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem energy_add_orthogonal {M : BilinForm K V} (symm : M.IsSymm)
    {v w : V} (orth : M v w = 0) :
    M (v + w) (v + w) = M v v + M w w := by
  simp only [BilinForm.add_left, BilinForm.add_right, symm.eq w v, orth, add_zero, zero_add]

/-- Orthogonality makes the budget valid for the sum of all selected increments. -/
theorem allocate_energy_le {M : BilinForm K V} (symm : M.IsSymm) {b : K} (hb : 0 ≤ b)
    (ws : List V) (orth : ws.Pairwise (fun v w => M v w = 0)) :
    M (allocate M b ws) (allocate M b ws) ≤ b := by
  induction ws generalizing b with
  | nil => simpa only [allocate, BilinForm.zero_left] using hb
  | cons w ws ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp orth
    let u := clip M b w
    have remaining : 0 ≤ b - M u u := sub_nonneg.mpr (clip_energy_le M hb w)
    have ker : allocate M (b - M u u) ws ∈ (M w).ker :=
      allocate_mem M _ ws _ head
    have cross : M u (allocate M (b - M u u) ws) = 0 := by
      change M (clip M b w) _ = 0
      unfold clip
      split
      · exact ker
      · rw [BilinForm.smul_left, show M w _ = 0 from ker, mul_zero]
    change M (u + _) (u + _) ≤ b
    rw [energy_add_orthogonal symm cross]
    linarith only [ih remaining tail]

/-- Rescaling every requested increment and the budget commutes with the entire allocation. -/
theorem allocate_smul (M : BilinForm K V) (a b : K) (ws : List V) :
    allocate M (a ^ 2 * b) (ws.map (a • ·)) = a • allocate M b ws := by
  induction ws generalizing b with
  | nil => simp [allocate]
  | cons w ws ih =>
    simp only [List.map_cons, allocate, clip_smul, energy_smul, ← mul_sub, ih, smul_add]

omit [IsStrictOrderedRing K] in
private theorem metric_nonneg {M : BilinForm K V} (hM : IsMetric M) (w : V) : 0 ≤ M w w := by
  by_cases zero : w = 0
  · simp [zero]
  · exact (hM.pos w zero).le

/-- If the unmodified prefix fits, every increment in it is taken in full.
Subsequent increments see precisely the energy left by that prefix. -/
theorem allocate_append_of_fits {M : BilinForm K V} (hM : IsMetric M) {b : K}
    (first rest : List V) (orth : (first ++ rest).Pairwise (fun v w => M v w = 0))
    (fits : M first.sum first.sum ≤ b) :
    allocate M b (first ++ rest) =
      first.sum + allocate M (b - M first.sum first.sum) rest := by
  induction first generalizing b with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp orth
    have cross : M w ws.sum = 0 :=
      (M w).ker.list_sum_mem (fun v hv => head v (List.mem_append_left _ hv))
    have split := energy_add_orthogonal hM.symm cross
    rw [List.sum_cons, split] at fits
    have headFits : M w w ≤ b := (le_add_of_nonneg_right (metric_nonneg hM _)).trans fits
    have tailFits : M ws.sum ws.sum ≤ b - M w w := by linarith only [fits]
    simp only [List.cons_append, allocate, clip_of_fits M headFits, ih tail tailFits,
      List.sum_cons, split, sub_add_eq_sub_sub, add_assoc]

end Max.RemeshingAdaptiveHalo

/-- info: 'Max.RemeshingAdaptiveHalo.allocate_energy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.allocate_energy_le

/-- info: 'Max.RemeshingAdaptiveHalo.allocate_append_of_fits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.allocate_append_of_fits

/-- info: 'Max.RemeshingAdaptiveHalo.allocate_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.allocate_smul
