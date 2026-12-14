import Max.Arithmetic.DyadicDeletionCutoff
import Max.Arithmetic.DyadicDeletionPeriodic
import Max.Arithmetic.DyadicPencilBudget

/-!. The coefficient envelope is concave. Only a collision at a
neighboring depth can spoil the actual midpoint inequality. -/

namespace Max.Arithmetic.DyadicExceptionalDepths

open Finset

set_option autoImplicit false

/-- Test both neighbors against the same coefficient attaining the middle
minimum. Empty families and zero coefficients retain infinite depth. -/
theorem concave {ι : Type*} [Fintype ι] {M : ℕ} (c : Family ι M) (V : ℕ) :
    envelope c V + envelope c (V + 2) ≤ envelope c (V + 1) + envelope c (V + 1) := by
  by_cases h : (univ : Finset (ι × Fin (M + 1))).Nonempty
  · obtain ⟨⟨i, j⟩, _, hit⟩ := exists_mem_eq_inf _ h (fun z => weight c (V + 1) z.1 z.2)
    change envelope c (V + 1) = weight c (V + 1) i j at hit
    rw [hit]
    apply (add_le_add (envelope_le i j) (envelope_le i j)).trans_eq
    simp only [weight, add_add_add_comm (DyadicExchange.depth (c i j)) _
      (DyadicExchange.depth (c i j)), ← ENat.coe_add]
    rw [show j.val * V + j.val * (V + 2) = j.val * (V + 1) + j.val * (V + 1) by ring]
  · rw [not_nonempty_iff_eq_empty] at h
    simp only [envelope, h, inf_empty, le_refl]

end Max.Arithmetic.DyadicExceptionalDepths

namespace Max.Arithmetic.DyadicPencil.Evaluation

open Module DyadicBlock DyadicExchange Finset

set_option autoImplicit false

noncomputable section

variable {n V : ℕ}

/-- The sharp threshold from `actual_threshold` at slope nine. -/
def actualDepth (n V : ℕ) := ambientDepth n V + coupled n (2 ^ V)

/-- The excess of the actual depth over coefficient content. -/
def excess (n V : ℕ) := coupled n (2 ^ V) - simplified n (2 ^ V)

theorem actual_eq (hn : 1 ≤ n) (hv : 3 ≤ V) :
    (actualDepth n V : ℕ∞) = weightedDepth n V + excess n V := by
  rw [envelope_eq hn hv, ← ENat.coe_add, ENat.coe_inj]
  unfold actualDepth excess
  omega

/-- The ordering of the two lengths is immaterial. A positive tie must
be separated in the binary quotient. -/
def Separated (n : ℕ) (h : ℤ) : Prop :=
  p n h = q n h → 0 < p n h → finrank Binary (Q n h) = 2 * p n h

theorem excess_zero_iff (n V : ℕ) : excess n V = 0 ↔ Separated n (2 ^ V) := by
  let h : ℤ := 2 ^ V
  have hm := endpoint_max _ _ _ ⟨_, kill_alpha n h⟩ ⟨_, kill_beta n h⟩
  have hd := deletion_iff n h
  have hs := simplified_add n h
  have hc := coupled_add n h
  have dom := dominant _ _ _ ⟨_, kill_alpha n h⟩ ⟨_, kill_beta n h⟩
  change coupled n h - simplified n h = 0 ↔ Separated n h
  unfold Separated p q at *
  omega

/-- The argument is the center depth. Both neighbors must be admissible. -/
def ConcaveAt (n V : ℕ) : Prop :=
  actualDepth n (V - 1) + actualDepth n (V + 1) ≤ 2 * actualDepth n V

/-- A collision in the middle can only help this inequality. -/
theorem concave_of_endpoints (hn : 1 ≤ n) (hv : 4 ≤ V)
    (hl : excess n (V - 1) = 0) (hr : excess n (V + 1) = 0) : ConcaveAt n V := by
  have h := DyadicExceptionalDepths.concave
    (DyadicExceptionalDepths.coefficients (minor n 1) (6 * n)) (V - 1)
  rw [show V - 1 + 2 = V + 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ V)] at h
  unfold ConcaveAt
  rw [two_mul, ← ENat.coe_le_coe, ENat.coe_add, ENat.coe_add, actual_eq hn (by omega : 3 ≤ V - 1),
    actual_eq hn (by omega : 3 ≤ V + 1), actual_eq hn (by omega : 3 ≤ V),
    hl, hr, Nat.cast_zero, add_zero, add_zero]
  exact h.trans (add_le_add le_self_add le_self_add)

theorem concave_of_separated (hn : 1 ≤ n) (hv : 4 ≤ V)
    (hl : Separated n (2 ^ (V - 1))) (hr : Separated n (2 ^ (V + 1))) : ConcaveAt n V :=
  concave_of_endpoints hn hv ((excess_zero_iff _ _).mpr hl) ((excess_zero_iff _ _).mpr hr)

theorem concave_of_cutoff (hn : 1 ≤ n) (hv : 11 * n ≤ 2 * V + 2) : ConcaveAt n V := by
  apply concave_of_separated hn (by omega)
  · unfold Separated
    rw [Deletion.cutoff_q hn (by omega : 11 * n ≤ 2 * (V - 1) + 4)]
    omega
  · unfold Separated
    rw [Deletion.cutoff_q hn (by omega : 11 * n ≤ 2 * (V + 1) + 4)]
    omega

theorem concave_of_dvd (hn : 1 ≤ n) (hv : 4 ≤ V) (h : 2 ^ (V - 1) ∣ n) :
    ConcaveAt n V := by
  apply concave_of_endpoints hn hv <;> unfold excess <;>
    rw [Deletion.periodic_cost hn (by omega) ((pow_dvd_pow 2 (by omega)).trans h),
      Nat.sub_self]

/-- Each tied coefficient depth can affect at most two midpoint tests.
The bound counts possible failures, without assuming deletion. -/
theorem concavity_budget (hn : 1 ≤ n) :
    ∃ S : Finset ℕ, S.card ≤ 6 * n ∧ ∀ V, 4 ≤ V → V ∉ S → ConcaveAt n V := by
  obtain ⟨T, hcard, _, hgood⟩ := exceptional_budget hn
  have good (W : ℕ) (hw : 3 ≤ W) (hout : W ∉ T) : excess n W = 0 := by
    have test := hgood W hw hout _ (scale_depth W) (actualDepth n W)
    rw [actual_threshold hn hw (scale_depth W), envelope_eq hn hw, ENat.coe_le_coe] at test
    have le := test.mp le_rfl
    unfold excess
    unfold actualDepth at le
    omega
  refine ⟨T.image (· + 1) ∪ T.image (· - 1), ?_, ?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  intro V hv h
  rw [mem_union, not_or] at h
  exact concave_of_endpoints hn hv
    (good _ (by omega) (fun h' => h.1 (mem_image.mpr ⟨V - 1, h', by omega⟩)))
    (good _ (by omega) (fun h' => h.2 (mem_image.mpr ⟨V + 1, h', by simp⟩)))

end
end Max.Arithmetic.DyadicPencil.Evaluation
