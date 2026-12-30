import Max.Hypotheses.PolyMax.Projective.Isolation
import Max.Hypotheses.PolyMax.Projective.Compact
import Max.Hypotheses.PolyMax.Projective.Generic

/-! # Every pole-free ordered solution is isolated, including singular ones -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {n b : ℕ} {d w c : Fin n → ℝ} {r : Fin b → ℝ}
  {z : Fin b → ℂ}

/-- The row order, set to zero off the locus where a finite order exists. -/
def rowOrder (d w : Fin n → ℝ) (u : ℂ) : ℕ :=
  if h : ∃ k, Order d w u k then Nat.find h else 0

theorem Order.eq {u : ℂ} {k : ℕ} (h : Order d w u k) : rowOrder d w u = k := by
  rw [rowOrder,dif_pos (show ∃ k, Order d w u k from ⟨k,h⟩)]
  exact Order.unique (Nat.find_spec _) h

theorem order_spec (hd : Function.Injective d) (nw : ∃ j, w j ≠ 0)
    {u : ℂ} (off : ∀ j, form (d j) u ≠ 0) (zero : row d w u = 0) :
    0 < rowOrder d w u ∧ rowOrder d w u < n ∧ Order d w u (rowOrder d w u) := by
  obtain ⟨k,hk,lt,h⟩ := exists_order hd nw off zero
  rw [h.eq]
  exact ⟨hk,lt,h⟩

theorem weights_nonzero (nc : ∃ j, c j ≠ 0) (r : Fin b → ℝ) (hn : NoPole d z) :
    ∃ j, weights d c r z j ≠ 0 := by
  obtain ⟨j,h⟩ := nc
  exact ⟨j,mul_ne_zero h (Generic.prod_factor_ne hn r j)⟩

theorem thaw_weights (c : Fin n → ℝ) (r : Fin b → ℝ) (hn : NoPole d z) :
    thaw d (weights d c r z) r z = c := by
  funext j
  exact mul_div_cancel_right₀ _ (Generic.prod_factor_ne hn r j)

theorem frozen_isolation (hd : Function.Injective d) (nc : ∃ j, c j ≠ 0)
    (hr : ∀ i, 0 ≤ r i) (hn : NoPole d z) (eq : system d c r z = 0) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
      system d (thaw d (weights d c r z) (t • r) z) (t • r) y = 0 → y = z := by
  have bound := isolation_of_noPole hd (weights_nonzero nc r hn) hn
    (fun i => congrFun eq i) ‖r‖
  filter_upwards [bound] with y hy t ht
  refine hy _ fun i => ?_
  rw [Pi.smul_apply,smul_eq_mul]
  exact ⟨mul_nonneg ht.1 (hr i),(mul_le_of_le_one_left (hr i) ht.2).trans
    ((le_abs_self _).trans (norm_le_pi_norm r i))⟩

theorem isolated (hd : Function.Injective d) (nc : ∃ j, c j ≠ 0)
    (hr : ∀ i, 0 ≤ r i) (hn : NoPole d z) (eq : system d c r z = 0) :
    ∀ᶠ y in 𝓝 z, system d c r y = 0 → y = z := by
  filter_upwards [frozen_isolation hd nc hr hn eq] with y hy
  simpa only [one_smul,thaw_weights _ _ hn] using hy 1 (right_mem_Icc.mpr zero_le_one)

theorem finite_solutions [NeZero n] (hd : Function.Injective d) (first : d 0 = 0)
    (nz : ∀ j, c j ≠ 0) (hr : ∀ i, 0 ≤ r i) :
    {y | NoPole d y ∧ system d c r y = 0}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖r‖
  obtain ⟨K,compact,pole,trap⟩ := Compact.trapped hd first (isCompact_singleton (x := c))
    (by rintro _ rfl; exact nz) b N
  have ub (i : Fin b) : r i ∈ Icc (0 : ℝ) N :=
    ⟨hr i, (le_abs_self _).trans ((norm_le_pi_norm r i).trans hN.le)⟩
  have cont : ContinuousOn (system d c r) K :=
    fun y hy => (smooth c r (pole y hy) (k := 1)).continuousAt.continuousWithinAt
  have ck := compact.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed compact.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left
  refine (ck.finite ?_).subset fun y hy => ⟨trap c rfl r ub y hy.1 hy.2,hy.2⟩
  refine isDiscrete_iff_forall_exists_isOpen.mpr fun y hy => ?_
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (isolated hd ⟨0,nz 0⟩ hr (pole y hy.1) hy.2)
  exact ⟨U,op,Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨mem,hy⟩,fun _ h => sub h.1 h.2.2⟩⟩

end
end Max.Hypotheses.PolyMax.Projective
