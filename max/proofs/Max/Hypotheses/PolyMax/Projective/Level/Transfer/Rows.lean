import Max.Hypotheses.PolyMax.Projective.Level.Transfer.Invert

/-! # The full system satisfied by an inverted level -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α s : ℝ} {Q : ℝ[X]}

/-- The pole of the inversion, one unit to the left of the first node. -/
def pole (t : Fin (n+1) → ℝ) : ℝ := t 0 - 1

/-- Zero, then the inverted nodes in increasing order. -/
def nodes (t : Fin (n+1) → ℝ) : Fin (n+2) → ℝ :=
  Fin.cons 0 fun i => (t i.rev - pole t)⁻¹

/-- Minus the level at the new node, then the reweighted coefficients in the new order. -/
def coeffs (t c : Fin (n+1) → ℝ) (α : ℝ) (a : ℕ) (s : ℝ) : Fin (n+2) → ℝ :=
  Fin.cons (-s) fun i => c i.rev * (t i.rev - pole t) ^ ((2*a+1 : ℝ) - (2*a+2)*α)

theorem one_le_sub_pole (ht : StrictMono t) (j : Fin (n+1)) : 1 ≤ t j - pole t := by
  have := ht.monotone (Fin.zero_le j)
  unfold pole
  linarith

theorem sub_pole_pos (ht : StrictMono t) (j : Fin (n+1)) : 0 < t j - pole t :=
  zero_lt_one.trans_le (one_le_sub_pole ht j)

theorem nodes_strict (ht : StrictMono t) : StrictMono (nodes t) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  cases i using Fin.cases
  · simpa [nodes] using sub_pole_pos ht (Fin.last n)
  · rw [← Fin.succ_castSucc,nodes,Fin.cons_succ,Fin.cons_succ]
    exact inv_strictAnti₀ (sub_pole_pos ht _)
      (sub_lt_sub_right (ht (Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ)) _)

theorem coeffs_nonzero (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (hs : s ≠ 0) (α : ℝ) (a : ℕ)
    (i : Fin (n+2)) : coeffs t c α a s i ≠ 0 := by
  cases i using Fin.cases
  · simpa [coeffs] using hs
  · rw [coeffs,Fin.cons_succ]
    exact mul_ne_zero (nz _) (Real.rpow_pos_of_pos (sub_pole_pos ht _) _).ne'

private theorem test {k : ℕ} (mom : ∀ m < k, ∑ j, c j * t j^m / (Q.eval (t j))^α = 0)
    {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    ∑ j, c j * p.eval (t j) / (Q.eval (t j))^α =
      p.coeff k * ∑ j, c j * t j^k / (Q.eval (t j))^α := by
  have e (j) : c j * p.eval (t j) / (Q.eval (t j))^α =
      ∑ m ∈ range (k+1), p.coeff m * (c j * t j^m / (Q.eval (t j))^α) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),mul_sum,sum_div]
    exact sum_congr rfl fun m _ => by ring
  simp_rw [e]
  rw [sum_comm,sum_range_succ,← mul_sum,sum_eq_zero,zero_add]
  intro m hm
  rw [← mul_sum,mom m (mem_range.mp hm),mul_zero]

private theorem shifted {k m : ℕ} (mom : ∀ l < k, ∑ j, c j * t j^l / (Q.eval (t j))^α = 0)
    (hm : m ≤ k) (v : ℝ) :
    ∑ j, c j * (t j - v)^m / (Q.eval (t j))^α =
      (m.choose k : ℝ) * ∑ j, c j * t j^k / (Q.eval (t j))^α := by
  have e := test mom (p := (X + C (-v))^m) ((natDegree_pow_X_add_C m (-v)).le.trans hm)
  simp only [eval_pow,eval_add,eval_X,eval_C,← sub_eq_add_neg,coeff_X_add_C_pow] at e
  rw [e,Nat.sub_eq_zero_of_le hm,pow_zero,one_mul]

private theorem term {u q w : ℝ} (hu : 0 < u) (hq : 0 < q) (hw : 0 < w) (b : ℝ) {k : ℕ}
    (hk : k ≤ 2*a+1) :
    b * u ^ ((2*a+1 : ℝ) - (2*a+2)*α) * u⁻¹^k / (q⁻¹ * (u⁻¹^(2*(a+1)) * w))^α =
      q^α * (b * u^(2*a+1-k) / w^α) := by
  have e : u ^ ((2*a+1 : ℝ) - (2*a+2)*α) = u^(2*a+1) / (u^(2*(a+1)))^α := by
    rw [Real.rpow_sub hu,← Real.rpow_natCast u (2*(a+1)),← Real.rpow_mul hu.le,
      ← Real.rpow_natCast u (2*a+1)]
    push_cast
    ring_nf
  rw [e,inv_pow,inv_pow,Real.mul_rpow (inv_nonneg.mpr hq.le) (by positivity),
    Real.mul_rpow (by positivity) hw.le,Real.inv_rpow hq.le,Real.inv_rpow (by positivity),
    show u^(2*a+1) = u^(2*a+1-k) * u^k by rw [← pow_add]; congr 1; omega]
  have := (Real.rpow_pos_of_pos hq α).ne'
  have := (Real.rpow_pos_of_pos hw α).ne'
  have := (Real.rpow_pos_of_pos (pow_pos hu (2*(a+1))) α).ne'
  field_simp

/-- Inversion about the pole sends every level into the full system on the new data. -/
theorem transfer_mem (ht : StrictMono t) (h : Q ∈ level t c α a s) :
    transfer (pole t) Q ∈ solutions (nodes t) (coeffs t c α a s) α (a+1) := by
  obtain ⟨⟨monic,size,pos,rows⟩,last⟩ := h
  have hq := pos (pole t)
  refine ⟨transfer_monic hq.ne',(transfer_natDegree hq.ne').trans size,
    transfer_pos monic (size ▸ even_two_mul (a+1)) pos _,fun k hk => ?_⟩
  have tail : ∑ i : Fin (n+1), coeffs t c α a s i.succ * nodes t i.succ^k /
        ((transfer (pole t) Q).eval (nodes t i.succ))^α =
      ∑ j, (Q.eval (pole t))^α * (c j * (t j - pole t)^(2*a+1-k) / (Q.eval (t j))^α) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i => by
      rw [Fin.revPerm_apply,nodes,coeffs,Fin.cons_succ,Fin.cons_succ,
        transfer_eval _ _ (inv_ne_zero (sub_pole_pos ht _).ne'),inv_inv,sub_add_cancel,size]
      exact term (sub_pole_pos ht _) hq (pos _) _ (by omega)
  rw [Fin.sum_univ_succ,tail,← mul_sum,shifted rows (by omega) (pole t)]
  change -s * 0^k / ((transfer (pole t) Q).eval 0)^α + _ = 0
  rw [transfer_eval_zero,monic.leadingCoeff,mul_one,Real.inv_rpow hq.le,div_inv_eq_mul,
    show ∑ j, c j * t j^(2*a+1) / (Q.eval (t j))^α = s from last]
  cases k
  · rw [pow_zero,Nat.sub_zero,Nat.choose_self,Nat.cast_one]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega),pow_succ]
    simp

/-- Inversion is injective on the rows of positive monic polynomials, hence on every level. -/
theorem transfer_injOn_rows {m : ℕ} (v : ℝ) (t c : Fin m → ℝ) (α : ℝ) (b k : ℕ) :
    Set.InjOn (transfer v) (Phase.rows t c α b k) :=
  (transfer_injOn v).mono fun _ h => And.intro h.1 (h.2.2.1 v).ne'

/-- Each level injects into the full system on the new data. -/
theorem encard_le (ht : StrictMono t) (c : Fin (n+1) → ℝ) (α : ℝ) (a : ℕ) (s : ℝ) :
    (level t c α a s).encard ≤ (solutions (nodes t) (coeffs t c α a s) α (a+1)).encard :=
  Set.encard_le_encard_of_injOn (fun _ h => transfer_mem ht h)
    ((transfer_injOn_rows (pole t) t c α (a+1) (2*a+1)).mono fun _ h => h.1)

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
