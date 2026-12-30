import Max.Hypotheses.PolyMax.Height.Dependence.Simplex.Basic
import Max.Hypotheses.PolyMax.Height.Dependence.Simplex.Count
import Max.Hypotheses.PolyMax.Height.Dependence.Pullback

/-! # A linear logarithmic degree bound for a rational incidence map

For an output box of side `K`, use coefficient rows only through total
degree `6*m*K`. Each monomial of degree at most `6*m*K-d` supplies an
independent shift of the incidence equation. The remaining layers cost
less than `K^m` rows. The same input box controls the integer
kernel estimate.
-/

namespace Max.Hypotheses.PolyMax.Height.Dependence.Simplex

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ] {d B a : ℕ}

private theorem enough (hm : 0 < Fintype.card σ) (hd : 0 < d) :
    let m := Fintype.card σ
    (rows σ (level m d)).card < side m d ^ m + (rows σ (level m d - d)).card := by
  let m := Fintype.card σ
  have sub : rows σ (level m d - d) ⊆ rows σ (level m d) :=
    fun _ h => mem_rows.mpr ((mem_rows.mp h).trans (Nat.sub_le _ _))
  have bound := (layer_bound σ hm (Nat.mul_pos (by decide : 0 < 6) (side_pos hd m)) d).trans_lt
    (layers_lt hm hd)
  exact (card_sdiff_add_card_eq_card sub).symm.trans_lt (Nat.add_lt_add_right bound _)

private theorem kernel {ι : Type} [Fintype ι] {L R : ℕ} (P : ι → Poly σ)
    (pos : 0 < R) (cols : Fintype.card ι ≤ 2*R) (cost : (rows σ L).card ≤ R)
    (more : (rows σ L).card < Fintype.card ι) (fits : ∀ i, (P i).totalDegree ≤ L)
    (small : ∀ i, weight (P i) ≤ 2^(B*R)) :
    ∃ c : ι → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, (c i).natAbs ≤ 2^((B+5)*R^2)) ∧
      ∑ i, C (c i) * P i = 0 := by
  obtain ⟨c,active,le,null⟩ := bounded_kernel (B := B)
    (fun i (e : rows σ L) => (P i).coeff e.val) pos cols
    (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe])
    (fun i e => (coeff_le_weight _ _).trans (small i))
  refine ⟨c,active,le,MvPolynomial.ext _ _ fun e => ?_⟩
  simp only [coeff_sum,coeff_C_mul,coeff_zero]
  by_cases h : e ∈ rows σ L
  · exact null ⟨e,h⟩
  refine sum_eq_zero fun i _ => ?_
  have outside : e ∉ (P i).support := by
    intro he
    have low := (le_totalDegree he).trans (fits i)
    rw [Finsupp.sum_fintype _ _ (by simp)] at low
    exact h (mem_rows.mpr low)
  rw [notMem_support_iff.mp outside,mul_zero]

omit [DecidableEq σ] in
/-- Dependence modulo one degree-`d` equation for maps of coordinate
degree at most six. The size assumption ensures that the new matrix
fits the same coefficient budget as the box estimate. -/
theorem dependence_small (P R : σ → Poly σ) (H : Poly σ) (s : σ → ℕ)
    (pos : ∀ j, 0 < s j) (le : ∀ j, s j ≤ a)
    (large : 144 ≤ Fintype.card σ * d + 2)
    (dp : ∀ j, (P j).totalDegree ≤ 6) (dr : ∀ j, (R j).totalDegree ≤ 6)
    (sp : ∀ j, weight (P j) ≤ 2^B) (sr : ∀ j, weight (R j) ≤ 2^B)
    (ne : H ≠ 0) (dh : H.totalDegree ≤ d) (sh : weight H ≤ 2^B) :
    let m := Fintype.card σ
    ∃ Q : Poly σ, Q ≠ 0 ∧ Q.totalDegree ≤ a * (m * side m d) ∧
      weight Q ≤ 2^((B+8) * width m d ^ 2) ∧
      ∀ (x y : σ → ℝ), value H x = 0 → (∀ j, value (R j) x ≠ 0) →
        (∀ j, value (P j) x = value (R j) x * y j ^ s j) → value Q y = 0 := by
  classical
  let m := Fintype.card σ
  let K := side m d
  let L := level m d
  have hm : 0 < m := Nat.pos_of_mul_pos_right (by omega : 0 < Fintype.card σ * d)
  have hd : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < Fintype.card σ * d)
  let J := ↥(rows σ (L-d))
  let V := Box σ K ⊕ J
  let A (i : J) := monomial i.val (1 : ℤ) * H
  let T : V → Poly σ := Sum.elim (pull P R) A
  have card : Fintype.card V = K^m + (rows σ (L-d)).card := by
    rw [Fintype.card_sum,card_box,Fintype.card_coe]
  have bound : (rows σ L).card ≤ width m d :=
    (card_rows_le σ L).trans (rows_width hm large)
  have cols : Fintype.card V ≤ 2 * width m d := by
    rw [card,two_mul]
    exact Nat.add_le_add (columns_width hm large) ((card_le_card (fun _ h =>
      mem_rows.mpr ((mem_rows.mp h).trans (Nat.sub_le _ _)))).trans bound)
  have deg (v : V) : (T v).totalDegree ≤ L := by
    cases v with
    | inl e => simpa [L,level,mul_assoc,T,K,m] using pull_degree dp dr e
    | inr i =>
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add
        (totalDegree_monomial_le i.val (1:ℤ)) dh).trans ?_)
      rw [Finsupp.sum_fintype _ _ (by simp)]
      have low : d ≤ L := by
        unfold L level side
        exact (Nat.le_mul_of_pos_right d (Nat.pow_pos (by decide : 0 < 24))).trans
          ((Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans (Nat.le_mul_of_pos_left _ hm))
      exact (Nat.add_le_add_right (mem_rows.mp i.2) _).trans_eq (Nat.sub_add_cancel low)
  have size (v : V) : weight (T v) ≤ 2^(B * width m d) := by
    cases v with
    | inl e =>
      exact (pull_weight sp sr e).trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left B (degree_width hm large)))
    | inr i =>
      exact (weight_mul_le _ _).trans ((show weight (monomial i.val (1:ℤ)) * weight H ≤ 2^B
        by simpa using sh).trans (Nat.pow_le_pow_right (by decide)
          (Nat.le_mul_of_pos_right _ (width_pos _ _))))
  obtain ⟨c,nz,bounded,null⟩ := kernel T (width_pos m d) cols bound
    ((enough hm hd).trans_eq card.symm) deg size
  rw [Fintype.sum_sum_type] at null
  simp only [T,Sum.elim_inl,Sum.elim_inr] at null
  let b := fun e : Box σ K => c (.inl e)
  have active : ∃ e, b e ≠ 0 := by
    by_contra! all
    have zero (e) : c (.inl e) = 0 := all e
    simp only [zero,map_zero,zero_mul,sum_const_zero,zero_add,A,← mul_assoc,
      C_mul_monomial,mul_one,← sum_mul] at null
    obtain ⟨e|i,h⟩ := nz
    · exact h (zero e)
    exact mul_ne_zero (independent Subtype.val_injective (fun j : J => c (.inr j)) ⟨i,h⟩) ne null
  refine ⟨build s b,independent (exponent_injective pos) b active,build_degree le b,
    build_weight (columns_width hm large) (fun e => bounded (.inl e)) s,?_⟩
  intro x y hx denom eq
  apply clear eq denom
  have h := congrArg (fun f => value f x) null
  simp only [value_add,value_sum,value_mul,value_zero,A,hx,mul_zero,sum_const_zero,add_zero] at h
  simpa only [value_sum,value_mul,b] using h

omit [DecidableEq σ] in
/-- The original coefficient estimate follows by enlarging the box. -/
theorem dependence (P R : σ → Poly σ) (H : Poly σ) (s : σ → ℕ)
    (pos : ∀ j, 0 < s j) (le : ∀ j, s j ≤ a)
    (large : 144 ≤ Fintype.card σ * d + 2)
    (dp : ∀ j, (P j).totalDegree ≤ 6) (dr : ∀ j, (R j).totalDegree ≤ 6)
    (sp : ∀ j, weight (P j) ≤ 2^B) (sr : ∀ j, weight (R j) ≤ 2^B)
    (ne : H ≠ 0) (dh : H.totalDegree ≤ d) (sh : weight H ≤ 2^B) :
    let m := Fintype.card σ
    ∃ Q : Poly σ, Q ≠ 0 ∧ Q.totalDegree ≤ a * (m * side m d) ∧
      weight Q ≤ 2^((B+8) * radius m d ^ 2) ∧
      ∀ (x y : σ → ℝ), value H x = 0 → (∀ j, value (R j) x ≠ 0) →
        (∀ j, value (P j) x = value (R j) x * y j ^ s j) → value Q y = 0 := by
  obtain ⟨Q,nz,deg,w,eq⟩ := dependence_small P R H s pos le large dp dr sp sr ne dh sh
  exact ⟨Q,nz,deg,w.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_le ..) _))),eq⟩

end
end Max.Hypotheses.PolyMax.Height.Dependence.Simplex
