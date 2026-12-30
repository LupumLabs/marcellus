import Max.Hypotheses.PolyMax.Projective.Level.Gap
import Max.Hypotheses.PolyMax.Projective.Level.Dual
import Max.Hypotheses.PolyMax.Projective.Level.Energy

/-! # The next row from the zeros of the Cauchy transform

Weights at distinct nodes that kill the first k powers are the nodal weights
times the values of a polynomial p. Its coefficient of the highest possible
degree is the next moment of the weights, the one below gives the moment after
it, and off the nodes the Cauchy transform of the weights is -p over the nodal
polynomial. Apply this to the weights of a point of the first 2a+1 rows, with
strictly increasing nodes, nonzero charges and exactly 2a+1 sign changes. The
zeros of the Cauchy transform between consecutive charges of the same sign are
then all the roots of p. So the next row is the missing row times the sum of
the nodes minus the sum of these zeros. When the charges at these pairs have
one sign, the ratio of the next row to the missing row is strictly monotone
along a curve of levels. The same applies to the first-order change of the
weights along a tangent direction with unit drift of the missing row. It gives
the drift of the next row from the zeros, the slopes of the Cauchy transform
there and the values of the polynomial. When the charges at the like pairs
have one sign, the energy plus α times the square of the missing row times the
top coefficient of the tangent direction has that sign. In particular the
energy has that sign wherever the top coefficient of the tangent direction
vanishes.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

section Weights

variable {n k : ℕ} {t w : Fin n → ℝ}

/-- The nodal weights times the values of a polynomial of degree less than the number n
of distinct nodes sum to its coefficient of degree n - 1. -/
theorem nodal_sum (inj : Function.Injective t) {F : ℝ[X]} (deg : F.natDegree < n) :
    ∑ j, Lagrange.nodalWeight univ t j * F.eval (t j) = F.coeff (n-1) := by
  rw [coeff_nodes inj deg (n-1)]
  exact sum_congr rfl fun j _ => by rw [basis_lead]

/-- Weights at n distinct nodes that kill the first k powers, with k less than n, are the
nodal weights times the values of a polynomial p whose degree plus k is less than n. The
coefficient of degree n - (k+1) of p is the sum of the weights times the powers k. The
coefficient of degree n - 1 of X^(k+1) p is the sum of the weights times the powers k+1
minus the previous sum times the sum of the nodes. Off the nodes the Cauchy transform of
the weights is -p over the nodal polynomial. -/
theorem weights_coeff (inj : Function.Injective t) (lt : k < n)
    (rows : ∀ m < k, ∑ j, w j * t j ^ m = 0) :
    ∃ p : ℝ[X], p.natDegree + k < n ∧
      (∀ j, w j = Lagrange.nodalWeight univ t j * p.eval (t j)) ∧
      p.coeff (n-(k+1)) = ∑ j, w j * t j ^ k ∧
      (X^(k+1) * p).coeff (n-1) =
        ∑ j, w j * t j ^ (k+1) - (∑ j, w j * t j ^ k) * ∑ j, t j ∧
      ∀ u, (∀ j, t j ≠ u) →
        ∑ j, w j / (t j - u) = -(p.eval u / (Lagrange.nodal univ t).eval u) := by
  obtain ⟨p,deg,val⟩ := weights_natDegree inj lt rows
  have lead : p.coeff (n-(k+1)) = ∑ j, w j * t j ^ k := by
    have small : (X^k * p).natDegree < n :=
      lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X_pow]; omega)
    have sum := nodal_sum inj small
    rw [coeff_X_pow_mul',if_pos (by omega),show n-1-k = n-(k+1) by omega] at sum
    rw [← sum]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul,eval_pow,eval_X,mul_left_comm,← val j,mul_comm]
  have next : (X^(k+1) * p).coeff (n-1) =
      ∑ j, w j * t j ^ (k+1) - (∑ j, w j * t j ^ k) * ∑ j, t j := by
    have size : (Lagrange.nodal univ t).natDegree = n := by
      rw [Lagrange.natDegree_nodal,card_univ,Fintype.card_fin]
    have one : (Lagrange.nodal univ t).coeff n = 1 := by
      have monic := (Lagrange.nodal_monic (s := univ) (v := t)).coeff_natDegree
      rwa [size] at monic
    have vieta := prod_X_sub_C_coeff_card_pred (univ : Finset (Fin n)) t
      (by rw [card_univ,Fintype.card_fin]; omega)
    rw [card_univ,Fintype.card_fin,← Lagrange.nodal_eq] at vieta
    set F := X^(k+1) * p - C (∑ j, w j * t j ^ k) * Lagrange.nodal univ t with hF
    have high (m : ℕ) (hm : n ≤ m) : F.coeff m = 0 := by
      rw [hF,coeff_sub,coeff_C_mul,coeff_X_pow_mul',if_pos (by omega)]
      rcases hm.eq_or_lt with rfl | gt
      · rw [lead,one,mul_one,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m-(k+1)),
          coeff_eq_zero_of_natDegree_lt (size.trans_lt gt),mul_zero,sub_zero]
    have small : F.natDegree < n := by
      rcases eq_or_ne F 0 with zero | ne
      · rw [zero,natDegree_zero]
        omega
      · exact (natDegree_lt_iff_degree_lt ne).mpr ((degree_lt_iff_coeff_zero F n).mpr high)
    have at_node (j : Fin n) : F.eval (t j) = t j ^ (k+1) * p.eval (t j) := by
      rw [hF,eval_sub,eval_mul,eval_mul,eval_pow,eval_X,eval_C,
        Lagrange.eval_nodal_at_node (mem_univ j),mul_zero,sub_zero]
    have coeffF : F.coeff (n-1) =
        (X^(k+1) * p).coeff (n-1) + (∑ j, w j * t j ^ k) * ∑ j, t j := by
      rw [hF,coeff_sub,coeff_C_mul,vieta]
      ring
    have total : ∑ j, w j * t j ^ (k+1) = F.coeff (n-1) := by
      rw [← nodal_sum inj small]
      refine sum_congr rfl fun j _ => ?_
      rw [at_node j,mul_left_comm,← val j,mul_comm]
    rw [total,coeffF]
    ring
  refine ⟨p,deg,val,lead,next,fun u off => ?_⟩
  have key := cauchy_nodes inj (p := p) (by omega) (u := u) fun j => (off j).symm
  rw [← key,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [val j,← neg_sub u (t j),div_neg]

end Weights

section Dual

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q : ℝ[X]}

/-- At n distinct nodes with 2a+1 < n, the weights c j / Q(t j)^α of a polynomial Q whose
first 2a+1 rows vanish are the nodal weights times the values of a polynomial p whose
degree plus 2a+1 is less than n. The coefficient of degree n - (2a+2) of p is the missing
row. The coefficient of degree n - 1 of X^(2a+2) p is the next row minus the missing row
times the sum of the nodes. Off the nodes the Cauchy transform of the weights is -p over
the nodal polynomial. -/
theorem dual_poly (inj : Function.Injective t) (lt : 2*a+1 < n)
    (rows : ∀ m < 2*a+1, ∑ j, c j * t j ^ m / (Q.eval (t j))^α = 0) :
    ∃ p : ℝ[X], p.natDegree + (2*a+1) < n ∧
      (∀ j, c j / Q.eval (t j) ^ α = Lagrange.nodalWeight univ t j * p.eval (t j)) ∧
      p.coeff (n-(2*a+2)) = top t c α a Q ∧
      (X^(2*a+2) * p).coeff (n-1) = moment t c α Q (2*a+2) - top t c α a Q * ∑ j, t j ∧
      ∀ u, (∀ j, t j ≠ u) →
        transform t c α Q u = -(p.eval u / (Lagrange.nodal univ t).eval u) := by
  have kill (m : ℕ) (hm : m < 2*a+1) : ∑ j, c j / Q.eval (t j) ^ α * t j ^ m = 0 :=
    (sum_congr rfl fun j _ => by ring).trans (rows m hm)
  obtain ⟨p,deg,val,lead,next,cauchy⟩ := weights_coeff inj lt kill
  have topEq : top t c α a Q = ∑ j, c j / Q.eval (t j) ^ α * t j ^ (2*a+1) := by
    rw [top]
    exact sum_congr rfl fun j _ => by ring
  have momEq : moment t c α Q (2*a+2) =
      ∑ j, c j / Q.eval (t j) ^ α * t j ^ (2*a+1+1) := by
    rw [moment]
    exact sum_congr rfl fun j _ => by ring
  refine ⟨p,deg,val,?_,?_,cauchy⟩
  · rw [topEq]
    exact lead
  · rw [topEq,momEq]
    exact next

end Dual

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ}

/-- The pairs of consecutive nodes whose charges have the same sign. -/
def like (c : Fin (n+1) → ℝ) : Finset (Fin n) :=
  univ.filter fun k : Fin n => 0 < c k.castSucc * c k.succ

/-- The pair k and k+1 is like exactly when the product of the two charges is positive. -/
theorem mem_like {k : Fin n} : k ∈ like c ↔ 0 < c k.castSucc * c k.succ :=
  mem_filter.trans (and_iff_right (mem_univ k))

/-- For nonzero charges at n+1 nodes, the like pairs and the sign changes number n
together. -/
theorem like_card (nz : ∀ j, c j ≠ 0) : (like c).card + changes c = n := by
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun k : Fin n => c k.castSucc * c k.succ < 0)
  rw [card_univ,Fintype.card_fin] at split
  have same : (univ.filter fun k : Fin n => ¬c k.castSucc * c k.succ < 0) = like c :=
    filter_congr fun k _ => ⟨fun not => lt_of_le_of_ne (not_lt.mp not)
      (mul_ne_zero (nz _) (nz _)).symm,fun pos => not_lt.mpr pos.le⟩
  rw [same] at split
  rw [add_comm]
  exact split

/-- With strictly increasing nodes, nonzero charges and exactly 2a+1 sign changes, take a
point Q of the first 2a+1 rows and for each like pair a zero of the Cauchy transform of its
weights strictly between the two nodes. These zeros are distinct. The weights are the
nodal weights times the values at the nodes of the missing row times the monic polynomial
with these zeros as roots. The coefficient of degree n of X^(2a+2) times that polynomial
is the next row minus the missing row times the sum of the nodes. -/
theorem dual_split (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    {Q : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) {η : Fin n → ℝ}
    (zero : ∀ k ∈ like c, t k.castSucc < η k ∧ η k < t k.succ ∧ transform t c α Q (η k) = 0) :
    Set.InjOn η (like c) ∧
      (∀ j, c j / Q.eval (t j) ^ α = Lagrange.nodalWeight univ t j *
        (top t c α a Q * ∏ k ∈ like c, (t j - η k))) ∧
      (X^(2*a+2) * (C (top t c α a Q) * ∏ k ∈ like c, (X - C (η k)))).coeff n =
        moment t c α Q (2*a+2) - top t c α a Q * ∑ j, t j := by
  have count := like_card (c := c) nz
  rw [odd] at count
  obtain ⟨p,deg,val,lead,next,cauchy⟩ :=
    dual_poly (a := a) ht.injective (by omega : 2*a+1 < n+1) h.2.2.2
  have root (k : Fin n) (hk : k ∈ like c) : p.eval (η k) = 0 := by
    obtain ⟨lo,hi,z⟩ := zero k hk
    have off (j : Fin (n+1)) : t j ≠ η k := by
      rcases le_or_gt j k.castSucc with le | gt
      · exact ((ht.monotone le).trans_lt lo).ne
      · exact (hi.trans_le (ht.monotone (Fin.castSucc_lt_iff_succ_le.mp gt))).ne'
    have eq := cauchy (η k) off
    rw [z] at eq
    exact (div_eq_zero_iff.mp (neg_eq_zero.mp eq.symm)).resolve_right
      (Lagrange.eval_nodal_not_at_node fun j _ => (off j).symm)
  have order (i i' : Fin n) (hi : i ∈ like c) (hi' : i' ∈ like c) (lt : i < i') :
      η i < η i' :=
    (zero i hi).2.1.trans_le
      ((ht.monotone (Fin.succ_le_castSucc_iff.mpr lt)).trans (zero i' hi').1.le)
  have apart : Set.InjOn η (like c) := by
    intro k hk k' hk' eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (order k k' (mem_coe.mp hk) (mem_coe.mp hk') lt).ne eq
    · exact (order k' k (mem_coe.mp hk') (mem_coe.mp hk) gt).ne' eq
  have size : (∏ k ∈ like c, (X - C (η k))).natDegree = (like c).card := by
    rw [natDegree_prod_of_monic (like c) _ fun k _ => monic_X_sub_C (η k)]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
  have one : (∏ k ∈ like c, (X - C (η k))).coeff (like c).card = 1 := by
    have monic :=
      (monic_prod_of_monic (like c) _ fun k _ => monic_X_sub_C (η k)).coeff_natDegree
    rwa [size] at monic
  rw [show n+1-(2*a+2) = (like c).card by omega] at lead
  have form : p = C (top t c α a Q) * ∏ k ∈ like c, (X - C (η k)) := by
    refine sub_eq_zero.mp (eq_zero_of_degree_lt_of_eval_index_eq_zero (s := like c) (v := η)
      apart ((degree_lt_iff_coeff_zero _ (like c).card).mpr fun m hm => ?_) fun k hk => ?_)
    · rw [coeff_sub,coeff_C_mul]
      rcases hm.eq_or_lt with rfl | gt
      · rw [lead,one,mul_one,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
          coeff_eq_zero_of_natDegree_lt (size.trans_lt gt),mul_zero,sub_zero]
    · have vanish : ∏ i ∈ like c, eval (η k) (X - C (η i)) = 0 :=
        prod_eq_zero hk (by rw [eval_sub,eval_X,eval_C,sub_self])
      rw [eval_sub,eval_mul,eval_C,eval_prod,root k hk,vanish,mul_zero,sub_zero]
  subst form
  refine ⟨apart,fun j => ?_,next⟩
  rw [val j,eval_mul,eval_C,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

/-- With strictly increasing nodes, nonzero charges and exactly 2a+1 sign changes, take a
point of the first 2a+1 rows and for each like pair a zero of the Cauchy transform of its
weights strictly between the two nodes. Then the next row is the missing row times the sum
of the nodes minus the sum of these zeros. -/
theorem next_roots (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    {Q : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) {η : Fin n → ℝ}
    (zero : ∀ k ∈ like c, t k.castSucc < η k ∧ η k < t k.succ ∧ transform t c α Q (η k) = 0) :
    moment t c α Q (2*a+2) = top t c α a Q * (∑ j, t j - ∑ k ∈ like c, η k) := by
  have count := like_card (c := c) nz
  rw [odd] at count
  obtain ⟨-,-,next⟩ := dual_split ht nz odd h zero
  have tail : (X^(2*a+2) * (C (top t c α a Q) * ∏ k ∈ like c, (X - C (η k)))).coeff n =
      -(top t c α a Q * ∑ k ∈ like c, η k) := by
    rw [coeff_X_pow_mul']
    rcases Nat.eq_zero_or_pos (like c).card with none | some
    · rw [if_neg (by omega),card_eq_zero.mp none,sum_empty,mul_zero,neg_zero]
    · rw [if_pos (by omega),coeff_C_mul,show n-(2*a+2) = (like c).card-1 by omega,
        prod_X_sub_C_coeff_card_pred (like c) η some]
      ring
  rw [tail] at next
  linear_combination (-1 : ℝ) * next

/-- Under the hypotheses of `next_roots`, the slope of the Cauchy transform at the zero of
a like pair k, times the value of the nodal polynomial there, is minus the missing row
times the product of the differences from this zero to the zeros of the other like
pairs. -/
theorem slope_roots (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    {Q : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) {η : Fin n → ℝ}
    (zero : ∀ k ∈ like c, t k.castSucc < η k ∧ η k < t k.succ ∧ transform t c α Q (η k) = 0)
    {k : Fin n} (hk : k ∈ like c) :
    slope t c α Q (η k) * (Lagrange.nodal univ t).eval (η k) =
      -(top t c α a Q * ∏ l ∈ (like c).erase k, (η k - η l)) := by
  obtain ⟨-,val,-⟩ := dual_split ht nz odd h zero
  obtain ⟨lo,hi,-⟩ := zero k hk
  have off (j : Fin (n+1)) : t j ≠ η k := by
    rcases le_or_gt j k.castSucc with le | gt
    · exact ((ht.monotone le).trans_lt lo).ne
    · exact (hi.trans_le (ht.monotone (Fin.castSucc_lt_iff_succ_le.mp gt))).ne'
  have ne : (Lagrange.nodal univ t).eval (η k) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun j _ => (off j).symm
  set p₁ : ℝ[X] := C (top t c α a Q) * ∏ l ∈ (like c).erase k, (X - C (η l)) with hp
  have at_p (x : ℝ) : p₁.eval x = top t c α a Q * ∏ l ∈ (like c).erase k, (x - η l) := by
    rw [hp,eval_mul,eval_C,eval_prod]
    simp only [eval_sub,eval_X,eval_C]
  have deg : p₁.natDegree < n+1 := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    rw [natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C (η l)]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
    exact lt_of_le_of_lt (card_le_univ _) (by rw [Fintype.card_fin]; omega)
  have key := cauchy_nodes ht.injective deg (u := η k) fun j => (off j).symm
  have term (j : Fin (n+1)) : c j / Q.eval (t j) ^ α / (t j - η k)^2 =
      -(Lagrange.nodalWeight univ t j * p₁.eval (t j) / (η k - t j)) := by
    have gap := sub_ne_zero.mpr (off j)
    rw [val j,at_p,← mul_prod_erase (like c) (fun l => t j - η l) hk,← neg_sub (t j) (η k),
      div_neg,neg_neg]
    field_simp
  rw [slope,sum_congr rfl fun j _ => term j,sum_neg_distrib,key,neg_mul,
    div_mul_cancel₀ _ ne,at_p]

/-- Under the hypotheses of `next_roots`, along a tangent direction with unit drift of the
missing row, the drift of the next row is the sum of the nodes minus the sum of the zeros,
minus the missing row times the sum over the like pairs of the inverses of the slope of
the Cauchy transform at the zero times the value of the polynomial there. -/
theorem tangent_roots (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    {Q P : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) {η : Fin n → ℝ}
    (zero : ∀ k ∈ like c, t k.castSucc < η k ∧ η k < t k.succ ∧ transform t c α Q (η k) = 0) :
    drift t c α Q P (2*a+2) = ∑ j, t j - ∑ k ∈ like c, η k -
      top t c α a Q * ∑ k ∈ like c, 1 / (slope t c α Q (η k) * Q.eval (η k)) := by
  have count := like_card (c := c) nz
  rw [odd] at count
  obtain ⟨apart,-,-⟩ := dual_split ht nz odd h zero
  have row (m : ℕ) : ∑ j, -α * (c j * P.eval (t j) / (Q.eval (t j))^(α+1)) * t j ^ m =
      drift t c α Q P m := by
    rw [drift,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  obtain ⟨q,deg,-,lead,next,cauchy⟩ := weights_coeff (k := 2*a+1) ht.injective
    (by omega : 2*a+1 < n+1) fun m hm => (row m).trans (tan.2 m hm)
  rw [row,one] at lead
  rw [row,row,one,one_mul] at next
  have next' : (X^(2*a+2) * q).coeff n = drift t c α Q P (2*a+2) - ∑ j, t j := next
  have value (k : Fin n) (hk : k ∈ like c) :
      Q.eval (η k) * q.eval (η k) = (Lagrange.nodal univ t).eval (η k) := by
    obtain ⟨lo,hi,z⟩ := zero k hk
    have off (j : Fin (n+1)) : t j ≠ η k := by
      rcases le_or_gt j k.castSucc with le | gt
      · exact ((ht.monotone le).trans_lt lo).ne
      · exact (hi.trans_le (ht.monotone (Fin.castSucc_lt_iff_succ_le.mp gt))).ne'
    have ne : (Lagrange.nodal univ t).eval (η k) ≠ 0 :=
      Lagrange.eval_nodal_not_at_node fun j _ => (off j).symm
    have fl := tangent_flow h tan one off
    have eq : flow t c α Q P (η k) =
        -(q.eval (η k) / (Lagrange.nodal univ t).eval (η k)) := by
      rw [← cauchy (η k) off,flow,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [z,mul_zero,zero_add,eq,mul_neg,neg_inj,← mul_div_assoc,div_eq_one_iff_eq ne] at fl
    exact fl
  have s_ne : top t c α a Q ≠ 0 := left_ne_zero_of_mul (top_sign ht nz odd h).ne
  have term (k : Fin n) (hk : k ∈ like c) :
      top t c α a Q * (1 / (slope t c α Q (η k) * Q.eval (η k))) =
        -(q.eval (η k) / ∏ l ∈ (like c).erase k, (η k - η l)) := by
    have e1 := slope_roots ht nz odd h zero hk
    rw [← value k hk] at e1
    have Qk := (h.2.2.1 (η k)).ne'
    have rest : ∏ l ∈ (like c).erase k, (η k - η l) ≠ 0 :=
      prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr fun eq =>
        (mem_erase.mp hl).1 (apart (mem_coe.mpr (mem_erase.mp hl).2) (mem_coe.mpr hk) eq.symm)
    have Sk : slope t c α Q (η k) ≠ 0 := by
      intro flat
      rw [flat,zero_mul] at e1
      exact mul_ne_zero s_ne rest (neg_eq_zero.mp e1.symm)
    rw [mul_one_div,← neg_div,div_eq_div_iff (mul_ne_zero Sk Qk) rest]
    linear_combination e1
  rcases Nat.eq_zero_or_pos (like c).card with none | some
  · rw [coeff_X_pow_mul',if_neg (by omega)] at next'
    rw [card_eq_zero.mp none,sum_empty,sum_empty,mul_zero,sub_zero,sub_zero]
    linarith
  · set R := q - ∏ l ∈ like c, (X - C (η l)) with hR
    have size : (∏ l ∈ like c, (X - C (η l))).natDegree = (like c).card := by
      rw [natDegree_prod_of_monic (like c) _ fun l _ => monic_X_sub_C (η l)]
      simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
    have lead' : (∏ l ∈ like c, (X - C (η l))).coeff (like c).card = 1 := by
      have monic :=
        (monic_prod_of_monic (like c) _ fun l _ => monic_X_sub_C (η l)).coeff_natDegree
      rwa [size] at monic
    rw [show n+1-(2*a+1+1) = (like c).card by omega] at lead
    have small : R.degree < (like c).card := by
      refine (degree_lt_iff_coeff_zero _ _).mpr fun m hm => ?_
      rw [hR,coeff_sub]
      rcases hm.eq_or_lt with rfl | gt
      · rw [lead,lead',sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m),
          coeff_eq_zero_of_natDegree_lt (size.trans_lt gt),sub_zero]
    have sum := Lagrange.coeff_eq_sum apart small
    have coeffR : R.coeff ((like c).card - 1) =
        drift t c α Q P (2*a+2) - ∑ j, t j + ∑ k ∈ like c, η k := by
      rw [hR,coeff_sub,prod_X_sub_C_coeff_card_pred (like c) η some,sub_neg_eq_add,← next',
        coeff_X_pow_mul',if_pos (by omega),show n-(2*a+2) = (like c).card-1 by omega]
    have evalR (k : Fin n) (hk : k ∈ like c) : R.eval (η k) = q.eval (η k) := by
      have vanish : ∏ i ∈ like c, eval (η k) (X - C (η i)) = 0 :=
        prod_eq_zero hk (by rw [eval_sub,eval_X,eval_C,sub_self])
      rw [hR,eval_sub,eval_prod,vanish,sub_zero]
    have total : top t c α a Q * ∑ k ∈ like c, 1 / (slope t c α Q (η k) * Q.eval (η k)) =
        -(drift t c α Q P (2*a+2) - ∑ j, t j + ∑ k ∈ like c, η k) := by
      rw [← coeffR,sum,mul_sum,← sum_neg_distrib]
      exact sum_congr rfl fun k hk => by rw [term k hk,evalR k hk]
    rw [total]
    ring

/-- Under the hypotheses of `next_roots`, along a tangent direction P with unit drift of
the missing row s, the energy plus α s^2 times the coefficient of degree 2a+1 of P is s^2
times the sum over the like pairs of the inverses of the slope of the Cauchy transform at
the zero times the value of the polynomial there. -/
theorem energy_roots (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    {Q P : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) {η : Fin n → ℝ}
    (zero : ∀ k ∈ like c, t k.castSucc < η k ∧ η k < t k.succ ∧ transform t c α Q (η k) = 0) :
    energy t c α Q + α * top t c α a Q ^ 2 * P.coeff (2*a+1) =
      top t c α a Q ^ 2 * ∑ k ∈ like c, 1 / (slope t c α Q (η k) * Q.eval (η k)) := by
  have key := tangent_roots ht nz odd h tan one zero
  have nxt := tangent_next h tan one
  rw [energy_eq h,next_roots ht nz odd h zero]
  linear_combination top t c α a Q * nxt - top t c α a Q * key

/-- With strictly increasing nodes, nonzero charges and exactly 2a+1 sign changes, let ε
times the charge be positive at every like pair, with at least one like pair. At a point Q
of the first 2a+1 rows with missing row s, and for a tangent direction P with unit drift
of the missing row, ε times the sum of the energy and α s^2 times the coefficient of
degree 2a+1 of P is positive. -/
theorem energy_speed (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    {Q P : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) {ε : ℝ}
    (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) :
    0 < ε * (energy t c α Q + α * top t c α a Q ^ 2 * P.coeff (2*a+1)) := by
  have ex (k : Fin n) : ∃ u, k ∈ like c →
      t k.castSucc < u ∧ u < t k.succ ∧ transform t c α Q u = 0 := by
    by_cases hk : k ∈ like c
    · obtain ⟨u,hu⟩ := gap_exists (α := α) ht (fun j => h.2.2.1 (t j)) (mem_like.mp hk)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hk' => absurd hk' hk⟩
  choose η zero using ex
  have s_ne : top t c α a Q ≠ 0 := left_ne_zero_of_mul (top_sign ht nz odd h).ne
  have pos (k : Fin n) (hk : k ∈ like c) :
      0 < ε * (1 / (slope t c α Q (η k) * Q.eval (η k))) := by
    obtain ⟨lo,hi,z⟩ := zero k hk
    have sl := gap_slope ht nz (by omega : changes c ≤ 2*a+2) h z (mem_like.mp hk) lo hi
    have both := mul_pos (sign k hk) sl
    rw [show ε * c k.castSucc * (c k.castSucc * slope t c α Q (η k)) =
      ε * slope t c α Q (η k) * (c k.castSucc * c k.castSucc) by ring] at both
    have up := (mul_pos_iff_of_pos_right (mul_self_pos.mpr (nz k.castSucc))).mp both
    have Sne : slope t c α Q (η k) ≠ 0 := right_ne_zero_of_mul up.ne'
    have Qk := h.2.2.1 (η k)
    have Qne := Qk.ne'
    have eq : ε * (1 / (slope t c α Q (η k) * Q.eval (η k))) =
        ε * slope t c α Q (η k) /
          (slope t c α Q (η k) * slope t c α Q (η k) * Q.eval (η k)) := by
      field_simp
    rw [eq]
    exact div_pos up (mul_pos (mul_self_pos.mpr Sne) Qk)
  rw [energy_roots ht nz odd h tan one zero,mul_left_comm,mul_sum]
  exact mul_pos (sq_pos_of_ne_zero s_ne) (sum_pos pos some)

variable {γ : ℝ → Fin (2*a+2) → ℝ} {η : ℝ → Fin n → ℝ}

/-- Monotone ratio of the next row to the missing row. Let the nodes increase strictly, with
nonzero charges and exactly 2a+1 sign changes. Let ε times the charge be positive at every
like pair, with at least one like pair. Let I be an interval of parameters. For every s in
I let γ be differentiable at s with poly a (γ r) in the level r for all r near s. For
every like pair k and every s in I let η r k be differentiable in r at s, let η s k lie
strictly between the nodes k and k+1, and let η r k be a zero of the Cauchy transform of
the weights of poly a (γ r) for all r near s. Then ε times the next row of poly a (γ s)
over s is strictly decreasing on I. -/
theorem ratio_strictAnti (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    {I : Set ℝ} (conv : Convex ℝ I)
    (lvl : ∀ s ∈ I, ∀ᶠ r in 𝓝 s, poly a (γ r) ∈ level t c α a r)
    (diff : ∀ s ∈ I, DifferentiableAt ℝ γ s)
    (dη : ∀ k ∈ like c, ∀ s ∈ I, DifferentiableAt ℝ (fun r => η r k) s)
    (zero : ∀ k ∈ like c, ∀ s ∈ I,
      ∀ᶠ r in 𝓝 s, transform t c α (poly a (γ r)) (η r k) = 0)
    (inside : ∀ k ∈ like c, ∀ s ∈ I, t k.castSucc < η s k ∧ η s k < t k.succ)
    {ε : ℝ} (sign : ∀ k ∈ like c, 0 < ε * c k.castSucc) (some : (like c).Nonempty) :
    StrictAntiOn (fun s => ε * (moment t c α (poly a (γ s)) (2*a+2) / s)) I := by
  have value (s : ℝ) (hs : s ∈ I) : ε * (moment t c α (poly a (γ s)) (2*a+2) / s) =
      ε * ∑ j, t j - ∑ k ∈ like c, ε * η s k := by
    obtain ⟨rows,top_eq⟩ := (lvl s hs).self_of_nhds
    have ne : s ≠ 0 := by
      rintro rfl
      have neg := top_sign ht nz odd rows
      rw [top_eq,zero_mul] at neg
      exact lt_irrefl 0 neg
    have next := next_roots ht nz odd rows (η := η s) fun k hk =>
      ⟨(inside k hk s hs).1,(inside k hk s hs).2,(zero k hk s hs).self_of_nhds⟩
    rw [top_eq] at next
    rw [next,mul_div_cancel_left₀ _ ne,mul_sub,mul_sum (like c)]
  intro x hx y hy lt
  show ε * (moment t c α (poly a (γ y)) (2*a+2) / y) <
    ε * (moment t c α (poly a (γ x)) (2*a+2) / x)
  rw [value x hx,value y hy]
  refine sub_lt_sub_left (sum_lt_sum_of_nonempty some fun k hk => ?_) _
  have mono : c k.castSucc * η x k < c k.castSucc * η y k :=
    gap_strictMono ht nz (by omega : changes c ≤ 2*a+2) conv lvl diff (dη k hk)
      (zero k hk) (mem_like.mp hk) (inside k hk) hx hy lt
  have scaled := mul_lt_mul_of_pos_left mono (sign k hk)
  have eq (z : ℝ) : ε * c k.castSucc * (c k.castSucc * z) =
      c k.castSucc * c k.castSucc * (ε * z) := by ring
  rw [eq,eq] at scaled
  exact lt_of_mul_lt_mul_left scaled (mul_self_nonneg _)

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
