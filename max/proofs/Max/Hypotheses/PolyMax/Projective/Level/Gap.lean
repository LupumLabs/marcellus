import Max.Hypotheses.PolyMax.Projective.Level.Flow
import Max.Hypotheses.PolyMax.Projective.Level.Transfer

/-! # Zeros of the Cauchy transform between like charges move monotonically

For strictly increasing nodes with nonzero charges, a polynomial with one root
in each gap between consecutive charges of opposite signs, with a suitable
sign, has the sign of the charge at every node and keeps it between
consecutive charges of the same sign. Its degree is the number of sign
changes. Testing the weights of a point of the first 2a+1 rows against it
gives the following. With exactly 2a+1 sign changes the missing row has the
sign opposite to the first charge. With at most 2a+1 sign changes the real
zeros of the Cauchy transform off the nodes are simple, and there is exactly
one strictly between each two consecutive nodes with charges of the same sign
and none elsewhere. With at most 2a+2 sign changes, along a curve of levels
parametrized by the missing row, a zero between two such nodes moves to the
right when their charges are positive and to the left when they are negative.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ}

private theorem mid (ht : StrictMono t) (i : Fin n) :
    t i.castSucc < (t i.castSucc + t i.succ) / 2 ∧ (t i.castSucc + t i.succ) / 2 < t i.succ := by
  have e := ht (Fin.castSucc_lt_succ (i := i))
  constructor <;> linarith

/-- For strictly increasing nodes with nonzero charges and a point b k strictly inside
each gap, there is a polynomial F of degree at most the number m of sign changes with
c j F(t j) > 0 at every node, with c k F(x) > 0 for every x strictly between two
consecutive nodes k and k+1 whose charges have the same sign, with F(b k) = 0 for every
gap k between charges of opposite signs, and whose coefficient of degree m has the sign
of (-1)^m times the first charge. -/
theorem separator (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) {b : Fin n → ℝ}
    (gap : ∀ i, t i.castSucc < b i ∧ b i < t i.succ) :
    ∃ F : ℝ[X], F.natDegree ≤ changes c ∧ (∀ j, 0 < c j * F.eval (t j)) ∧
      (∀ k : Fin n, 0 < c k.castSucc * c k.succ → ∀ x, t k.castSucc < x → x < t k.succ →
        0 < c k.castSucc * F.eval x) ∧
      (∀ k : Fin n, c k.castSucc * c k.succ < 0 → F.eval (b k) = 0) ∧
      0 < (-1)^(changes c) * (c 0 * F.coeff (changes c)) := by
  let I := univ.filter fun i : Fin n => c i.castSucc * c i.succ < 0
  let F₀ : ℝ[X] := ∏ i ∈ I, (X - C (b i))
  have value (x : ℝ) : F₀.eval x = ∏ i ∈ I, (x - b i) := by
    simp [F₀,eval_prod]
  have pair (x y : ℝ) : F₀.eval x * F₀.eval y = ∏ i ∈ I, (x - b i) * (y - b i) := by
    rw [value,value,prod_mul_distrib]
  have other {i k : Fin n} (ne : i ≠ k) {x y : ℝ} (hx : t k.castSucc ≤ x) (hx' : x ≤ t k.succ)
      (hy : t k.castSucc ≤ y) (hy' : y ≤ t k.succ) : 0 < (x - b i) * (y - b i) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · have h := (gap i).2.trans_le (ht.monotone (Fin.succ_le_castSucc_iff.mpr lt))
      exact mul_pos (sub_pos.mpr (h.trans_le hx)) (sub_pos.mpr (h.trans_le hy))
    · have h := (ht.monotone (Fin.succ_le_castSucc_iff.mpr gt)).trans_lt (gap i).1
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx'.trans_lt h)) (sub_neg.mpr (hy'.trans_lt h))
  have away (j : Fin (n+1)) : F₀.eval (t j) ≠ 0 := by
    rw [value]
    refine prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_
    rcases le_or_gt j i.castSucc with le | gt
    · exact ((ht.monotone le).trans_lt (gap i).1).ne
    · exact ((gap i).2.trans_le (ht.monotone (Fin.castSucc_lt_iff_succ_le.mp gt))).ne'
  let d (j : Fin (n+1)) := c j * F₀.eval (t j)
  have dne (j : Fin (n+1)) : d j ≠ 0 := mul_ne_zero (nz j) (away j)
  have step (k : Fin n) : 0 < d k.castSucc * d k.succ := by
    have le := (ht (Fin.castSucc_lt_succ (i := k))).le
    have eq : d k.castSucc * d k.succ =
        c k.castSucc * c k.succ * ∏ i ∈ I, (t k.castSucc - b i) * (t k.succ - b i) := by
      rw [← pair]
      simp only [d]
      ring
    rw [eq]
    rcases lt_or_gt_of_ne (mul_ne_zero (nz k.castSucc) (nz k.succ)) with h | h
    · have mem : k ∈ I := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [← mul_prod_erase I _ mem]
      exact mul_pos_of_neg_of_neg h (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr (gap k).1) (sub_pos.mpr (gap k).2))
        (prod_pos fun i hi => other (mem_erase.mp hi).1 le_rfl le le le_rfl))
    · exact mul_pos h (prod_pos fun i hi => other
        (by rintro rfl; exact lt_asymm (mem_filter.mp hi).2 h) le_rfl le le le_rfl)
  have first (j : Fin (n+1)) : 0 < d 0 * d j := by
    induction j using Fin.induction with
    | zero => exact mul_self_pos.mpr (dne 0)
    | succ k ih =>
      have p := mul_pos ih (step k)
      rw [show d 0 * d k.castSucc * (d k.castSucc * d k.succ) =
        d 0 * d k.succ * (d k.castSucc * d k.castSucc) by ring] at p
      exact (mul_pos_iff_of_pos_right (mul_self_pos.mpr (dne _))).mp p
  have size : F₀.natDegree = changes c := by
    rw [natDegree_prod_of_monic I _ fun i _ => monic_X_sub_C (b i)]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
    rfl
  have lead : F₀.coeff (changes c) = 1 := by
    rw [← size]
    exact (monic_prod_of_monic I _ fun i _ => monic_X_sub_C (b i)).coeff_natDegree
  refine ⟨C (d 0) * F₀,?_,fun j => ?_,fun k same x left right => ?_,fun k opp => ?_,?_⟩
  · exact (natDegree_C_mul_le _ _).trans size.le
  · rw [eval_mul,eval_C,mul_left_comm]
    exact first j
  · rw [eval_mul,eval_C]
    have out : k ∉ I := fun mem => lt_asymm (mem_filter.mp mem).2 same
    have h : 0 < F₀.eval x * F₀.eval (t k.castSucc) := by
      rw [pair]
      exact prod_pos fun i hi => other (by rintro rfl; exact out hi) left.le right.le le_rfl
        (ht Fin.castSucc_lt_succ).le
    have p := mul_pos (first k.castSucc) h
    rw [show d 0 * d k.castSucc * (F₀.eval x * F₀.eval (t k.castSucc)) =
      c k.castSucc * (d 0 * F₀.eval x) * (F₀.eval (t k.castSucc) * F₀.eval (t k.castSucc)) by
        simp only [d]
        ring] at p
    exact (mul_pos_iff_of_pos_right (mul_self_pos.mpr (away _))).mp p
  · have mem : k ∈ I := mem_filter.mpr ⟨mem_univ _,opp⟩
    rw [eval_mul,value,prod_eq_zero mem (sub_self _),mul_zero]
  · have flip : ∏ i ∈ I, (t 0 - b i) = (-1)^(changes c) * ∏ i ∈ I, (b i - t 0) := by
      rw [changes,← prod_const,← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by ring
    have up : 0 < ∏ i ∈ I, (b i - t 0) := prod_pos fun i _ =>
      sub_pos.mpr ((ht.monotone (Fin.zero_le i.castSucc)).trans_lt (gap i).1)
    have sq : ((-1 : ℝ)^(changes c))^2 = 1 := by
      rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
    have eq : (-1)^(changes c) * (c 0 * (C (d 0) * F₀).coeff (changes c)) =
        c 0 * c 0 * ∏ i ∈ I, (b i - t 0) := by
      rw [coeff_C_mul,lead,mul_one]
      simp only [d]
      rw [value,flip]
      linear_combination (c 0 * c 0 * ∏ i ∈ I, (b i - t 0)) * sq
    rw [eq]
    exact mul_pos (mul_self_pos.mpr (nz 0)) up

/-- With strictly increasing nodes, nonzero charges and exactly 2a+1 sign changes, the
missing row has the sign opposite to the first charge at every point of the first 2a+1
rows. -/
theorem top_sign (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (odd : changes c = 2*a+1)
    {Q : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) : top t c α a Q * c 0 < 0 := by
  obtain ⟨F,deg,sign,-,-,lead⟩ := separator ht nz (mid ht)
  have row (i : ℕ) : ∑ j, c j / (Q.eval (t j))^α * t j ^ i =
      ∑ j, c j * t j ^ i / (Q.eval (t j))^α :=
    sum_congr rfl fun j _ => by ring
  have test : ∑ j, c j / (Q.eval (t j))^α * F.eval (t j) =
      F.coeff (2*a+1) * top t c α a Q := by
    rw [sum_eval t _ F (show F.natDegree < 2*a+2 by omega),sum_range_succ,
      sum_eq_zero fun i hi => by rw [row,h.2.2.2 i (mem_range.mp hi),mul_zero],zero_add,row,top]
  have pos : 0 < ∑ j, c j / (Q.eval (t j))^α * F.eval (t j) :=
    sum_pos (fun j _ => by
      rw [div_mul_eq_mul_div]
      exact div_pos (sign j) (Real.rpow_pos_of_pos (h.2.2.1 (t j)) α)) ⟨0,mem_univ _⟩
  rw [odd,Odd.neg_one_pow ⟨a,rfl⟩] at lead
  rw [test] at pos
  by_contra not
  nlinarith [mul_nonneg (not_lt.mp not) (mul_self_nonneg (F.coeff (2*a+1)))]

/-- With strictly increasing nodes, nonzero charges and at most 2a+1 sign changes, every
real zero off the nodes of the Cauchy transform of the weights of a point of the first
2a+1 rows lies strictly between two consecutive nodes whose charges have the same sign. -/
theorem zero_between (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : changes c ≤ 2*a+1)
    {Q : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) {u : ℝ} (off : ∀ j, t j ≠ u)
    (zero : transform t c α Q u = 0) :
    ∃ k : Fin n, 0 < c k.castSucc * c k.succ ∧ t k.castSucc < u ∧ u < t k.succ := by
  have none (F : ℝ[X]) (deg : F.natDegree < 2*a+3) (sign : ∀ j, 0 < c j * F.eval (t j)) :
      F.eval u ≠ 0 := by
    intro eq
    have up := slope_pos h.2.2.2 (fun j => h.2.2.1 (t j)) off zero deg sign (Nat.succ_pos n)
    rw [eq,zero_mul] at up
    exact lt_irrefl 0 up
  obtain ⟨F,deg,sign,-,-⟩ := separator ht nz (mid ht)
  have shift : (F * (X - C u)).natDegree < 2*a+3 :=
    natDegree_mul_le.trans_lt (by rw [natDegree_X_sub_C]; omega)
  have root : eval u (F * (X - C u)) = 0 := by simp
  rcases lt_or_gt_of_ne (off 0) with first | before
  · rcases lt_or_gt_of_ne (off (Fin.last n)) with after | last
    · refine absurd (by rw [eval_neg,root,neg_zero] : eval u (-(F * (X - C u))) = 0)
        (none _ (by rw [natDegree_neg]; exact shift) fun j => ?_)
      have p := mul_pos (sign j) (sub_pos.mpr ((ht.monotone (Fin.le_last j)).trans_lt after))
      rw [eval_neg,eval_mul,eval_sub,eval_X,eval_C]
      rw [show c j * -(F.eval (t j) * (t j - u)) = c j * F.eval (t j) * (u - t j) by ring]
      exact p
    · obtain ⟨k,lo,hi⟩ : ∃ k : Fin n, t k.castSucc < u ∧ u < t k.succ := by
        obtain ⟨j,hj,max⟩ := (univ.filter fun j : Fin (n+1) => t j < u).exists_max_image id
          ⟨0,mem_filter.mpr ⟨mem_univ _,first⟩⟩
        have below : t j < u := (mem_filter.mp hj).2
        have inner : j ≠ Fin.last n := by
          rintro rfl
          exact lt_asymm below last
        obtain ⟨k,rfl⟩ := Fin.exists_castSucc_eq.mpr inner
        refine ⟨k,below,?_⟩
        rcases lt_or_gt_of_ne (off k.succ) with bad | good
        · exact absurd (max k.succ (mem_filter.mpr ⟨mem_univ _,bad⟩))
            (not_le.mpr Fin.castSucc_lt_succ)
        · exact good
      rcases lt_or_gt_of_ne (mul_ne_zero (nz k.castSucc) (nz k.succ)) with opp | same
      · let b : Fin n → ℝ := fun i => if i = k then u else (t i.castSucc + t i.succ) / 2
        have gap (i : Fin n) : t i.castSucc < b i ∧ b i < t i.succ := by
          by_cases e : i = k
          · simp only [b,if_pos e]
            exact e ▸ ⟨lo,hi⟩
          · simp only [b,if_neg e]
            exact mid ht i
        obtain ⟨G,dG,sG,-,vanish,-⟩ := separator ht nz gap
        have at_u : G.eval u = 0 := by
          have r := vanish k opp
          simp only [b,if_pos] at r
          exact r
        exact absurd at_u (none G (by omega) sG)
      · exact ⟨k,same,lo,hi⟩
  · refine absurd root (none _ shift fun j => ?_)
    rw [eval_mul,eval_sub,eval_X,eval_C,← mul_assoc]
    exact mul_pos (sign j) (sub_pos.mpr (before.trans_le (ht.monotone (Fin.zero_le j))))

/-- For strictly increasing nodes and a polynomial positive at the nodes, the Cauchy
transform of the weights has a zero strictly between two consecutive nodes whose charges
have the same sign. -/
theorem gap_exists (ht : StrictMono t) {Q : ℝ[X]} (pos : ∀ j, 0 < Q.eval (t j)) {k : Fin n}
    (same : 0 < c k.castSucc * c k.succ) :
    ∃ u, t k.castSucc < u ∧ u < t k.succ ∧ transform t c α Q u = 0 := by
  let ν (j : Fin (n+1)) := c j / Q.eval (t j) ^ α
  let f (u : ℝ) := ∑ j, ν j * ∏ l ∈ univ.erase j, (t l - u)
  have cont : Continuous f := by fun_prop
  have node (i : Fin (n+1)) : f (t i) = ν i * ∏ l ∈ univ.erase i, (t l - t i) := by
    simp only [f]
    rw [sum_eq_single i]
    · intro j _ ne
      rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ i⟩) (sub_self _),mul_zero]
    · exact fun h => absurd (mem_univ i) h
  have link (u : ℝ) (off : ∀ j, t j ≠ u) :
      f u = (∏ l, (t l - u)) * transform t c α Q u := by
    rw [transform,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have gap := sub_ne_zero.mpr (off j)
    rw [← mul_prod_erase univ _ (mem_univ j)]
    simp only [ν]
    field_simp
  have lt : t k.castSucc < t k.succ := ht Fin.castSucc_lt_succ
  have m₁ : k.succ ∈ univ.erase k.castSucc :=
    mem_erase.mpr ⟨(Fin.castSucc_lt_succ (i := k)).ne',mem_univ _⟩
  have m₂ : k.castSucc ∈ univ.erase k.succ :=
    mem_erase.mpr ⟨(Fin.castSucc_lt_succ (i := k)).ne,mem_univ _⟩
  have rest : 0 < (∏ l ∈ (univ.erase k.castSucc).erase k.succ, (t l - t k.castSucc)) *
      ∏ l ∈ (univ.erase k.castSucc).erase k.succ, (t l - t k.succ) := by
    rw [← prod_mul_distrib]
    refine prod_pos fun l hl => ?_
    obtain ⟨ne',hl'⟩ := mem_erase.mp hl
    rcases lt_or_gt_of_ne (mem_erase.mp hl').1 with below | above
    · have b := ht below
      exact mul_pos_of_neg_of_neg (sub_neg.mpr b) (sub_neg.mpr (b.trans lt))
    · have a := ht (lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp above) ne'.symm)
      exact mul_pos (sub_pos.mpr (lt.trans a)) (sub_pos.mpr a)
  have weights : 0 < ν k.castSucc * ν k.succ := by
    simp only [ν]
    rw [div_mul_div_comm]
    exact div_pos same (mul_pos (Real.rpow_pos_of_pos (pos _) α) (Real.rpow_pos_of_pos (pos _) α))
  have ends : f (t k.castSucc) * f (t k.succ) < 0 := by
    rw [node,node,← mul_prod_erase _ _ m₁,← mul_prod_erase _ _ m₂,
      erase_right_comm (a := k.succ) (b := k.castSucc)]
    have gap : (t k.succ - t k.castSucc) * (t k.castSucc - t k.succ) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr lt) (sub_neg.mpr lt)
    nlinarith [mul_pos weights rest,mul_neg_of_neg_of_pos gap (mul_pos weights rest)]
  obtain ⟨u,⟨lo,hi⟩,zero⟩ : ∃ u ∈ Set.Ioo (t k.castSucc) (t k.succ), f u = 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul ends.ne) with neg | pos'
    · exact intermediate_value_Ioo lt.le cont.continuousOn
        ⟨neg,pos_of_mul_neg_right ends neg.le⟩
    · exact intermediate_value_Ioo' lt.le cont.continuousOn
        ⟨neg_of_mul_neg_right ends pos'.le,pos'⟩
  have off (j : Fin (n+1)) : t j ≠ u := by
    rcases le_or_gt j k.castSucc with le | gt
    · exact ((ht.monotone le).trans_lt lo).ne
    · exact (hi.trans_le (ht.monotone (Fin.castSucc_lt_iff_succ_le.mp gt))).ne'
  rw [link u off] at zero
  exact ⟨u,lo,hi,(mul_eq_zero.mp zero).resolve_left
    (prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (off l))⟩

/-- With strictly increasing nodes, nonzero charges and at most 2a+1 sign changes, the
Cauchy transform of the weights of a point of the first 2a+1 rows has at most one zero
strictly between two consecutive nodes. -/
theorem gap_unique (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : changes c ≤ 2*a+1)
    {Q : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) {u v : ℝ}
    (zu : transform t c α Q u = 0) (zv : transform t c α Q v = 0) {k : Fin n}
    (hu : t k.castSucc < u ∧ u < t k.succ) (hv : t k.castSucc < v ∧ v < t k.succ) : u = v := by
  obtain ⟨F,deg,sign,-,-⟩ := separator ht nz (mid ht)
  have side (j : Fin (n+1)) : t j ≠ u ∧ t j ≠ v ∧ 0 < (t j - u) * (t j - v) := by
    rcases le_or_gt j k.castSucc with le | gt
    · have lo := ht.monotone le
      exact ⟨(lo.trans_lt hu.1).ne,(lo.trans_lt hv.1).ne,mul_pos_of_neg_of_neg
        (sub_neg.mpr (lo.trans_lt hu.1)) (sub_neg.mpr (lo.trans_lt hv.1))⟩
    · have hi := ht.monotone (Fin.castSucc_lt_iff_succ_le.mp gt)
      exact ⟨(hu.2.trans_le hi).ne',(hv.2.trans_le hi).ne',mul_pos
        (sub_pos.mpr (hu.2.trans_le hi)) (sub_pos.mpr (hv.2.trans_le hi))⟩
  have small : F.natDegree < 2*a+2 := by omega
  have tu := zero_test h.2.2.2 (fun j => (side j).1) zu small
  have tv := zero_test h.2.2.2 (fun j => (side j).2.1) zv small
  have pos : 0 < ∑ j, c j / Q.eval (t j) ^ α * F.eval (t j) / ((t j - u) * (t j - v)) :=
    sum_pos (fun j _ => div_pos (by
      rw [div_mul_eq_mul_div]
      exact div_pos (sign j) (Real.rpow_pos_of_pos (h.2.2.1 (t j)) α)) (side j).2.2)
      ⟨0,mem_univ _⟩
  have diff : (u - v) * ∑ j, c j / Q.eval (t j) ^ α * F.eval (t j) / ((t j - u) * (t j - v)) =
      0 := by
    rw [mul_sum,← sub_self (0 : ℝ)]
    nth_rewrite 1 [← tu]
    rw [← tv,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have gu := sub_ne_zero.mpr (side j).1
    have gv := sub_ne_zero.mpr (side j).2.1
    generalize c j / Q.eval (t j) ^ α * F.eval (t j) = μ
    field_simp
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right pos.ne')

/-- With strictly increasing nodes, nonzero charges and at most 2a+2 sign changes, at a
zero of the Cauchy transform of the weights of a point of the first 2a+1 rows that lies
strictly between two consecutive nodes whose charges have the same sign, the slope of the
Cauchy transform has the sign of these charges. In particular the zero is simple. -/
theorem gap_slope (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : changes c ≤ 2*a+2)
    {Q : ℝ[X]} (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) {u : ℝ}
    (zero : transform t c α Q u = 0) {k : Fin n} (same : 0 < c k.castSucc * c k.succ)
    (left : t k.castSucc < u) (right : u < t k.succ) :
    0 < c k.castSucc * slope t c α Q u := by
  obtain ⟨F,deg,sign,inner,-⟩ := separator ht nz (mid ht)
  have off (j : Fin (n+1)) : t j ≠ u := by
    rcases le_or_gt j k.castSucc with le | gt
    · exact ((ht.monotone le).trans_lt left).ne
    · exact (right.trans_le (ht.monotone (Fin.castSucc_lt_iff_succ_le.mp gt))).ne'
  have up := slope_pos h.2.2.2 (fun j => h.2.2.1 (t j)) off zero (F := F) (by omega) sign
    (Nat.succ_pos n)
  have pos := inner k same u left right
  have p := mul_pos up pos
  rw [show F.eval u * slope t c α Q u * (c k.castSucc * F.eval u) =
    c k.castSucc * slope t c α Q u * (F.eval u * F.eval u) by ring] at p
  exact (mul_pos_iff_of_pos_right (mul_self_pos.mpr (right_ne_zero_of_mul pos.ne'))).mp p

variable {γ : ℝ → Fin (2*a+2) → ℝ} {η : ℝ → ℝ}

/-- Direction of a zero between like charges. Let the nodes increase strictly, with nonzero
charges and at most 2a+2 sign changes. Let poly a (γ s) lie in the level s for all s near
s₀, with γ differentiable at s₀. Let η have derivative η' at s₀, with η s a zero of the
Cauchy transform of the weights of poly a (γ s) for all s near s₀, and let η s₀ lie strictly
between two consecutive nodes k and k+1 whose charges have the same sign. Then η' has the
sign of these charges. -/
theorem gap_direction (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : changes c ≤ 2*a+2)
    {η' s₀ : ℝ} (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s)
    (diff : DifferentiableAt ℝ γ s₀) (dη : HasDerivAt η η' s₀)
    (zero : ∀ᶠ s in 𝓝 s₀, transform t c α (poly a (γ s)) (η s) = 0) {k : Fin n}
    (same : 0 < c k.castSucc * c k.succ) (left : t k.castSucc < η s₀)
    (right : η s₀ < t k.succ) : 0 < c k.castSucc * η' := by
  obtain ⟨F,deg,sign,inner,-⟩ := separator ht nz (mid ht)
  have off (j : Fin (n+1)) : t j ≠ η s₀ := by
    rcases le_or_gt j k.castSucc with le | gt
    · exact ((ht.monotone le).trans_lt left).ne
    · exact (right.trans_le (ht.monotone (Fin.castSucc_lt_iff_succ_le.mp gt))).ne'
  have dir := root_direction lvl diff dη off zero (F := F) (by omega) sign
  have pos := inner k same (η s₀) left right
  have p := mul_pos dir pos
  rw [show η' * F.eval (η s₀) * (c k.castSucc * F.eval (η s₀)) =
    c k.castSucc * η' * (F.eval (η s₀) * F.eval (η s₀)) by ring] at p
  exact (mul_pos_iff_of_pos_right (mul_self_pos.mpr (right_ne_zero_of_mul pos.ne'))).mp p

/-- Monotone motion of a zero between like charges. Let the nodes increase strictly, with
nonzero charges and at most 2a+2 sign changes, and let I be an interval of parameters. For
every s in I let γ and η be differentiable at s, with poly a (γ r) in the level r and η r
a zero of the Cauchy transform of its weights for all r near s, and let η s lie strictly
between two consecutive nodes k and k+1 whose charges have the same sign. Then the charge
of k times η is strictly increasing on I. -/
theorem gap_strictMono (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (few : changes c ≤ 2*a+2)
    {I : Set ℝ} (conv : Convex ℝ I)
    (lvl : ∀ s ∈ I, ∀ᶠ r in 𝓝 s, poly a (γ r) ∈ level t c α a r)
    (diff : ∀ s ∈ I, DifferentiableAt ℝ γ s) (dη : ∀ s ∈ I, DifferentiableAt ℝ η s)
    (zero : ∀ s ∈ I, ∀ᶠ r in 𝓝 s, transform t c α (poly a (γ r)) (η r) = 0) {k : Fin n}
    (same : 0 < c k.castSucc * c k.succ)
    (inside : ∀ s ∈ I, t k.castSucc < η s ∧ η s < t k.succ) :
    StrictMonoOn (fun s => c k.castSucc * η s) I := by
  refine strictMonoOn_of_deriv_pos conv
    (fun s hs => ((dη s hs).const_mul _).continuousAt.continuousWithinAt) fun s hs => ?_
  have mem := interior_subset hs
  rw [((dη s mem).hasDerivAt.const_mul (c k.castSucc)).deriv]
  exact gap_direction ht nz few (lvl s mem) (diff s mem) (dη s mem).hasDerivAt (zero s mem)
    same (inside s mem).1 (inside s mem).2

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
