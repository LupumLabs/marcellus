import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFit

/-! # One actual chart counts every companion row in a ball

Fix a witness before choosing the observations. Every equilibrium in
the ball of radius rη/6 uses the same frame, two polynomials, price
and tail. The weighted count tests the absolute axial coordinate
against each reciprocal relative determinant. In the concentric ball
of radius rη/24, any finite set of equilibria with relative determinant
at least 2⁻ᴸ has size at most (2k−1)²(L+2(2k−1)+22).
The centre may be singular or need not itself be an equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCount

open Electrostatics Finset BranchFlatMoment BranchJetFit BranchJetChart BranchJetFrame
open BranchFormShear BranchJetResultant HeightMomentIsolation LiftProject SplitScale

set_option autoImplicit false
noncomputable section

variable {n k L m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {r M η B : ℝ} {F : Frame} {P : Form} {T : Finset Space}

theorem weighted (live : ∃ i, q i ≠ 0) (h : Witness p q c r M η k F P B)
    (roots : ∀ x ∈ T, Equilibrium p q x) (close : ∀ x ∈ T, dist c x ≤ radius η r)
    {b : Space → ℝ} (det : ∀ x ∈ T, 1 ≤ b x * |relative p q x|)
    (budget : 2^22 * (∑ x ∈ T, |coords F η r c x 0|^m * b x) ≤ 1) :
    T.card ≤ (width k)^2*m := by
  let w (i : T) := coords F η r c i.val
  let v (i : T) := sample F η (w i)
  have rp := h.control.pos
  have ep := h.lo
  have pos : 0 < radius η r := by unfold radius; positivity
  have box : UnitBox w := fun i j => (ball F ep h.hi rp j).trans
    ((div_le_one pos).mpr (close _ i.property))
  have eq (i : T) : point c (3*r) v i = i.val := physical F ep rp c _
  have reg (i : T) : Equilibrium p q (point c (3*r) v i) := by
    rw [eq]
    exact roots _ i.property
  have inj : Function.Injective (point c (3*r) v) := by
    intro i j same
    exact Subtype.ext ((eq i).symm.trans (same.trans (eq j)))
  have one : Function.Injective w := by
    intro i j same
    exact inj (by simp only [point,v,same])
  have clear (i : T) (j : Fin n) : 64*(3*r) ≤ dist (point c (3*r) v i) (p j) := by
    rw [eq]
    have cl := close _ i.property
    rw [radius] at cl
    linarith only [h.control.far,nearest p c j,cl,mul_le_of_le_one_right rp.le h.hi,
      dist_triangle c i.val (p j),rp]
  have fit := reduce h box (fun i => (reg i).2)
  rw [← Fintype.card_coe]
  apply BranchJetShared.weighted live box fit (maps F ep.le h.hi w) one
    (by positivity : 0 < 3*r) inj reg clear (b := fun i => b i.val)
  · intro i
    rw [eq]
    exact det _ i.property
  rw [← T.sum_coe_sort] at budget
  exact budget

theorem selected {g t : ℕ} (live : ∃ i, q i ≠ 0) (h : Witness p q c r M η k F P B)
    (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, 2^g * dist c x ≤ radius η r)
    (det : ∀ x ∈ T, 1 ≤ (2:ℝ)^L * |relative p q x|)
    (size : T.card ≤ 2^t) (paid : L+22+t ≤ g*m) :
    T.card ≤ (width k)^2*m := by
  have rp := h.control.pos
  have ep := h.lo
  have pos : 0 < radius η r := by unfold radius; positivity
  have bound (x) (hx : x ∈ T) : |coords F η r c x 0| ≤ ((2:ℝ)^g)⁻¹ := by
    apply (ball F ep h.hi rp 0).trans
    rw [← one_div,div_le_div_iff₀ pos (by positivity),one_mul,mul_comm]
    exact close x hx
  apply weighted live h roots _ (b := fun _ => 2^L) det
  · have cmp := sum_le_sum (s := T) fun x hx =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (abs_nonneg _) (bound x hx) m) (show (0:ℝ) ≤ 2^L by positivity)
    apply (mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^22 by positivity)).trans
    have card : (T.card : ℝ) ≤ 2^t := by exact_mod_cast size
    rw [sum_const,nsmul_eq_mul,inv_pow]
    have price := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) paid
    rw [pow_add _ _ t,pow_add _ _ 22,pow_mul] at price
    field_simp
    linarith only [price,mul_le_mul_of_nonneg_left card (by positivity : (0:ℝ) ≤ 2^L*2^22)]
  intro x hx
  exact (le_mul_of_one_le_left dist_nonneg (one_le_pow₀ (by norm_num))).trans (close x hx)

theorem count (live : ∃ i, q i ≠ 0) (h : Witness p q c r M η k F P B)
    (roots : ∀ x ∈ T, Equilibrium p q x)
    (close : ∀ x ∈ T, dist c x ≤ r*η/24)
    (det : ∀ x ∈ T, 1 ≤ (2:ℝ)^L * |relative p q x|) :
    T.card ≤ (width k)^2*(L+2*width k+22) := by
  by_contra! many
  let d := width k
  let m := L+2*d+22
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have size' : A.card = d^2*m+1 := size
  have le : A.card ≤ 2^(2*d+m) := by
    have hi : d^2 ≤ 2^(2*d) := by
      rw [mul_comm,pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    rw [size',pow_add]
    exact Nat.succ_le_of_lt ((Nat.mul_le_mul_right _ hi).trans_lt
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)))
  have same (x) (hx : x ∈ A) : (2:ℝ)^2 * dist c x ≤ radius η r := by
    rw [radius]
    linarith only [close x (sub hx)]
  have few := selected live h (fun x hx => roots x (sub hx)) same
    (fun x hx => det x (sub hx)) le (by unfold m; omega : L+22+(2*d+m) ≤ 2*m)
  exact Nat.not_succ_le_self _ (size' ▸ few)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCount
