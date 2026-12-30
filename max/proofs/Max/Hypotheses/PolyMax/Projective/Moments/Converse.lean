import Max.Hypotheses.PolyMax.Projective.Moments.Partial
import Max.Hypotheses.PolyMax.Projective.Moments.Reconstruct
import Max.Hypotheses.PolyMax.Projective.Isolation.Weights

/-! # The exact row criterion for full inverse-power moments -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Polynomial Finset Isolation
open scoped Classical

variable {n a : ℕ} {d w : Fin (n+1) → ℝ} {t c : Fin (n+1) → ℝ}
  {y : Fin a → ℂ} {Q : ℝ[X]} {α x : ℝ}

/-- The row must vanish as often as the factor occurs. -/
def Covers (d w : Fin (n+1) → ℝ) (y : Fin a → ℂ) : Prop :=
  ∀ u : ℂ, ∀ k < (Finset.univ.filter fun i => y i = u).card, moment d w u k = 0

theorem Covers.paired_orders (cov : Covers d w y) (up : Upper y) :
    ∀ u : ℂ, ∀ k < (Finset.univ.filter fun i => paired y i = u).card,
      moment d w u k = 0 := by
  intro u k hk
  rw [← Nat.cast_id (Finset.univ.filter fun i => paired y i = u).card,
    ← sum_boole,Fintype.sum_sum_type] at hk
  simp only [paired,Sum.elim_inl,Sum.elim_inr] at hk
  by_cases pos : 0 < u.im
  · have ne (i) : conj (y i) ≠ u := by
      rintro rfl
      exact (neg_neg_of_pos (up i)).not_gt pos
    apply cov u k
    simp only [ne,if_false,sum_const_zero,add_zero] at hk
    rw [← Nat.cast_id (Finset.univ.filter fun i => y i = u).card,← sum_boole]
    exact hk
  have ne (i) : y i ≠ u := fun eq => pos (eq ▸ up i)
  have eq (i) : conj (y i) = u ↔ y i = conj u := by
    rw [← (starRingEnd ℂ).injective.eq_iff (a := y i)]
    simp
  simp only [ne,if_false,sum_const_zero,zero_add,eq,sum_boole,Nat.cast_id] at hk
  have h := cov (conj u) k hk
  rw [← conj_moment] at h
  exact (_root_.map_eq_zero (starRingEnd ℂ)).mp h

private theorem paired_prod (hq : Q.map Complex.ofRealHom = reconstruct x y) (up : Upper y) (v : ℝ) :
    (∏ i, form (v-x) (paired y i)) * (↑(Q.eval x) : ℂ) = Q.eval v := by
  rw [eval_scale hq up v,Fintype.prod_sum_type,
    ← prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_prod]
  apply congrArg (· * (↑(Q.eval x) : ℂ))
  refine prod_congr rfl fun i _ => ?_
  simp only [paired,Sum.elim_inl,Sum.elim_inr,← conj_form,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem Covers.vanish (hq : Q.map Complex.ofRealHom = reconstruct (t 0) y)
    (up : Upper y) (pos : ∀ v, 0 < Q.eval v)
    (cov : Covers (offsets t) (weights (offsets t) c (fun _ => 2*(α-1)) y) y) :
    Vanish t c α Q a := by
  intro k hk
  have off (i : Fin a ⊕ Fin a) (j) : form (offsets t j) (paired y i) ≠ 0 := by
    cases i with
    | inl i => exact up.noPole _ i j
    | inr i =>
      change form _ (conj (y i)) ≠ 0
      rw [← conj_form]
      exact (_root_.map_ne_zero (starRingEnd ℂ)).mpr (up.noPole (offsets t) i j)
  have size : k < (Finset.univ : Finset (Fin a ⊕ Fin a)).card := by
    simpa [two_mul] using hk
  have van := translated (t 0) (partial_fractions off _ (cov.paired_orders up)) size
  have scale := Real.rpow_pos_of_pos (pos (t 0)) (α-1)
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos scale (pos (t 0))).ne')
  rw [Complex.ofReal_zero,mul_zero,← van,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have eq := paired_prod hq up (t j)
  have nj := Complex.ofReal_ne_zero.mpr (pos (t j)).ne'
  have nx := Complex.ofReal_ne_zero.mpr (pos (t 0)).ne'
  unfold offsets
  rw [weights_eq hq up pos,Complex.ofReal_sub,sub_add_cancel,
    show (∏ i, form (t j - t 0) (paired y i)) = (↑(Q.eval (t j)) : ℂ) / Q.eval (t 0) from
      (eq_div_iff nx).mpr eq]
  push_cast
  field_simp

theorem covers_of_injective (inj : Function.Injective y)
    (eq : ∀ i, row d w (y i) = 0) : Covers d w y := by
  intro u k hk
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
  obtain rfl := (mem_filter.mp hi).2.symm
  have one : (Finset.univ.filter fun j => y j = y i) = {i} := by
    ext j
    simp [inj.eq_iff]
  rw [one,Finset.card_singleton] at hk
  rw [show k = 0 by omega,moment_zero,eq]

theorem Vanish.covers (mom : Vanish t c α Q a)
    (size : Q.natDegree = 2*a) (pos : ∀ v, 0 < Q.eval v) (up : Upper y)
    (hq : Q.map Complex.ofRealHom = reconstruct (t 0) y) :
    Covers (offsets t) (weights (offsets t) c (fun _ => 2*(α-1)) y) y := by
  intro u k hk
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
  obtain rfl := (mem_filter.mp hi).2.symm
  exact mom.lower size pos hq up (up i) _ (fun _ h => (mem_filter.mp h).2) hk

/-- In particular, distinct upper slots satisfying the ordered system
always give a genuine solution of the full moment problem. -/
theorem solution_of_injective (up : Upper y) (inj : Function.Injective y)
    (eq : system (offsets t) c (fun _ => 2*(α-1)) y = 0) :
    polynomial (t 0) y ∈ solutions t c α a := by
  obtain ⟨monic,size,pos⟩ := shape (t 0) up
  exact ⟨monic,size,pos,Covers.vanish (polynomial_map _ _) up pos
    (covers_of_injective inj (fun i => congrFun eq i))⟩

theorem solution_iff (up : Upper y) :
    polynomial (t 0) y ∈ solutions t c α a ↔
      Covers (offsets t) (weights (offsets t) c (fun _ => 2*(α-1)) y) y := by
  obtain ⟨monic,size,pos⟩ := shape (t 0) up
  exact ⟨fun h => h.2.2.2.covers size pos up (polynomial_map _ _),
    fun h => ⟨monic,size,pos,h.vanish (polynomial_map _ _) up pos⟩⟩

end
end Max.Hypotheses.PolyMax.Projective.Moments
