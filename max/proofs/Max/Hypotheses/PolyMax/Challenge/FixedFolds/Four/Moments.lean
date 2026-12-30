import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Span

/-! # Two physical equilibria impose four scalar moment constraints -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

variable {e v w X Y X' Y' : Space}

private theorem same_u {a b c d t U V K : ℝ} (one : Input a b c d t U K)
    (two : Input a b c d t V K) (nk : K ≠ 0) : U = V := by
  let D := 2*c+d-(a+2*b)*K-K^2
  have eq (W : ℝ) (h : Input a b c d t W K) : (W-K)*D = K*(c-d-2*(a-b)*K+K^2) := by
    unfold D
    linear_combination h.left
  have nz : D ≠ 0 := right_ne_zero_of_mul
    ((eq U one).trans_ne (mul_ne_zero nk one.positive))
  exact sub_left_inj.mp (mul_right_cancel₀ nz ((eq U one).trans (eq V two).symm))

theorem Site.same (s : Site e v w X Y) (s' : Site e v w X' Y')
    (nh : h e v w X Y ≠ 0) (nh' : h e v w X' Y' ≠ 0)
    (t : ratio X Y = ratio X' Y') (l : k e w X Y = k e w X' Y') (nk : k e w X Y ≠ 0) :
    X = X' := by
  have rt : r X Y = r X' Y' := congrArg (·^3) t
  have b := s'.input nh'
  rw [← rt,← t,← l] at b
  have eq := same_u (s.input nh) b nk
  have hh : h e v w X Y = h e v w X' Y' := by rw [h,h,l,eq]
  apply smul_right_injective Space nh
  dsimp only
  rw [s.left,hh,s'.left,l,rt]

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x y : Space}

theorem weight_ratio (left : Equilibrium p q x) (right : Equilibrium p q y) (i : Fin 4) :
    weight p q y i = weight p q x i * r (x-p i) (y-p i) := by
  have nx := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (left.1 i))
  have ny := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (right.1 i))
  simp only [weight,dist_eq_norm,r,ratio]
  field_simp

private theorem summed {A B f g : Fin 4 → ℝ} {U : Fin 4 → Space}
    (rel : ∀ i, A i • U i =
      ‖e‖^2 • v - (‖e‖^2 * f i) • w - g i • e)
    (eq : ∑ i, (B i*A i) • U i = 0) :
    (‖e‖^2 * ∑ i, B i) • v - (‖e‖^2 * ∑ i, B i*f i) • w -
      (∑ i, B i*g i) • e = 0 := by
  rw [← eq]
  simp only [Finset.mul_sum,Finset.sum_smul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul (B i) (A i),rel]
  module

theorem moments (hq : ∀ i, q i ≠ 0) (left : Equilibrium p q x) (right : Equilibrium p q y)
    (ind : Independent e v w) (loc : ∀ i, Site e v w (x-p i) (y-p i))
    (nh : ∀ i, h e v w (x-p i) (y-p i) ≠ 0) :
    ∃ d : Fin 4 → ℝ, (∀ i, d i ≠ 0) ∧ (∑ i, d i = 0) ∧
      (∑ i, d i*r (x-p i) (y-p i) = 0) ∧ (∑ i, d i*r (x-p i) (y-p i)^2 = 0) ∧
      ∑ i, d i*k e w (x-p i) (y-p i) = 0 := by
  let H (i) := h e v w (x-p i) (y-p i)
  let d (i) := weight p q x i / H i
  let f (i) := r (x-p i) (y-p i)
  have dl (i) : d i * H i = weight p q x i := div_mul_cancel₀ _ (nh i)
  have dr (i) : d i * f i * H i = weight p q y i := by
    rw [mul_right_comm,dl,weight_ratio left right]
  have a := summed (A := H) (B := d) (fun i => (loc i).left)
    (by simp_rw [dl]; exact left.2)
  have b := summed (A := H) (B := fun i => d i * f i) (fun i => (loc i).right)
    (by simp_rw [dr]; exact right.2)
  have nz := pow_ne_zero 2 (norm_ne_zero_iff.mpr (loc 0).ne)
  obtain ⟨h0,h1,hk⟩ := ind _ _ _ a
  have h2 := (mul_eq_zero.mp (ind _ _ _ b).2.1).resolve_left nz
  refine ⟨d,fun i => div_ne_zero (div_ne_zero (hq i) (pow_ne_zero _
    (dist_ne_zero.mpr (left.1 i)))) (nh i),(mul_eq_zero.mp h0).resolve_left nz,
    (mul_eq_zero.mp h1).resolve_left nz,?_,hk⟩
  simpa only [f,mul_assoc,← sq] using h2

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
