import Max.Hypotheses.PolyMax.Meridian.Count
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Dual interpolation at distinct positive-height profiles

A singular evaluation matrix gives a nonzero left null vector. Treating
it as a signed charge array on the evaluation line makes both reflections
of every profile zeros of the meridional field.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Dual

open Electrostatics Finset Matrix

set_option autoImplicit false
noncomputable section

variable {n m : ℕ}

def kernel (a b t : ℝ) : ℝ := 1 / (Real.sqrt ((a-t)^2 + b^2))^3

def profile (a b A B : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (A i + t * B i) * kernel (a i) (b i) t

private theorem null_vector (a b A B : Fin n → ℝ) (nz : ∃ i, A i ≠ 0 ∨ B i ≠ 0)
    (t : Fin (n+n) → ℝ) (zero : ∀ j, profile a b A B (t j) = 0) :
    ∃ q : Fin (n+n) → ℝ, (∃ j, q j ≠ 0) ∧ ∀ i,
      (∑ j, q j * kernel (a i) (b i) (t j)) = 0 ∧
      (∑ j, q j * (t j * kernel (a i) (b i) (t j))) = 0 := by
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  let K (j : Fin (n+n)) (i : Fin n) := kernel (a i) (b i) (t j)
  let M : Matrix (Fin (n+n)) (Fin (n+n)) ℝ :=
    Matrix.of fun j k => Sum.elim (K j) (fun i => t j * K j i) (e.symm k)
  let c := fun k => Sum.elim A B (e.symm k)
  have nc : c ≠ 0 := by
    obtain ⟨i, hi|hi⟩ := nz
    · intro h
      exact hi (by simpa [c] using congrFun h (e (.inl i)))
    intro h
    exact hi (by simpa [c] using congrFun h (e (.inr i)))
  have right : M *ᵥ c = 0 := by
    ext j
    rw [mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (zero j)
    simp only [c, M, K, of_apply, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    ring
  obtain ⟨q, nonzero, left⟩ := exists_vecMul_eq_zero_iff.mpr
    (exists_mulVec_eq_zero_iff.mp ⟨c, nc, right⟩)
  refine ⟨q, not_forall.mp (fun z => nonzero (funext z)), fun i => ?_⟩
  constructor
  · simpa [vecMul, dotProduct, M, K] using congrFun left (e (.inl i))
  simpa [vecMul, dotProduct, M, K] using congrFun left (e (.inr i))

private theorem distance (a b t : ℝ) :
    dist (plane (a,b)) (axis t) = Real.sqrt ((a-t)^2 + b^2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [plane, axis, Fin.sum_univ_three, Real.norm_eq_abs]

private theorem dual_zero (t q : Fin m → ℝ) (a b : ℝ)
    (h : (∑ j, q j * kernel a b (t j)) = 0)
    (k : (∑ j, q j * (t j * kernel a b (t j))) = 0) :
    force t q (a,b) = 0 := by
  have coord (l : Fin 3) :
      field (axis ∘ t) q (plane (a,b)) l =
        ∑ j, weight (axis ∘ t) q (plane (a,b)) j * (plane (a,b) l - axis (t j) l) := by
    unfold field
    exact map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) l) _ _
  have wt (j) : weight (axis ∘ t) q (plane (a,b)) j = q j * kernel a b (t j) := by
    rw [weight, Function.comp_apply, distance, kernel, mul_one_div]
  apply Prod.ext
  · change field (axis ∘ t) q (plane (a,b)) 0 = 0
    rw [coord]
    refine Eq.trans (b := a * (∑ j, q j * kernel a b (t j)) -
      (∑ j, q j * (t j * kernel a b (t j)))) ?_ (by rw [h, k, mul_zero, sub_zero])
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [wt]
    simp [plane, axis]
    ring
  change field (axis ∘ t) q (plane (a,b)) 1 = 0
  rw [coord]
  refine Eq.trans (b := b * (∑ j, q j * kernel a b (t j))) ?_ (by rw [h, mul_zero])
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [wt]
  simp [plane, axis]
  ring

/-- Chebyshev bound for distinct profiles of strictly positive height
and arbitrary nontrivial affine numerators. -/
theorem count_positive (a b A B : Fin n → ℝ)
    (pos : ∀ i, 0 < b i) (inj : Function.Injective fun i => (a i,b i))
    (nz : ∃ i, A i ≠ 0 ∨ B i ≠ 0) (T : Finset ℝ)
    (zero : ∀ t ∈ T, profile a b A B t = 0) : T.card < 2*n := by
  classical
  by_contra! large
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (n+n)) ≤ Fintype.card T by
      rw [Fintype.card_fin, Fintype.card_coe]; omega)
  let t := fun j => (g j : ℝ)
  obtain ⟨q, nq, ann⟩ := null_vector a b A B nz t (fun j => zero _ (g j).property)
  let up (i) := (a i,b i)
  let down (i) := (a i,-b i)
  have sep : Disjoint (univ.image up) (univ.image down) := by
    refine disjoint_left.mpr ?_
    intro z m₁ m₂
    obtain ⟨i, _, rfl⟩ := mem_image.mp m₁
    obtain ⟨j, _, eq⟩ := mem_image.mp m₂
    have e : -b j = b i := congrArg Prod.snd eq
    linarith [pos j, pos i]
  have inv : Function.Injective down := by
    intro i j eq
    apply inj
    simpa [down] using eq
  have few := Meridian.count t q (fun _ _ e => g.injective (Subtype.ext e)) nq
    (univ.image up ∪ univ.image down) (by
      intro z hz
      rcases mem_union.mp hz with m | m
      · obtain ⟨i, _, rfl⟩ := mem_image.mp m
        exact ⟨(pos i).ne', dual_zero t q _ _ (ann i).1 (ann i).2⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp m
      refine ⟨neg_ne_zero.mpr (pos i).ne', dual_zero t q _ _ ?_ ?_⟩
      · simpa [kernel] using (ann i).1
      simpa [kernel] using (ann i).2)
  rw [card_union_of_disjoint sep, card_image_of_injective _ inj,
    card_image_of_injective _ inv, card_univ, Fintype.card_fin] at few
  exact (lt_irrefl _ few)

end
end Max.Hypotheses.PolyMax.Meridian.Dual
