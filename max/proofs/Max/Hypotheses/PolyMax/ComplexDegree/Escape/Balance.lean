import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Gram

/-! # Complex moments against an affine level -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)} {f : Fin n → ℂ}

/-- First moment, with no complex conjugations. -/
def bary (p : Fin n → Space) (f : Fin n → ℂ) := ∑ i, f i • embed (p i)

theorem General.row_constant (gp : General p) (hs : s.card ≤ 4)
    (total : ∑ i ∈ s, f i = 0) {r : ℂ} (rows : ∀ i ∈ s, row p s f i = r) :
    ∀ i ∈ s, f i = 0 := by
  have re := congrArg Complex.re total
  have im := congrArg Complex.im total
  rw [Complex.re_sum, Complex.zero_re] at re
  rw [Complex.im_sum, Complex.zero_im] at im
  intro i hi
  exact Complex.ext
    (gp.constant hs re (r := r.re) (fun k hk => by rw [← row_re, rows k hk]) i hi)
    (gp.constant hs im (r := r.im) (fun k hk => by rw [← row_im, rows k hk]) i hi)

/-- Zero total weight and a moment orthogonal to every site
difference force all weights to vanish. -/
theorem General.moment_constant (gp : General p) (hs : s.card ≤ 4)
    (total : ∑ i ∈ s, f i = 0) {r : ℂ}
    (dots : ∀ k ∈ s, (∑ i ∈ s, f i • embed (p i)) ⬝ᵥ embed (p k) = r) :
    ∀ i ∈ s, f i = 0 := by
  apply gp.row_constant hs total (r := (∑ i ∈ s, f i * quad 0 (p i)) - 2 * r)
  intro k hk
  have eq := sum_arm_dot p s 0 f k
  simp only [arm, zero_sub, smul_neg, Finset.sum_neg_distrib, neg_dotProduct,
    dotProduct_neg, neg_neg, total, zero_mul, add_zero, dots k hk] at eq
  linear_combination eq

namespace Escape

private def augment (p : Fin n → Space) (s : Finset (Fin n)) :
    (s → ℂ) →ₗ[ℂ] (ℂ × V) where
  toFun g := (∑ i, g i, ∑ i, g i • embed (p i))
  map_add' g h := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a g := by simp [Finset.mul_sum, Finset.smul_sum, mul_smul]

private theorem spanning (gp : General p) (hs : s.card = 4) :
    Function.Surjective (augment p s) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := augment p s) (by simp [V, hs])).mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g h
  let f (i : Fin n) := if h : i ∈ s then g ⟨i,h⟩ else (0 : ℂ)
  have total : ∑ i ∈ s, f i = 0 := by
    rw [← s.sum_coe_sort]
    simpa [f, augment] using congrArg Prod.fst h
  have mom : ∑ i ∈ s, f i • embed (p i) = 0 := by
    rw [← s.sum_coe_sort]
    simpa [f, augment] using congrArg Prod.snd h
  funext i
  simpa [f] using gp.moment_constant hs.le total (r := 0)
    (fun k _ => by rw [mom, zero_dotProduct]) i i.property

/-- No nontrivial affine level of a complex linear functional
contains four sites in general position. -/
theorem level_card (gp : General p) {x : V} (nz : x ≠ 0) {r : ℂ}
    (level : ∀ i ∈ s, x ⬝ᵥ embed (p i) = r) : s.card ≤ 3 := by
  by_contra! many
  obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card from many)
  apply nz
  funext k
  obtain ⟨g,h⟩ := spanning gp card (0,Pi.single k 1)
  have tot : ∑ i, g i = 0 := congrArg Prod.fst h
  have mom : ∑ i, g i • embed (p i) = Pi.single k 1 := congrArg Prod.snd h
  calc
    x k = x ⬝ᵥ Pi.single k 1 := by rw [dotProduct_single, mul_one]
    _ = ∑ i : t, g i * r := by
      rw [← mom, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [dotProduct_smul, smul_eq_mul, level i (sub i.property)]
    _ = 0 := by rw [← Finset.sum_mul, tot, zero_mul]

end Escape

end
end Max.Hypotheses.PolyMax.ComplexDegree
