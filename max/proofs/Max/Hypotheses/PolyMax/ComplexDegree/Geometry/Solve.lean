import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Distance

/-! # Real interpolation and complex injectivity for the distance transform -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}

private def squareMatrix (p : Fin n → Space) (s : Finset (Fin n)) :
    (s → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun f k := ∑ i : s, f i * sep p i k
  map_add' x y := by
    ext k
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    ext k
    simp [Finset.mul_sum, mul_assoc]

private def extend {E : Type} [Zero E] (s : Finset (Fin n)) (v : s → E) (i : Fin n) : E :=
  if h : i ∈ s then v ⟨i,h⟩ else 0

private theorem row_extend (p : Fin n → Space) (s : Finset (Fin n))
    (v : s → ℝ) (i : s) :
    distRow p s (extend s v) i = squareMatrix p s v i := by
  unfold distRow
  rw [← s.sum_coe_sort]
  simp [extend, squareMatrix]

theorem General.solve (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 4)
    (b : Fin n → ℝ) : ∃ f, ∀ i ∈ s, distRow p s f i = b i := by
  have inj : Function.Injective (squareMatrix p s) := by
    intro u v e
    have ker : ∀ i ∈ s, distRow p s (extend s (u-v)) i = 0 := fun i hi => by
      rw [row_extend p s _ (⟨i,hi⟩ : s), map_sub, e, sub_self]; rfl
    funext k
    simpa [extend, sub_eq_zero] using gp.kernel lo hs ker k k.property
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp inj (fun i : s => b i)
  exact ⟨extend s v, fun i hi => (row_extend p s v ⟨i,hi⟩).trans
    (congrFun hv ⟨i,hi⟩)⟩

def row (p : Fin n → Space) (s : Finset (Fin n)) (f : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ k ∈ s, f k * (sep p k i : ℂ)

theorem row_re (p : Fin n → Space) (s : Finset (Fin n)) (f : Fin n → ℂ) (i : Fin n) :
    (row p s f i).re = distRow p s (fun k => (f k).re) i := by
  simp [row, distRow, Complex.re_sum]

theorem row_im (p : Fin n → Space) (s : Finset (Fin n)) (f : Fin n → ℂ) (i : Fin n) :
    (row p s f i).im = distRow p s (fun k => (f k).im) i := by
  simp [row, distRow, Complex.im_sum]

theorem General.row_kernel (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 4)
    {f : Fin n → ℂ} (zero : ∀ i ∈ s, row p s f i = 0) : ∀ i ∈ s, f i = 0 := by
  have real : ∀ i ∈ s, distRow p s (fun k => (f k).re) i = 0 := by
    intro i hi; rw [← row_re, zero i hi]; rfl
  have imag : ∀ i ∈ s, distRow p s (fun k => (f k).im) i = 0 := by
    intro i hi; rw [← row_im, zero i hi]; rfl
  exact fun i hi => Complex.ext (gp.kernel lo hs real i hi) (gp.kernel lo hs imag i hi)

theorem General.row_eq (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 4)
    {f g : Fin n → ℂ} (eq : ∀ i ∈ s, row p s f i = row p s g i) :
    ∀ i ∈ s, f i = g i := by
  have h : ∀ i ∈ s, row p s (f-g) i = 0 := by
    intro i hi
    unfold row
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (eq i hi)
  exact fun i hi => sub_eq_zero.mp (gp.row_kernel lo hs h i hi)

theorem row_affine (p : Fin n → Space) (s : Finset (Fin n)) (f g : Fin n → ℝ)
    (z : ℂ) (i : Fin n) :
    row p s (fun k => z * f k - g k) i =
      z * (distRow p s f i : ℂ) - (distRow p s g i : ℂ) := by
  simp [row, distRow, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

end
end Max.Hypotheses.PolyMax.ComplexDegree
