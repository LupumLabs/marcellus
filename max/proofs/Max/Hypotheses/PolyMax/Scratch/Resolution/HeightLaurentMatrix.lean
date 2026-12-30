import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentChord

/-! # Exact determinant on physical pairs

The divided differences of the sources add before the determinant is
taken. At two distinct equilibria the physical displacement is a nonzero
kernel vector. On the diagonal one obtains the spatial derivative, even
when that equilibrium is singular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentMatrix

open HeightLaurentPoint HeightLaurentChord HeightMomentSecant Electrostatics Finset
open scoped Matrix

set_option autoImplicit false
noncomputable section

variable {ι : Type} {v : ι → Space} {z : ι → ℝ} {U T : ℝ} {c : Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {b i : ι}

def mat (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (U T : ℝ) (v : ι → Space) (z : ι → ℝ) (b i : ι) : Mat :=
  Matrix.of fun j k => ∑ l, q l * transfer c (p l) U T v z b i j k

theorem diagonal (h : Cone v z U T) (away : ∀ l, point c T v b ≠ p l) (q : Fin n → ℝ) :
    (mat p q c U T v z b b).det = (fderiv ℝ (field p q) (point c T v b)).det := by
  rw [← HeightMomentSecant.diagonal away q 1]
  congr 1
  ext j k
  rw [mat,Matrix.of_apply,matrix,Matrix.of_apply]
  apply sum_congr rfl
  intro l _
  rw [HeightLaurentChord.diagonal h (away l),HeightLaurentSecant.base,
    HeightMomentKernel.anchor,dist_eq_norm]
  ring

theorem increment (h : Cone v z U T) (away : ∀ l, point c T v b ≠ p l)
    (q : Fin n → ℝ) (i : ι) (j : Fin 3) :
    ∑ k, mat p q c U T v z b i j k * (point c T v i k - point c T v b k) =
      field p q (point c T v i) j - field p q (point c T v b) j := by
  simp only [mat,Matrix.of_apply,sum_mul,field,weight,WithLp.ofLp_sum,Finset.sum_apply,
    PiLp.smul_apply,smul_eq_mul]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  simp only [mul_assoc,← mul_sum]
  rw [HeightLaurentChord.increment h (away l),HeightLaurentSecant.field,
    HeightLaurentSecant.field,dist_eq_norm,dist_eq_norm]
  ring

theorem vanish (h : Cone v z U T) (x : Equilibrium p q (point c T v b))
    (y : Equilibrium p q (point c T v i)) (ne : point c T v i ≠ point c T v b) :
    (mat p q c U T v z b i).det = 0 := by
  let d (k : Fin 3) := point c T v i k - point c T v b k
  have ker : mat p q c U T v z b i *ᵥ d = 0 := by
    ext j
    have eq := HeightLaurentMatrix.increment h x.1 q i j
    rw [x.2,y.2,sub_self] at eq
    exact eq
  obtain ⟨k,nz⟩ : ∃ k, d k ≠ 0 := by
    by_contra! bad
    exact ne (by ext k; exact sub_eq_zero.mp (bad k))
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors ker
    (mem_nonZeroDivisors_iff_ne_zero.mpr nz)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentMatrix
