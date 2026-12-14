import Mhd.Bridges.HallLayer.DensityFrame
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The full mean-zero chain in mass-normalized coordinates. -/

noncomputable section

namespace Mhd.LayerCertificate.Moments

open Finset

/-- Coordinates store √ε times the physical density. -/
def zeroMean (N : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  (∑ i : Fin N, EuclideanSpace.projₗ (𝕜 := ℂ) i).ker

variable {N : ℕ} {ε : ℝ}

private theorem mem_iff (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ zeroMean N ↔ ∑ i : Fin N, x i = 0 := by
  rw [zeroMean, LinearMap.mem_ker, LinearMap.sum_apply]
  rfl

private def read (N : ℕ) (ε : ℝ) (i : ℕ) : zeroMean N →ₗ[ℂ] ℂ :=
  if hi : i < N then (√ε : ℂ)⁻¹ • ((EuclideanSpace.projₗ ⟨i, hi⟩).comp (zeroMean N).subtype)
  else 0

private theorem read_fin (z : zeroMean N) (ε : ℝ) (i : Fin N) :
    read N ε i.val z = (√ε : ℂ)⁻¹ * z.val i := by
  rw [read, dif_pos i.isLt]
  rfl

def massFrame (N : ℕ) (hε : 0 < ε) : DensityFrame N ε (zeroMean N) where
  density := read N ε
  zero z := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [read_fin, ← mul_sum, (mem_iff _).mp z.property, mul_zero]
  mass z := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [read_fin, norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg ε),
      mul_pow, ← mul_sum, inv_pow, Real.sq_sqrt hε.le, ← mul_assoc, mul_inv_cancel₀ hε.ne',
      one_mul, ← EuclideanSpace.norm_sq_eq]
    rfl

open scoped ComplexConjugate in
theorem mass_inner (width : 0 < ε) (v z : zeroMean N) :
    inner ℂ v z = ∑ i : Fin N, (ε : ℂ) * conj ((massFrame N width).density i.val v) *
      (massFrame N width).density i.val z := by
  change inner ℂ v.val z.val = _
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show (massFrame N width).density i.val v = _ from read_fin v ε i,
      show (massFrame N width).density i.val z = _ from read_fin z ε i]
  change z.val i * conj (v.val i) = _
  rw [map_mul, map_inv₀, Complex.conj_ofReal]
  have hp : (√ε : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr width).ne'
  have he : (↑(√ε) : ℂ) ^ 2 = ε := by exact_mod_cast Real.sq_sqrt width.le
  field_simp
  rw [he]

/-- Every physical zero-mean density is represented, including on the odd double cover. -/
theorem massFrame_surjective (hε : 0 < ε) (f : Fin N → ℂ) (hf : ∑ i, f i = 0) :
    ∃ z : zeroMean N, ∀ i : Fin N, (massFrame N hε).density i.val z = f i := by
  let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i ↦ (√ε : ℂ) * f i
  have mem : x ∈ zeroMean N := by
    rw [mem_iff]
    change ∑ i, (√ε : ℂ) * f i = 0
    rw [← mul_sum, hf, mul_zero]
  refine ⟨⟨x, mem⟩, fun i ↦ ?_⟩
  change read N ε i.val _ = _
  rw [read_fin]
  exact inv_mul_cancel_left₀ (by exact_mod_cast (Real.sqrt_pos.mpr hε).ne') (f i)

end Mhd.LayerCertificate.Moments
