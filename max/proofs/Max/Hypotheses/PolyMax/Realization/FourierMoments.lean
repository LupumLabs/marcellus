import Max.Hypotheses.PolyMax.Realization.Circle
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Fourier moments of finite samples on a coordinate circle

Real weights give the negative frequencies by conjugation. Multiplication
by a height shifts a frequency by one in either direction. Thus equality
of the first D frequencies and total mass suffices for all height powers
through degree D, even with repeated points.
-/

namespace Max.Hypotheses.PolyMax.Realization.Modes

open Complex Finset
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {i j : Fin 3}

/-- Place a complex number in a real coordinate plane. -/
def polar (i j : Fin 3) (z : ℂ) : Space :=
  EuclideanSpace.single i z.re + EuclideanSpace.single j z.im

theorem coord_polar (ne : i ≠ j) (z : ℂ) : coord i j (polar i j z) = z := by
  simp [coord, polar, ne, Ne.symm ne, mul_comm I]

theorem polar_plane (i j : Fin 3) (z : ℂ) : OnPlane i j (polar i j z) := by
  intro a hi hj
  simp [polar, hi, hj]

theorem norm_polar (ne : i ≠ j) (z : ℂ) : ‖polar i j z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [polar, inner_add_right]
  simp [EuclideanSpace.inner_single_right, ne, Ne.symm ne]

theorem polar_unit (ne : i ≠ j) {z : ℂ} (hz : ‖z‖ = 1) : ‖polar i j z‖ = 1 :=
  (norm_polar ne z).trans hz

def polarCLM (i j : Fin 3) : ℂ →L[ℝ] Space :=
  reCLM.smulRight (EuclideanSpace.single i (1 : ℝ)) +
  imCLM.smulRight (EuclideanSpace.single j (1 : ℝ))

theorem polarCLM_apply (i j : Fin 3) (z : ℂ) : polarCLM i j z = polar i j z := by
  ext a
  simp [polarCLM, polar]

theorem contDiff_polar {n : WithTop ℕ∞} (i j : Fin 3) : ContDiff ℝ n (polar i j) := by
  rw [← funext (polarCLM_apply i j)]
  exact (polarCLM i j).contDiff

private theorem cancel {z : ℂ} (hz : z * conj z = 1) (r s : ℕ) :
    z ^ r * conj z ^ s = if s ≤ r then z ^ (r-s) else conj z ^ (s-r) := by
  split
  · rename_i h
    calc
      _ = z ^ (r-s) * (z * conj z) ^ s := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ = _ := by simp [hz]
  · rename_i h
    calc
      _ = (z * conj z) ^ r * conj z ^ (s-r) := by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_not_ge h)]
      _ = _ := by simp [hz]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def mixed (i j : Fin 3) (p : ι → Space) (w : ι → ℝ) (x : Space) (k r s : ℕ) : ℂ :=
  ∑ l, w l * (coord i j (p l) ^ r * conj (coord i j (p l)) ^ s) * (2 * (⟪x,p l⟫ : ℂ)) ^ k

private theorem shift (ne : i ≠ j) {p : ι → Space} (plane : ∀ l, OnPlane i j (p l))
    (w : ι → ℝ) (x : Space) (k r s : ℕ) :
    mixed i j p w x (k+1) r s = coord i j x * mixed i j p w x k r (s+1) +
      conj (coord i j x) * mixed i j p w x k (r+1) s := by
  unfold mixed
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_succ _ k, coord_inner ne (plane l), pow_succ _ s, pow_succ _ r]
  ring

/-- Equal complex moments from frequency zero through D imply equal
directional moments through D, for arbitrary real-weighted samples. -/
theorem moments_of_fourier {D : ℕ} {p : ι → Space} {q : κ → Space} {w : ι → ℝ} {v : κ → ℝ}
    (ne : i ≠ j) (up : ∀ l, ‖p l‖ = 1) (pp : ∀ l, OnPlane i j (p l))
    (uq : ∀ l, ‖q l‖ = 1) (pq : ∀ l, OnPlane i j (q l))
    (moments : ∀ n ≤ D, ∑ l, (w l : ℂ) * coord i j (p l) ^ n =
      ∑ l, (v l : ℂ) * coord i j (q l) ^ n)
    (x : Space) (k : ℕ) (hk : k ≤ D) :
    ∑ l, w l * ⟪x,p l⟫ ^ k = ∑ l, v l * ⟪x,q l⟫ ^ k := by
  have eq (n r s : ℕ) (h : n+r+s ≤ D) : mixed i j p w x n r s = mixed i j q v x n r s := by
    induction n generalizing r s with
    | zero =>
      simp only [mixed, pow_zero, mul_one,
        fun l => cancel (coord_mul_conj ne (pp l) (up l)) r s,
        fun l => cancel (coord_mul_conj ne (pq l) (uq l)) r s]
      by_cases le : s ≤ r
      · simpa only [if_pos le] using moments (r-s) (by omega)
      · simpa only [if_neg le, map_sum, map_mul, map_pow, conj_ofReal] using
          congrArg (conj : ℂ → ℂ) (moments (s-r) (by omega))
    | succ n ih =>
      rw [shift ne pp, shift ne pq, ih r (s+1) (by omega), ih (r+1) s (by omega)]
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (pow_ne_zero k (two_ne_zero : (2:ℂ) ≠ 0))
  simpa only [mixed, pow_zero, one_mul, mul_one, mul_pow, ofReal_sum, ofReal_mul, ofReal_pow,
    Finset.mul_sum, mul_left_comm] using eq k 0 0 (by omega)

end
end Max.Hypotheses.PolyMax.Realization.Modes
