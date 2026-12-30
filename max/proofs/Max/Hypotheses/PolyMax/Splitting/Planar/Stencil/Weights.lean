import Max.Hypotheses.PolyMax.Splitting.Planar.Stencil.Signs
import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-! # A single finite stencil for all orders through K

Prescribe its moments at the origin by a square Vandermonde system.
The last sign is reserved for the correction at the original sites.
-/

namespace Max.Hypotheses.PolyMax.Stencil

set_option autoImplicit false
noncomputable section

variable {K : ℕ}

open Finset Germ

def base (K : ℕ) : ℝ := 2 ^ (K+1)

theorem one_lt_base (K : ℕ) : 1 < base K := one_lt_pow₀ (by norm_num) (by omega)

theorem base_pos (K : ℕ) : 0 < base K := zero_lt_one.trans (one_lt_base K)

def radius (K j : ℕ) : ℝ := base K ^ (2*j+1)

theorem radius_pos (K j : ℕ) : 0 < radius K j := pow_pos (base_pos K) _

theorem radius_strictMono (K : ℕ) : StrictMono (radius K) := by
  intro i j hij
  exact pow_lt_pow_right₀ (one_lt_base K) (by omega)

private theorem solve (σ : Signs K) :
    ∃ w : Fin (K+1) → ℝ, ∀ d ≤ K,
      ∑ j, w j * (j : ℝ)^d = sign σ d * base K ^ (2*d^2) := by
  let v (j : Fin (K+1)) := (j : ℝ)
  have inj : Function.Injective v :=
    fun _ _ eq => Fin.ext (Nat.cast_injective (R := ℝ) eq)
  have onto := Matrix.vecMul_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj)))
  obtain ⟨w,hw⟩ := onto fun j => sign σ j.val * base K ^ (2*j.val^2)
  exact ⟨w,fun d hd => congrFun hw ⟨d,Nat.lt_succ_of_le hd⟩⟩

def weight (σ : Signs K) := (solve σ).choose

theorem weighted (σ : Signs K) {d : ℕ} (hd : d ≤ K) :
    ∑ j, weight σ j * (j : ℝ)^d = sign σ d * base K ^ (2*d^2) :=
  (solve σ).choose_spec d hd

theorem total (σ : Signs K) : ∑ j, weight σ j = 1 := by
  simpa using weighted σ (Nat.zero_le K)

def term (σ : Signs K) (d r : ℕ) (X : ℝ) :=
  sign σ r * base K ^ (2*r^2) * X^(d-r)

theorem expansion (σ : Signs K) {d : ℕ} (hd : d ≤ K) (X : ℝ) :
    moment (weight σ) d X =
      ∑ r ∈ range (d+1), (d.choose r : ℝ) * term σ d r X := by
  unfold moment
  simp_rw [add_comm X,add_pow,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [term,← weighted σ ((Nat.le_of_lt_succ (mem_range.mp hr)).trans hd),
    sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

end
end Max.Hypotheses.PolyMax.Stencil
