import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMean
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveAxial
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRecurrence

/-! # Power sums of actual axial field coefficients

The potential and the axial field are differentiated on the same line.
The factor k+1 in the kth field coefficient is the difference between
their two Taylor normalizations. This permits one characteristic root
per site in place of a confluent sequence for each field component.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePower

open Electrostatics SplitScale NormedSpace HeightAdaptiveExtract HeightAdaptiveAxial
open HeightAdaptiveDerivative Finset Doubling Complex
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {t ρ : ℝ}

def direction (p : Fin n → Space) (x : Space) (i : Fin n) := normalize (x-p i)

def weight (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (t : ℝ) (k : ℕ) (i : Fin n) :=
  q i / dist x (p i)^2 * (t / dist x (p i))^k

/-- Field Taylor coefficient on the line s ↦ x + s·t·e. -/
def coefficient (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (t : ℝ)
    (k : ℕ) (e : Space) :=
  t^k / (k.factorial:ℝ) * iteratedDeriv k (curve p q x e) 0

def power (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (t : ℝ)
    (z : NullDirection) (k : ℕ) :=
  moment (direction p x) (weight p q x t k) (k+1) z

theorem unit (off : ∀ i, x ≠ p i) (i : Fin n) : ‖direction p x i‖ = 1 :=
  norm_normalize (sub_ne_zero.mpr (off i))

theorem angular (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (q : Fin n → ℝ) (t : ℝ) (k : ℕ) :
    coefficient p q x t k e =
      -((k:ℝ)+1) * radial (direction p x) (weight p q x t k) (k+1) e := by
  rw [coefficient,formula (t := 0) (by simpa only [zero_smul,add_zero] using off) one,
    series,radial,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (off i))
  have nz : (k.factorial:ℝ) ≠ 0 := by positivity
  simp only [term,zero_smul,add_zero,direction,weight,dist_eq_norm,
    NormedSpace.normalize,real_inner_smul_left,inv_mul_eq_div,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,div_pow,pow_succ]
  field_simp

theorem magnitude (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (q : Fin n → ℝ) (t : ℝ) (k : ℕ) :
    |coefficient p q x t k e| =
      (↑(k+1:ℕ):ℝ) * |radial (direction p x) (weight p q x t k) (k+1) e| := by
  rw [angular off one,Nat.cast_succ,abs_mul,abs_neg,abs_of_pos (by positivity)]

theorem recurrence (off : ∀ i, x ≠ p i) (tp : 0 ≤ t)
    (far : ∀ i, t ≤ ρ * dist x (p i)) (q : Fin n → ℝ) {z : NullDirection} (hz : ‖z.u‖ = 1) :
    Recurrence ρ n (power p q x t z) := by
  let u := direction p x
  let a (i : Fin n) := ((q i / dist x (p i)^2:ℝ):ℂ) * (-z.coord (u i))
  let b (i : Fin n) := ((t / dist x (p i):ℝ):ℂ) * (-z.coord (u i))
  have bound (i : Fin n) : ‖b i‖ ≤ ρ := by
    have h := z.coord_norm_le hz (u i)
    rw [show ‖u i‖ = 1 from unit off i] at h
    rw [show b i = _ from rfl,norm_mul,norm_real,Real.norm_of_nonneg
      (div_nonneg tp dist_nonneg),norm_neg]
    exact mul_le_of_le_one_right (div_nonneg tp dist_nonneg) h |>.trans
      ((div_le_iff₀ (dist_pos.mpr (off i))).mpr (far i))
  have eq : power p q x t z = fun k => ∑ i, a i * b i^k := by
    funext k
    rw [power,moment]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,b,u,weight,ofReal_mul,ofReal_pow,mul_pow,pow_succ]
    ring
  rw [eq]
  simpa only [Fintype.card_fin] using Recurrence.power_sum a bound

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePower
