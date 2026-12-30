import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionForce

/-! # Cancellation and loss of the entire derivative at inner scales

Off the distance bands, the inner net monopole tracks both singular
extremes of the physical Jacobian up to the exterior grade and a small
multiple of the unsigned inner charge. If the exterior contribution
is also small, failure of directional gain forces full collapse.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMass

open Electrostatics Resolution.SplitScale RaySplit RayDipoleInside RayPruneSectionForce
open RayCrossover Finset

set_option autoImplicit false
noncomputable section

variable {n M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Finset (Fin n)}
  {x c : Space} {e : ℝ}

theorem algebra {A B D N J S : ℝ} (near : B ≤ A) (total : S ≤ A+B) (cap : A ≤ 65536*S)
    (low : 2^(M+33)*B ≤ A) (spread : 2^(M+33)*D ≤ 16*A)
    (small : N ≤ 24*D+B+S/2^(M+3)) (upper : J ≤ 4*N+24*D+B) :
    2^M*N ≤ A ∧ 2^M*J ≤ S := by
  have pow : 0 ≤ (2:ℝ)^M := by positivity
  have nz : 0 < (2:ℝ)^(M+3) := by positivity
  rw [pow_add] at low spread
  have rem := (le_div_iff₀ nz).mp
    (show N-(24*D+B) ≤ S/2^(M+3) by linarith only [small])
  rw [pow_add] at rem
  constructor
  · linarith only [cap,total,near,low,spread,rem]
  linarith only [cap,total,near,low,spread,rem,mul_le_mul_of_nonneg_left upper pow]

theorem spread (h : Layout p x c s) (q : Fin n → ℝ)
    (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e) :
    moment p q c s / dist x c^3 ≤ 16 * e * (load q s / dist x c^2) := by
  rw [moment,load,sum_div,sum_div,mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have d := RayEuler.near_rate h.pos dist_nonneg (h.near j hj) (all j)
  have rp := h.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left d (abs_nonneg (q j))]

theorem collapse (h : Layout p x c s) (bad : ¬ Gain p q x (M+3))
    (all : ∀ j, 2^(M+33) * tail (dist x c) (dist c (p j)) ≤ 1)
    (low : 2^(M+33) * (dist x c * grade p q c s) ≤ load q s / dist x c^2) :
    2^M * |net q s| ≤ load q s ∧ Resolution.BranchSpectrum.Flat p q x M := by
  have rp := h.pos
  have pp : (1:ℝ) ≤ 2^(M+33) := one_le_pow₀ (by norm_num)
  have near := (le_mul_of_one_le_left (mul_nonneg rp.le (grade_nonneg ..)) pp).trans low
  have small := spread h q (fun j => (le_div_iff₀' (by positivity)).mpr (all j))
  have paid : 2^(M+33) * (moment p q c s / dist x c^3) ≤ 16*(load q s / dist x c^2) :=
    (mul_le_mul_of_nonneg_left small (by positivity :
      (0:ℝ) ≤ 2^(M+33))).trans_eq (by field_simp)
  obtain ⟨a,b⟩ := algebra near (total h q) (RaySplit.inner h q).2 low paid
    (cancel h bad) (RayPruneSectionForce.norm h q)
  rw [← mul_div_assoc] at a
  rw [mul_left_comm] at b
  have le := (mul_le_mul_iff_right₀ rp).mp b
  refine ⟨(div_le_div_iff_of_pos_right (pow_pos rp 2)).mp a,?_⟩
  exact le.trans (by have nn : 0 ≤ Conditioned.slope p q x := le_trans (by positivity) le
                     linarith only [nn])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMass
