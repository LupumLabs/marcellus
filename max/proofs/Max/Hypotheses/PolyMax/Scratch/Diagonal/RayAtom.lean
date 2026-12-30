import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAdjugate

/-! # A source decomposition of the exact directional Jacobian

Transfer both derivative columns onto the field, then expand the
cofactor as a linear combination of radial directions. This is an
identity off the poles. The angular formula specializes to critical
positions with positive first field coordinate. Neither formula needs
a nonzero sum of signed inverse cubes. The coefficients
can be large, particularly near cancellations of the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAtom

open Electrostatics RayVolume RayAdjugate RaySurface RayAtlas RayIntegral Finset
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {a : Plane} {f : Plane → Space}

def total (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) := ∑ i, weight p q x i

def mix (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  total p q x • field p q x + fderiv ℝ (field p q) x (field p q x)

def factor (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :=
  q i * (total p q x ^ 2 - energy (fderiv ℝ (field p q) x) -
    3 * ⟪x - p i,mix p q x⟫ / dist x (p i)^2)

def coeff (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) :=
  factor p q x i / (field p q x 0)^3

theorem derivative (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) :
    fderiv ℝ (field p q) x v = total p q x • v -
      ∑ i, (3 * q i / dist x (p i)^5 * ⟪x-p i,v⟫) • (x-p i) := by
  rw [fderiv_field off,jacobian_apply,sum_sub_distrib,total,sum_smul]
  rfl

theorem expand (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    action (fderiv ℝ (field p q) x) (field p q x) =
      ∑ i, (factor p q x i / dist x (p i)^3) • (x-p i) := by
  let S := total p q x
  let J := fderiv ℝ (field p q) x
  let F := field p q x
  have eq : action J F = J (mix p q x) - S • J F - energy J • F := by
    rw [mix,map_add,map_smul]
    unfold action
    change _ = S • J F + J (J F) - S • J F - energy J • F
    rw [add_sub_cancel_left]
  rw [eq,derivative off q (mix p q x)]
  have lin : S • mix p q x = S^2 • F + S • J F := by
    rw [mix,smul_add,smul_smul,sq]
  rw [show total p q x • mix p q x = _ from lin,add_sub_right_comm,
    add_sub_cancel_right,sub_right_comm,← sub_smul]
  unfold F
  rw [field,Finset.smul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [smul_smul,← sub_smul]
  congr 1
  have ne := dist_ne_zero.mpr (off i)
  change (total p q x ^ 2 - energy J) * weight p q x i - _ = _
  rw [weight,factor]
  unfold J
  field_simp

theorem exact (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) :
    let J := fderiv ℝ (field p q) x
    triple (field p q x) (J v) (J w) =
      ∑ i, factor p q x i * (triple (x-p i) v w / dist x (p i)^3) := by
  dsimp only
  rw [transfer (trace_fderiv_field off q),expand off]
  change normal v w (∑ i, _ • (x-p i)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  change _ * triple _ _ _ = _
  ring

theorem angular (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a) :
    let D := fderiv ℝ f a
    (fderiv ℝ (bearing p q ∘ f) a).det =
      ∑ i, coeff p q (f a) i *
        (triple (f a-p i) (D fst) (D snd) / dist (f a) (p i)^3) := by
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 3 h.2.ne')
  rw [← directional h hf,exact h.1.1,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 3 h.2.ne')]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAtom
