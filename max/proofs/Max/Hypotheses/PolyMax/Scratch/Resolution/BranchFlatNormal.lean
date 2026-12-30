import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatField

/-! # The dimensionless quadratic model at a flat equilibrium

At a centre x put g = gap and S = unsigned slope. Take R = g / 2^(d+18)
and assume the derivative is flat at 2(d+18) bits. Then the rescaled
field g F(x+R w)/(S R²) is within 65542 / 2^(d+18) of the normalized
quadratic, in the signed-moment operator norm on any finite unit box.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatNormal

open Electrostatics Conditioned SplitScale BranchSpectrum
open BranchFlatMoment BranchFlatCost BranchFlatField

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {n d : ℕ} [NeZero n]
variable {x : Space} {p : Fin n → Space} {q : Fin n → ℝ}

/-- Physical Taylor coefficient rescaled by the local pole gap and unsigned slope. -/
def leading (p : Fin n → Space) (q : Fin n → ℝ) (x w : Space) :=
  (gap p x / slope p q x) • term p q x w

/-- Normalizing factor of field values in a single chart. -/
def factor (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (d : ℕ) :=
  gap p x / (slope p q x * reach p x d ^ 2)

/-- Required accuracy in the full spatial derivative. -/
def level (d : ℕ) := 2*(d+18)

theorem radius (p : Fin n → Space) (x : Space) (d : ℕ) :
    reach p x d = gap p x / (2:ℝ)^(d+18) := by
  rw [reach,pow_add,mul_comm ((2:ℝ)^d)]
  norm_num

theorem narrow (off : ∀ i, x ≠ p i) (d : ℕ) : 32 * reach p x d ≤ gap p x := by
  rw [radius,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm 32]
  apply mul_le_mul_of_nonneg_left _ (gap_pos off).le
  exact (by norm_num : (32:ℝ) ≤ 2^18).trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem positive (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (d : ℕ) :
    0 < factor p q x d :=
  div_pos (gap_pos off) (mul_pos (slope_pos live off) (pow_pos (reach_pos off d) _))

private theorem price (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (d : ℕ) :
    |factor p q x d| * (65536 * reach p x d ^ 3 / gap p x ^ 2 * slope p q x +
      |reach p x d| * (6*slope p q x / (2:ℝ)^level d)) =
    65542 / (2:ℝ)^(d+18) := by
  have gp := gap_pos off
  have sp := slope_pos live off
  rw [abs_of_pos (positive live off d),abs_of_pos (reach_pos off d),factor,radius,
    level,mul_comm 2 (d+18),pow_mul]
  field_simp
  ring

theorem comparison (box : UnitBox v) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (level d)) (j : Fin 3) :
    Cost v (fun i => factor p q x d * field p q (x + reach p x d • v i) j -
      leading p q x (v i) j) (65542 / (2:ℝ)^(d+18)) := by
  have rp := reach_pos root.1 d
  have e := expansion box root.1 rp (narrow root.1 d) q j
  have a := (linear_cost v flat j).scale (reach p x d)
  refine (((e.add a).scale (factor p q x d)).mono (price live root.1 d).le).congr ?_
  intro i
  rw [root.2,PiLp.zero_apply,sub_zero,leading,PiLp.smul_apply,smul_eq_mul]
  unfold factor
  have sp := slope_pos live root.1
  field_simp
  ring

theorem zeros (box : UnitBox v) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (flat : Flat p q x (level d)) (all : ∀ i, field p q (x + reach p x d • v i) = 0)
    (j : Fin 3) :
    Cost v (fun i => leading p q x (v i) j) (65542 / (2:ℝ)^(d+18)) := by
  refine (comparison box live root flat j).neg.congr ?_
  intro i
  rw [all,PiLp.zero_apply,mul_zero,zero_sub,neg_neg]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatNormal
