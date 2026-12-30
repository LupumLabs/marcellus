import Max.Hypotheses.PolyMax.Annulus.Probe
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Gap
import Max.Hypotheses.PolyMax.Annulus.Dominant.Fixed

/-! # The geometric and charge scales of an active weak tail -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakTail

open Finset Metric Electrostatics WeakCore Conditioned.WeakSite
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {m n : ℕ} {M : ℝ} {T : Finset (Fin n)} {o i : Fin n} {q : Fin n → ℝ}

/-- Base used in the power gap. -/
def base (M : ℝ) : ℝ := (M^14000)^24

/-- Inverse field scale. The permitted weak strengths are at most
the leading magnitude times its inverse twenty-fourth power. -/
def depth (m : ℕ) (M : ℝ) : ℝ := (M^14000)^(17 + 128 * order m)

theorem base_ge (big : 8 ≤ M) : M ≤ base M :=
  (le_self_pow₀ (by linarith : 1 ≤ M) (show 14000 ≠ 0 by decide)).trans
    (le_self_pow₀ (one_le_pow₀ (by linarith)) (by decide))

theorem depth_ge (m : ℕ) (big : 8 ≤ M) : 8*M ≤ depth m M := by
  have one : 1 ≤ M := by linarith
  calc
    _ ≤ M*M := mul_le_mul_of_nonneg_right big (by linarith)
    _ = M^2 := (sq _).symm
    _ ≤ M^14000 := pow_le_pow_right₀ one (by decide)
    _ ≤ _ := le_self_pow₀ (one_le_pow₀ one) (by omega)

theorem depth_pos (m : ℕ) (big : 8 ≤ M) : 0 < depth m M :=
  lt_of_lt_of_le (by linarith) (depth_ge m big)

theorem depth_radius (m : ℕ) (big : 8 ≤ M) :
    1 / depth m M ≤ radius m (M^14000) := by
  have one : 1 ≤ M^14000 := one_le_pow₀ (by linarith)
  have pos := zero_lt_one.trans_le one
  unfold radius depth
  rw [pow_add,pow_mul (M^14000) 128]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by decide)) (by positivity))

theorem weak (gap : Gap q o T (base M)) (hi : i ∉ T) :
    (depth T.card M)^24 * |q i| ≤ |q o| := by
  rw [mul_comm,depth,← pow_mul,Nat.mul_comm,pow_mul]
  exact gap.tail i hi

theorem relax {A B : ℝ} (gap : Gap q o T B) (pos : 0 ≤ A) (le : A ≤ B) : Gap q o T A :=
  ⟨gap.anchor,gap.active,gap.peak,fun j hj =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos le _) (abs_nonneg _)).trans (gap.tail j hj)⟩

end
end Max.Hypotheses.PolyMax.Annulus.WeakTail
