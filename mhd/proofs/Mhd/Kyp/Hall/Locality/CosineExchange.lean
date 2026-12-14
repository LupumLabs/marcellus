import Mhd.Certificates.Polynomial.ExteriorEnvelope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact scalar threshold on the nonconstant cosine grid

For a parity cycle of length m, test the floor(m/2) distinct nonconstant
cosines. This is a statement about the finite scalar minimax problem alone.
-/

namespace Mhd.Kyp.Hall.Locality.CosineExchange
noncomputable section

open Finset Real
open Mhd.Certificates.Polynomial.SignedMoments
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

variable {m d : ℕ}

def angle (m : ℕ) (i : Fin (m / 2)) : ℝ :=
  2 * π * (i.val + 1) / m

def node (m : ℕ) (i : Fin (m / 2)) : ℝ := cos (angle m i)

theorem angle_mem (i : Fin (m / 2)) : 0 < angle m i ∧ angle m i ≤ π := by
  have hi := i.isLt
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  constructor
  · unfold angle
    positivity
  rw [angle, div_le_iff₀ hm]
  have h : (2 : ℝ) * (i.val + 1) ≤ m := by
    exact_mod_cast (show 2 * (i.val + 1) ≤ m by omega)
  linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]

theorem node_lt_one (i : Fin (m / 2)) : node m i < 1 := by
  simpa only [node, cos_zero] using
    cos_lt_cos_of_nonneg_of_le_pi le_rfl (angle_mem i).2 (angle_mem i).1

theorem node_strict (m : ℕ) : StrictAnti (node m) := by
  intro i j hij
  refine cos_lt_cos_of_nonneg_of_le_pi (angle_mem i).1.le (angle_mem j).2 ?_
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply div_lt_div_of_pos_right _ hm
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact add_lt_add_left (Nat.cast_lt.mpr hij) _

theorem node_injective (m : ℕ) : Function.Injective (node m) := (node_strict m).injective

/-- The scalar grid test at 1/6 is equivalent to strict mass above six
on every d+1 subset. This includes d at or above the sample count. -/
theorem strict_sixth_iff (m d : ℕ) :
    (∃ a : Coeff d, value a 1 = 1 ∧ ∀ i, |value a (node m i)| < 1 / 6) ↔
      ∀ s : Finset (Fin (m / 2)), s.card = d + 1 →
        6 < ∑ i ∈ s, |∏ j ∈ s.erase i, (1 - node m j) / (node m i - node m j)| := by
  rw [strict_iff (node_injective m) (fun i => (node_lt_one i).ne) (by norm_num)]
  simp_rw [mass_rule_product, ← mul_div_assoc, mul_one, lt_div_iff₀ (by norm_num : (0 : ℝ) < 6),
    one_mul]

/-- Below the sample count a single support gives the
complete normalized minimax threshold and an explicit witness. -/
theorem cosine_optimum (hd : d < m / 2) :
    ∃ s : Finset (Fin (m / 2)), s.card = d + 1 ∧
      Moments d (node m) (rule (node m) s) ∧
      Primal (node m) (normalized (node m) (fun _ => 1) s d) (mass (rule (node m) s))⁻¹ ∧
      ∀ η, (∃ a : Coeff d, Primal (node m) a η) ↔ (mass (rule (node m) s))⁻¹ ≤ η := by
  obtain ⟨s, hs, hr, _, hp, _, ho⟩ := synthesize (node_injective m)
    (fun i => (node_lt_one i).ne) (d := d) (by simpa using hd)
  exact ⟨s, hs, hr, hp, ho⟩

open _root_.Polynomial

/-- One polynomial simultaneously controls every exterior derivative
of every degree-d candidate, allowing frequency-dependent tolerances. -/
theorem cosine_derivative_envelope (hd : d < m / 2) {c : Fin (m / 2) → ℝ}
    (hc : ∀ i, 0 ≤ c i) :
    ∃ p : ℝ[X], p.degree < ↑(d + 1) ∧ (∀ i, |p.eval (node m i)| ≤ c i) ∧
      ∀ z : ℝ, 1 ≤ z → ∀ (n : ℕ) (q : ℝ[X]), q.degree < ↑(d + 1) →
        (∀ i, |q.eval (node m i)| ≤ c i) →
        |(derivative^[n] q).eval z| ≤ (derivative^[n] p).eval z := by
  obtain ⟨_, _, hp, hf, _, he⟩ := simultaneous_extremizer (node_injective m)
    node_lt_one hc (d := d) (by simpa using hd)
  exact ⟨_, hp, hf, fun z hz => he z (fun i => (node_lt_one i).le.trans hz)⟩

end
end Mhd.Kyp.Hall.Locality.CosineExchange
