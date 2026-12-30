import Max.Generated.StripSource
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic

/-! # Captured residual weight for a band of Legendre degrees

The difference of two squares fits in a word even when the larger square
itself needs 65 bits. The captured computation multiplies the factors.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

open Aeneas Aeneas.Std Result WP MaxStripSource.strip

set_option autoImplicit false

private theorem weight_fits {D m : ℕ} (lo : m ≤ D) (hi : D ≤ U32.max) :
    (D-m)*(D+m+2) ≤ U64.max := by
  have eq : (D-m)*(D+m+2) + (m+1)^2 = (D+1)^2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [Nat.add_sub_cancel_left]
    ring
  have bound := Nat.pow_le_pow_left (Nat.add_le_add_right hi 1) 2
  have pos : 0 < (m+1)^2 := by positivity
  have words : (U32.max+1)^2 = U64.max+1 := by scalar_tac
  omega

/-- Exact execution on every pair of 32-bit words, including an empty band. -/
theorem residual_weight_spec (D m : U32) :
    if m.val < D.val then
      ∃ w, spectral_residual_weight D m = ok (some w) ∧
        w.val = (D.val-m.val)*(D.val+m.val+2)
    else spectral_residual_weight D m = ok none := by
  simp only [spectral_residual_weight, ge_iff_le, UScalar.le_equiv]
  split
  next h =>
    rw [if_neg (by omega)]
    let x := core.convert.num.FromU64U32.from D
    let y := core.convert.num.FromU64U32.from m
    have vx : x.val = D.val := core.convert.num.FromU64U32.from_val_eq _
    have vy : y.val = m.val := core.convert.num.FromU64U32.from_val_eq _
    obtain ⟨a, sub, va, _⟩ := spec_imp_exists (U64.sub_spec (x := x) (y := y) (by omega))
    obtain ⟨b, add, vb⟩ := spec_imp_exists (U64.add_spec (x := x) (y := y) (by scalar_tac))
    obtain ⟨c, inc, vc⟩ := spec_imp_exists (U64.add_spec (x := b) (y := 2#u64) (by scalar_tac))
    have fits : a.val*c.val ≤ U64.max := by
      rw [va, vc, vb, vx, vy]
      exact weight_fits h.le (by scalar_tac)
    obtain ⟨w, mul, vw⟩ := spec_imp_exists (U64.mul_spec fits)
    refine ⟨w, ?_, ?_⟩
    · dsimp only [x, y] at sub add
      simp only [lift, bind_tc_ok, sub, add, inc, mul]
    · rw [vw, va, vc, vb, vx, vy]
      rfl
  next h => rw [if_pos (by omega)]

/-- The returned word is the sum of the harmonic dimensions over the band. -/
theorem residual_weight_sum {D m : U32} {w : U64}
    (run : spectral_residual_weight D m = ok (some w)) :
    m.val < D.val ∧
      (∑ d ∈ Finset.Ico (m.val+1) (D.val+1), (2*(d:ℝ)+1)) = (w.val:ℝ) := by
  have spec := residual_weight_spec D m
  split at spec
  next h =>
    obtain ⟨u, eq, value⟩ := spec
    obtain rfl := Option.some.inj (Result.ok.inj (eq.symm.trans run))
    refine ⟨h, ?_⟩
    have row (d : ℕ) : 2*(d:ℝ)+1 = (↑(d+1:ℕ):ℝ)^2 - (d:ℝ)^2 := by push_cast; ring
    simp_rw [row]
    rw [Finset.sum_Ico_sub (fun d : ℕ => (d:ℝ)^2) (by omega), value, Nat.cast_mul,
      Nat.cast_sub h.le]
    push_cast
    ring
  next => rw [spec] at run; cases Result.ok.inj run

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
