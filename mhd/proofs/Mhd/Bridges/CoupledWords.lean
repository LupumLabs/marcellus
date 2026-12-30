import Mhd.Bridges.CoupledQuantize
import Mhd.Bridges.CoupledBinder
import Mhd.Restart.Dyadic

/-! Binary64 source words to the signed count and exact quantization error. -/

namespace Mhd.CoupledRounding

open Aeneas Aeneas.Std Result
open Mhd.Generated.CoupledPairing (quantize)
open Mhd.Generated.Dyadic (split_bits)
open Mhd.Generated.Checkpoint (finite)
open Mhd.HallCtExactBalanceScalar (binary64Value)

set_option autoImplicit false

theorem source {w : U64} {m : I64} {s : U32} (valid : finite w = ok true)
    (run : split_bits w = ok (m,s)) :
    Split m s ∧ binary64Value w = (count m s : ℝ) * (2 : ℝ)^(-1074 : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨upper, exponent, hidden⟩ := Mhd.Checkpoint.split_bounds valid run
    exact ⟨upper, exponent, hidden⟩
  · rw [Mhd.Checkpoint.value_in_units, ← (Mhd.Checkpoint.split_value run).1, count]

def Domain (x u : ℝ) := -65537*u ≤ 2*x ∧ 2*x < 65535*u

def Rounded (x u : ℝ) (out : Option (I16 × U64 × U32)) : Prop :=
  match out with
  | none => ¬Domain x u
  | some (q,r,s) =>
    Domain x u ∧ r.val < 2^53 ∧ s.val ≤ 2045 ∧
    |x - (q.val : ℝ) * u| = (r.val : ℝ) * (2 : ℝ)^((s.val : ℤ) - 1074) ∧
    (|x - (q.val : ℝ) * u| = u / 2 → q.val % 2 = 0) ∧
    ∀ z : ℤ, |x - (q.val : ℝ) * u| ≤ |x - z * u|

private theorem domain_iff (n d : ℤ) (v : ℝ) (hv : 0 < v) :
    Domain (n*v) (d*v) ↔ InRange n d := by
  unfold Domain InRange
  simp only [← mul_assoc, mul_le_mul_iff_left₀ hv, mul_lt_mul_iff_left₀ hv]
  norm_cast

private theorem sound {n d : ℤ} {out : Option (I16 × U64 × U32)}
    (correct : Correct n d out) (pos : 0 < (d : ℝ) * (2 : ℝ)^(-1074 : ℤ)) :
    Rounded ((n : ℝ) * (2 : ℝ)^(-1074 : ℤ)) ((d : ℝ) * (2 : ℝ)^(-1074 : ℤ)) out := by
  let v := (2 : ℝ)^(-1074 : ℤ)
  have hv : 0 < v := zpow_pos (by norm_num) _
  cases out with
  | none => exact mt (domain_iff n d v hv).mp correct
  | some row =>
    obtain ⟨q,r,s⟩ := row
    obtain ⟨inside, width, exponent, cell⟩ := correct
    let e := (r.val : ℤ) * 2^s.val
    let delta := |(n : ℝ) * v - (q.val : ℝ) * (d * v)|
    have scaled : delta = (e : ℝ) * v := by
      unfold delta
      rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_pos hv, ← Int.cast_mul, ← Int.cast_sub,
        ← Int.cast_abs, ← cell.error]
    have le : delta ≤ (d : ℝ)*v / 2 := by
      rw [scaled, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm _ (2:ℝ), ← mul_assoc,
        mul_le_mul_iff_left₀ hv]
      exact_mod_cast cell.bound
    have tie : delta = (d : ℝ)*v / 2 → q.val % 2 = 0 := by
      rw [scaled, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm _ (2:ℝ), ← mul_assoc]
      intro he
      apply cell.tie
      exact_mod_cast mul_right_cancel₀ hv.ne' he
    refine ⟨(domain_iff n d v hv).mpr inside, width, exponent, ?_, tie, fun z => ?_⟩
    · change delta = _
      rw [scaled, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      simp only [v, e, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, mul_assoc]
    · apply Mhd.CoupledBinder.nearest q.val z _ _ pos
      apply (Mhd.CoupledBinder.keep_iff ..).mpr
      exact le.eq_or_lt.elim (fun eq => Or.inr ⟨eq, tie eq⟩) Or.inl

/-- The integer kernel has the exact nearest-even count and dyadic error.
    The caller separately requires finite floating reconstruction. -/
theorem from_words {x u : U64}
    (fx : finite x = ok true) (fu : finite u = ok true) (hu : 0 < binary64Value u) :
    ∃ out, (do
      let (m,s) ← split_bits x
      let (a,t) ← split_bits u
      quantize m s a t) = ok out ∧ Rounded (binary64Value x) (binary64Value u) out := by
  obtain ⟨m, s, sx, _, _⟩ := Mhd.Checkpoint.split_spec x
  obtain ⟨a, t, su, _, _⟩ := Mhd.Checkpoint.split_spec u
  simp only [sx, su, bind_tc_ok]
  obtain ⟨mx, vx⟩ := source fx sx
  obtain ⟨mu, vu⟩ := source fu su
  rw [vx, vu]
  rw [vu] at hu
  have pos : 0 < a.val := by
    by_contra bad
    have hn : count a t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp bad) (by positivity)
    exact hu.not_ge (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn)
      (zpow_pos (by norm_num) _).le)
  obtain ⟨out, run, correct⟩ := quantize_spec mx mu pos
  exact ⟨out, run, sound correct hu⟩

end Mhd.CoupledRounding
