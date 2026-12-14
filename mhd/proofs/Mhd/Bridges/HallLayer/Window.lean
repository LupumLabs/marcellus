import Mhd.Generated.HallPrimitive
import Mhd.Hall.Layer.Chain
import Mathlib.Algebra.Ring.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact phase reduction for a two-cell link of the centered Hall stencil. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallPrimitive.enclosure
open Mhd.HallLayer

/-- Index of the left node of a link named by its center. -/
def left (n j : ℕ) := if j = 0 then n - 1 else j - 1

/-- Reduce the grid offset first. The phase may move the start past the seam. -/
def startTick (n c m phase j : ℕ) := (left n j * m % n) * c + phase

private theorem left_spec (n j : U32) (hn : 3 ≤ n.val) (hj : j.val < n.val) :
    ∃ l : U32, (if j = 0#u32 then n - 1#u32 else j - 1#u32) = ok l ∧
      l.val = left n.val j.val ∧ l.val < n.val := by
  simp only [UScalar.eq_equiv, show (0#u32).val = 0 by rfl, left]
  split
  · obtain ⟨l, hl, vl, _⟩ := spec_imp_exists
      (U32.sub_spec (x := n) (y := 1#u32) (by change 1 ≤ n.val; omega))
    change l.val = n.val - 1 at vl
    exact ⟨l, hl, vl, by omega⟩
  · obtain ⟨l, hl, vl, _⟩ := spec_imp_exists
      (U32.sub_spec (x := j) (y := 1#u32) (by change 1 ≤ j.val; omega))
    change l.val = j.val - 1 at vl
    exact ⟨l, hl, vl, by omega⟩

/-- All captured operations succeed. The right endpoint fits the primitive
evaluator even for a link crossing many periods. -/
theorem window_spec (n : U32) (bins : U16) (periods : U32) (phase : U64) (center : U32)
    (hn : 3 ≤ n.val) (hc : 0 < bins.val) (hm : 0 < periods.val)
    (hp : phase.val < n.val * bins.val) (hj : center.val < n.val) :
    ∃ w, window n bins periods phase center = ok w ∧
      w.start.val = startTick n.val bins.val periods.val phase.val center.val ∧
      w.length.val = 2 * periods.val * bins.val ∧ 0 < w.length.val ∧
      w.start.val + w.length.val < 2 ^ 51 := by
  have hn32 : n.val < 2 ^ 32 := n.hmax
  have hc16 : bins.val < 2 ^ 16 := bins.hmax
  have hm32 : periods.val < 2 ^ 32 := periods.hmax
  have hnc := Nat.mul_lt_mul_of_lt_of_lt hn32 hc16
  have hmc := Nat.mul_lt_mul_of_lt_of_lt hm32 hc16
  obtain ⟨l, hl, vl, lt⟩ := left_spec n center hn hj
  have prod := Nat.mul_lt_mul_of_lt_of_lt (lt.trans hn32) hm32
  obtain ⟨p, ep, vp⟩ := spec_imp_exists
    (U64.mul_spec (x := UScalar.cast .U64 l) (y := UScalar.cast .U64 periods)
      (by rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq, U64.max_eq]; omega))
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq, vl] at vp
  obtain ⟨r, er, vr⟩ := spec_imp_exists
    (U64.rem_spec p (y := UScalar.cast .U64 n) (by rw [U32.cast_U64_val_eq]; omega))
  rw [U32.cast_U64_val_eq, vp] at vr
  have hr : r.val < n.val := by rw [vr]; exact Nat.mod_lt _ (by omega)
  have hrc := Nat.mul_lt_mul_of_pos_right hr hc
  obtain ⟨b, eb, vb⟩ := spec_imp_exists (U64.mul_spec (x := r) (y := UScalar.cast .U64 bins)
    (by rw [U16.cast_U64_val_eq, U64.max_eq]; omega))
  rw [U16.cast_U64_val_eq] at vb
  obtain ⟨s, es, vs⟩ := spec_imp_exists (U64.add_spec (x := b) (y := phase)
    (by rw [U64.max_eq]; omega))
  obtain ⟨d, ed, vd⟩ := spec_imp_exists
    (U64.mul_spec (x := 2#u64) (y := UScalar.cast .U64 periods)
      (by rw [U32.cast_U64_val_eq, U64.max_eq, show (2#u64).val = 2 by rfl]; omega))
  rw [U32.cast_U64_val_eq, show (2#u64).val = 2 by rfl] at vd
  obtain ⟨len, elen, vlen⟩ := spec_imp_exists (U64.mul_spec (x := d) (y := UScalar.cast .U64 bins)
    (by rw [U16.cast_U64_val_eq, U64.max_eq, vd, Nat.mul_assoc]; omega))
  rw [U16.cast_U64_val_eq, vd] at vlen
  refine ⟨⟨s, len⟩, ?_, ?_, vlen, ?_, ?_⟩
  · simp only [window, hl, lift, bind_tc_ok, ep, er, eb, es, ed, elen]
  · change s.val = _
    rw [vs, vb, vr, startTick]
  · change 0 < len.val
    rw [vlen]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hm) hc
  · change s.val + len.val < _
    rw [vlen, Nat.mul_assoc]
    omega

/-- The left node follows the chain, including the predecessor of center zero. -/
theorem left_center {n : ℕ} (hn : 3 ≤ n) (start i : ℕ) :
    left n (Chain.center n start i) = (start + 2 * i) % n := by
  have h := Nat.mod_lt (start + 2 * i) (show 0 < n by omega)
  rw [left, Chain.center, ← Nat.mod_add_mod]
  by_cases last : (start + 2 * i) % n + 1 = n
  · rw [last, Nat.mod_self, if_pos rfl]
    omega
  · rw [Nat.mod_eq_of_lt (show (start + 2 * i) % n + 1 < n by omega)]
    simp

/-- Both even chains and both laps of the odd chain have this same offset.
The difference is exactly the number of complete material periods removed. -/
theorem startTick_unwrapped {n : ℕ} (hn : 3 ≤ n) (c m phase start i : ℕ) :
    (start + 2 * i) * m * c + phase =
      startTick n c m phase (Chain.center n start i) + ((start + 2 * i) * m / n) * (n * c) := by
  rw [startTick, left_center hn, Nat.mod_mul_mod, Nat.add_right_comm _ phase,
    ← Nat.mul_assoc, Nat.mul_comm _ n, ← Nat.add_mul, Nat.mod_add_div]

/-- Translating the entire integration window by the discarded whole periods
preserves the integral. The right endpoint is never independently reduced. -/
theorem integral_unwrapped {n c : ℕ} {H : ℝ → ℝ} (hn : 3 ≤ n)
    (period : Function.Periodic H ((n * c : ℕ) : ℝ)) (m phase start i len : ℕ) :
    let a := startTick n c m phase (Chain.center n start i)
    let b := (start + 2 * i) * m * c + phase
    (∫ x in (a : ℝ)..↑(a + len), H x) = ∫ x in (b : ℝ)..↑(b + len), H x := by
  intro a b
  let k := (start + 2 * i) * m / n
  have hb : b = a + k * (n * c) := startTick_unwrapped hn c m phase start i
  rw [hb, Nat.add_right_comm a _ len, Nat.cast_add a (k * (n * c)),
    Nat.cast_add (a + len), Nat.cast_mul k, ← intervalIntegral.integral_comp_add_right]
  simp only [period.nat_mul k _]

/-- In particular, using the captured length `2 * m * c` gives the same
reciprocal average as integrating over the corresponding unwrapped link. -/
theorem average_unwrapped {n c : ℕ} {H : ℝ → ℝ} (hn : 3 ≤ n)
    (period : Function.Periodic H ((n * c : ℕ) : ℝ)) (m phase start i len : ℕ) :
    let a := startTick n c m phase (Chain.center n start i)
    let b := (start + 2 * i) * m * c + phase
    (∫ x in (a : ℝ)..↑(a + len), H x) / len = (∫ x in (b : ℝ)..↑(b + len), H x) / len :=
  congrArg (fun v : ℝ ↦ v / len) (integral_unwrapped hn period m phase start i len)

end Mhd.LayerCertificate.Primitive
