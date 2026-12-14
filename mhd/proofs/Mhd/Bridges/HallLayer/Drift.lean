import Mhd.Bridges.HallLayer.Values
import Mhd.Generated.HallPrimitive
import Mathlib.Data.Real.Basic

/-! Propagate the signed drift interval and its absolute prefix bound. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallPrimitive.enclosure

def Contains (a : Band) (r : ℝ) : Prop :=
  (a.lower.val : ℝ) ≤ r ∧ r ≤ a.upper.val

def Covers (d : Drift) (r : ℝ) : Prop :=
  (d.lower.val : ℝ) ≤ r ∧ r ≤ d.upper.val ∧ |r| ≤ d.peak.val

private theorem widen (a : U64) : (UScalar.hcast .I128 a).val = (a.val : ℤ) := by
  have ha : a.val < 2 ^ 64 := a.hmax
  rw [UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 127 + 1 from rfl]
  apply Arith.Int.bmod_pow2_eq_of_inBounds <;> omega

private theorem delta (a b : U64) :
    ∃ z, UScalar.hcast .I128 a - UScalar.hcast .I128 b = ok z ∧
      z.val = (a.val : ℤ) - b.val ∧ |z.val| ≤ 2 ^ 64 := by
  have ha : a.val < 2 ^ 64 := a.hmax
  have hb : b.val < 2 ^ 64 := b.hmax
  obtain ⟨z, hz, vz⟩ := spec_imp_exists (I128.sub_spec
    (x := UScalar.hcast .I128 a) (y := UScalar.hcast .I128 b)
    (by rw [I128.min_eq, widen, widen]; omega)
    (by rw [I128.max_eq, widen, widen]; omega))
  rw [widen, widen] at vz
  exact ⟨z, hz, vz, abs_le.mpr (by omega)⟩

private theorem bind_success {α β : Type} {r : Result α} {f : α → Result β} {b : β} :
    (do let a ← r; f a) = ok b ↔ ∃ a, r = ok a ∧ f a = ok b := by
  cases r <;> simp

private theorem added {a b z : I128} (h : a + b = ok z) : z.val = a.val + b.val := by
  have v := IScalar.add_equiv a b
  rw [h] at v
  exact v.2.1

private theorem magnitude_value {x : I128} {m : U128} (h : magnitude x = ok m) :
    |x.val| = (m.val : ℤ) := by
  have hx : -(2 ^ 127) < x.val := by
    have hmin : -(2 ^ 127) ≤ x.val := x.hmin
    rcases hmin.eq_or_lt with he | hl
    · have e : x = core.num.I128.MIN := (IScalar.eq_equiv ..).mpr he.symm
      rw [e, show magnitude core.num.I128.MIN = fail .integerOverflow by rfl] at h
      cases h
    exact hl
  obtain ⟨y, hy, vy⟩ := magnitude_spec x hx
  change magnitude x = ok y at hy
  rw [h] at hy
  cases hy
  exact vy.symm

/-- Opposite endpoints of the reference interval enter the two signed differences. -/
theorem push_spec {d d' : Drift} {a b : Band} {v r s : ℝ} (run : push d a b = ok d')
    (hd : Covers d v) (ha : Contains a r) (hb : Contains b s) :
    Covers d' (v + (r - s)) ∧ d.peak.val ≤ d'.peak.val := by
  obtain ⟨i, hi, vi, _⟩ := delta a.lower b.upper
  obtain ⟨j, hj, vj, _⟩ := delta a.upper b.lower
  simp only [push, lift, bind_tc_ok, hi, hj] at run
  rw [bind_success] at run
  obtain ⟨l, hl, run⟩ := run
  rw [bind_success] at run
  obtain ⟨u, hu, run⟩ := run
  rw [bind_success] at run
  obtain ⟨lo, hlo, run⟩ := run
  rw [bind_success] at run
  obtain ⟨up, hup, run⟩ := run
  have result : d'.lower = l ∧ d'.upper = u ∧ lo.val ≤ d'.peak.val ∧
      up.val ≤ d'.peak.val ∧ d.peak.val ≤ d'.peak.val := by
    simp only [UScalar.lt_equiv] at run
    split at run <;> simp only [bind_tc_ok] at run <;> split at run <;> cases run <;>
      exact ⟨rfl, rfl, by dsimp; omega⟩
  obtain ⟨el, eu, pl, pu, pp⟩ := result
  have low : (l.val : ℝ) ≤ v + (r - s) := by
    rw [added hl, vi, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact add_le_add hd.1 (sub_le_sub ha.1 hb.2)
  have high : v + (r - s) ≤ (u.val : ℝ) := by
    rw [added hu, vj, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact add_le_add hd.2.1 (sub_le_sub ha.2 hb.1)
  have bl : |(l.val : ℝ)| ≤ d'.peak.val := by
    exact_mod_cast (magnitude_value hlo).trans_le (Int.ofNat_le.mpr pl)
  have bu : |(u.val : ℝ)| ≤ d'.peak.val := by
    exact_mod_cast (magnitude_value hup).trans_le (Int.ofNat_le.mpr pu)
  refine ⟨⟨by rwa [el], by rwa [eu], abs_le.mpr ?_⟩, pp⟩
  exact ⟨(abs_le.mp bl).1.trans low, high.trans (abs_le.mp bu).2⟩

private theorem advance {k : ℕ} (hk : k < 2 ^ 32) {x i : I128}
    (hx : |x.val| ≤ (k : ℤ) * 2 ^ 64) (hi : |i.val| ≤ 2 ^ 64) :
    ∃ z m, x + i = ok z ∧ magnitude z = ok m ∧ |z.val| ≤ ((k : ℤ) + 1) * 2 ^ 64 := by
  have h := (abs_add_le x.val i.val).trans (add_le_add hx hi)
  have hmin : -(2 ^ 127) < x.val + i.val := by
    have := (abs_le.mp h).1
    omega
  have hmax : x.val + i.val < 2 ^ 127 := by
    have := (abs_le.mp h).2
    omega
  obtain ⟨z, hz, vz⟩ := spec_imp_exists (I128.add_spec (x := x) (y := i)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  obtain ⟨m, hm, _⟩ := magnitude_spec z (by omega)
  exact ⟨z, m, hz, hm, by rw [vz, add_mul, one_mul]; exact h⟩

/-- Starting from zero, a chain of up to 2^32 links stays within signed arithmetic. -/
theorem push_total {k : ℕ} (hk : k < 2 ^ 32) {d : Drift}
    (hl : |d.lower.val| ≤ (k : ℤ) * 2 ^ 64) (hu : |d.upper.val| ≤ (k : ℤ) * 2 ^ 64)
    (a b : Band) :
    ∃ d', push d a b = ok d' ∧ |d'.lower.val| ≤ ((k : ℤ) + 1) * 2 ^ 64 ∧
      |d'.upper.val| ≤ ((k : ℤ) + 1) * 2 ^ 64 := by
  obtain ⟨i, hi, _, bi⟩ := delta a.lower b.upper
  obtain ⟨j, hj, _, bj⟩ := delta a.upper b.lower
  obtain ⟨l, lo, el, elo, bl⟩ := advance hk hl bi
  obtain ⟨u, up, eu, eup, bu⟩ := advance hk hu bj
  simp only [push, lift, bind_tc_ok, hi, hj, el, eu, elo, eup]
  split <;> simp only [bind_tc_ok] <;> split <;> exact ⟨_, rfl, bl, bu⟩

end Mhd.LayerCertificate.Primitive
