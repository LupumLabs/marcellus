import Mhd.Generated.HallRefine
import Mathlib.Data.Real.Basic

/-! Exact directed division on the grid of multiples of 2⁻³². -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallRefine.refine

/-- Both endpoints are in units of 2⁻³². Integer bands remain valid after refinement. -/
structure Refined (low high den l u : U128) : Prop where
  lower : l.val = 2 ^ 32 * low.val / den.val
  upper : u.val = (2 ^ 32 * high.val + den.val - 1) / den.val
  ordered : l.val ≤ u.val
  fits : u.val ≤ (2 ^ 64 - 1) * 2 ^ 32
  encloses : ∀ {x : ℝ}, low.val / (den.val : ℝ) ≤ x → x ≤ high.val / (den.val : ℝ) →
    (l.val : ℝ) ≤ 2 ^ 32 * x ∧ 2 ^ 32 * x ≤ u.val
  inside : ∀ {a b : ℕ}, a * den.val ≤ low.val → high.val ≤ b * den.val →
    a * 2 ^ 32 ≤ l.val ∧ u.val ≤ b * 2 ^ 32

variable {num low high den : U128}

private theorem quantum : Q = ok 4294967296#u128 := by unfold Q; rfl

/-- Reconstruct the division identity in unbounded arithmetic. Only the scaled
quotient and the scaled remainder of the original division need to fit in Rust. -/
private theorem scaled_spec (hd : 0 < den.val) (bound : den.val ≤ 2 ^ 96)
    (fit : num.val ≤ (2 ^ 64 - 1) * den.val) :
    ∃ q r, scaled num den = ok (q, r) ∧
      q.val * den.val + r.val = 2 ^ 32 * num.val ∧ r.val < den.val := by
  let scale := 4294967296#u128
  have hs : scale.val = 2 ^ 32 := rfl
  obtain ⟨w, ew, vw⟩ := spec_imp_exists (U128.div_spec num hd.ne')
  obtain ⟨i, ei, vi⟩ := spec_imp_exists (U128.rem_spec num hd.ne')
  have hw : w.val < 2 ^ 64 := by
    rw [vw, Nat.div_lt_iff_lt_mul hd]
    exact fit.trans_lt ((Nat.mul_lt_mul_right hd).mpr (by decide))
  have hi : i.val < den.val := vi ▸ Nat.mod_lt _ hd
  obtain ⟨f, ef, vf⟩ := spec_imp_exists (U128.mul_spec (x := i) (y := scale)
    (by rw [hs, U128.max_eq]; omega))
  obtain ⟨a, ea, va⟩ := spec_imp_exists (U128.mul_spec (x := w) (y := scale)
    (by rw [hs, U128.max_eq]; omega))
  obtain ⟨b, eb, vb⟩ := spec_imp_exists (U128.div_spec f hd.ne')
  have hb : b.val < 2 ^ 32 := by
    rw [vb, Nat.div_lt_iff_lt_mul hd, vf, hs, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hi (by decide)
  obtain ⟨q, eq, vq⟩ := spec_imp_exists (U128.add_spec (x := a) (y := b)
    (by rw [va, hs, U128.max_eq]; omega))
  obtain ⟨r, er, vr⟩ := spec_imp_exists (U128.rem_spec f hd.ne')
  refine ⟨q, r, ?_, ?_, vr ▸ Nat.mod_lt _ hd⟩
  · have eqQ : Q = ok scale := quantum
    simp only [scaled, ew, ei, eqQ, ef, ea, eb, eq, er, bind_tc_ok]
  · rw [vq, Nat.add_mul, Nat.add_assoc, vb, vr, Nat.mul_comm (f.val / den.val),
      Nat.div_add_mod, va, vf, hs, vw, vi, Nat.mul_comm (num.val / den.val * 2 ^ 32),
      ← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod, Nat.mul_comm]

/-- Adding the missing unit to the quotient avoids adding den - 1 to a word
that can already be close to the largest u128. -/
private theorem ceil_eq {x d q r : ℕ} (h : q * d + r = x) (hr : r < d) :
    (x + d - 1) / d = if r = 0 then q else q + 1 := by
  split <;> apply Nat.div_eq_of_lt_le
  all_goals try simp only [Nat.add_mul, Nat.one_mul]
  all_goals omega

private theorem ceil_le {x d k : ℕ} (hd : 0 < d) :
    (x + d - 1) / d ≤ k ↔ x ≤ k * d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

private theorem properties {l u : U128} (hd : 0 < den.val) (ord : low.val ≤ high.val)
    (fit : high.val ≤ (2 ^ 64 - 1) * den.val)
    (lower : l.val = 2 ^ 32 * low.val / den.val)
    (upper : u.val = (2 ^ 32 * high.val + den.val - 1) / den.val) :
    Refined low high den l u := by
  have lo : l.val * den.val ≤ 2 ^ 32 * low.val := (Nat.le_div_iff_mul_le hd).mp lower.le
  have hi : 2 ^ 32 * high.val ≤ u.val * den.val := (ceil_le hd).mp upper.ge
  have inside {a b : ℕ} (ha : a * den.val ≤ low.val) (hb : high.val ≤ b * den.val) :
      a * 2 ^ 32 ≤ l.val ∧ u.val ≤ b * 2 ^ 32 := by
    rw [lower, upper, Nat.le_div_iff_mul_le hd, ceil_le hd,
      Nat.mul_comm a, Nat.mul_comm b, Nat.mul_assoc, Nat.mul_assoc]
    exact ⟨Nat.mul_le_mul_left _ ha, Nat.mul_le_mul_left _ hb⟩
  refine ⟨lower, upper, Nat.le_of_mul_le_mul_right
    (lo.trans ((Nat.mul_le_mul_left _ ord).trans hi)) hd,
    (inside (a := 0) (by simp) fit).2, ?_, inside⟩
  intro x hlow hhigh
  have pos : 0 < (den.val : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 ^ 32))
    rw [← mul_div_assoc, le_div_iff₀ pos]
    exact_mod_cast lo
  · refine le_trans (mul_le_mul_of_nonneg_left hhigh (by positivity : (0 : ℝ) ≤ 2 ^ 32)) ?_
    rw [← mul_div_assoc, div_le_iff₀ pos]
    exact_mod_cast hi

/-- The extracted kernel always returns the exact lattice floor and ceiling.
The input bounds need only hold mathematically, even when their products
would exceed a word. -/
theorem refine_spec (hd : 0 < den.val) (bound : den.val ≤ 2 ^ 96)
    (ord : low.val ≤ high.val) (fit : high.val ≤ (2 ^ 64 - 1) * den.val) :
    ∃ l u, Mhd.Generated.HallRefine.refine.refine low high den = ok (l, u) ∧
      Refined low high den l u := by
  obtain ⟨l, r, el, hl, hr⟩ := scaled_spec hd bound (ord.trans fit)
  obtain ⟨q, s, eq, hq, hs⟩ := scaled_spec hd bound fit
  have lower : l.val = 2 ^ 32 * low.val / den.val := by
    symm
    apply Nat.div_eq_of_lt_le (by omega)
    rw [Nat.succ_mul]
    omega
  have ceil := ceil_eq hq hs
  simp only [Mhd.Generated.HallRefine.refine.refine, el, eq, bind_tc_ok, UScalar.eq_equiv,
    show (0#u128).val = 0 by rfl]
  change ∃ a b, (if s.val = 0 then ok (l, q) else do
    let u ← q + 1#u128
    ok (l, u)) = ok (a, b) ∧ Refined low high den a b
  split
  · rename_i hz
    rw [if_pos hz] at ceil
    exact ⟨l, q, rfl, properties hd ord fit lower ceil.symm⟩
  · rename_i hz
    rw [if_neg hz] at ceil
    have hfit : q.val + 1 ≤ (2 ^ 64 - 1) * 2 ^ 32 := by
      rw [← ceil, ceil_le hd, Nat.mul_comm (2 ^ 64 - 1), Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ fit
    obtain ⟨u, eu, vu⟩ := spec_imp_exists (U128.add_spec (x := q) (y := 1#u128)
      (by change q.val + 1 ≤ U128.max; rw [U128.max_eq]; omega))
    exact ⟨l, u, by rw [eu, bind_tc_ok], properties hd ord fit lower (vu.trans ceil.symm)⟩

end Mhd.LayerCertificate.Primitive
