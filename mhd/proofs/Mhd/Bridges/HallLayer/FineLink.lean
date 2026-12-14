import Mhd.Bridges.HallLayer.Ratio
import Mhd.Bridges.HallLayer.Refine
import Mhd.Bridges.HallLayer.RoundingDominance
import Mhd.Bridges.HallLayer.Traversal

/-! Fractional links from the same material words and physical integrals as the integer scan. -/

namespace Mhd.LayerCertificate.Primitive.Fine

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallBinding Mhd.Generated.HallRounding.rounding
open Mhd.Generated.HallPrimitive.enclosure (Band Drift)
open Mhd.Generated.HallRefine.refine (refine)
open HallCtExactBalanceScalar (binary64Value)

def Live (w scale : U64) (a : Range) : Prop :=
  ∃ (x : number.Number) (l u d : U128), readWord w = ok (some x) ∧
    ratio.check x scale l u d = ok true ∧ refine l u d = ok (a.lower, a.upper)

def Reference (p : Profile) (j : U32) (a : Range) : Prop :=
  ∃ (l u : U128) (d : U64), raw p j = ok (l, u, d) ∧
    refine l u (UScalar.cast .U128 d) = ok (a.lower, a.upper)

variable {w scale : U64} {a b : Range} {p : Profile} {H : ℝ → ℝ} {j : U32}

private theorem refined {l u d : U128} (pos : 0 < d.val) (bound : d.val ≤ 2^96)
    (ordered : l.val ≤ u.val) (fits : u.val ≤ (2^64 - 1) * d.val)
    (run : refine l u d = ok (a.lower, a.upper)) :
    Refined l u d a.lower a.upper ∧ Rounding.Fits a := by
  obtain ⟨_, _, eq, h⟩ := refine_spec pos bound ordered fits
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (eq.symm.trans run))
  exact ⟨h, h.ordered.trans h.fits, h.fits⟩

theorem live_spec (h : Live w scale a) :
    0 < binary64Value w ∧ Rounding.Fits a ∧
    Rounding.Contains a (scale.val / binary64Value w) ∧
    ∀ c : Band, Contains c (scale.val / binary64Value w) → Rounding.Refines a c := by
  obtain ⟨x, l, u, d, hw, hc, run⟩ := h
  have r := (ratioWord_spec hw hc).2
  obtain ⟨f, fit⟩ := refined r.den_pos r.bound r.ordered r.fits run
  refine ⟨r.positive, fit, ?_, fun c h ↦ ?_⟩
  · simpa only [Rounding.Contains, mul_comm (_ / _ : ℝ)] using f.encloses r.lower r.upper
  · obtain ⟨lo, hi⟩ := r.inside h.1 h.2
    exact ⟨(f.inside lo hi).1, f.ordered, (f.inside lo hi).2⟩

theorem reference_spec (mat : Material p H) (hj : j.val < p.n.val) (h : Reference p j b) :
    0 < mean p H j ∧ Rounding.Fits b ∧ Rounding.Contains b (mean p H j) ∧
    ∀ c, sample p j = ok c → Rounding.Refines b c := by
  obtain ⟨l, u, d, rawRun, run⟩ := h
  obtain ⟨_, _, _, eq, pos, min, ord, max, lo, hi⟩ := integrals_spec p mat.band j hj
  rw [rawRun] at eq
  cases eq
  have vd := U64.cast_U128_val_eq d
  have bd : d.val < 2^64 := d.hmax
  obtain ⟨f, fit⟩ := refined (by rw [vd]; exact pos) (by rw [vd]; omega)
    ord (by rw [vd]; exact max) run
  refine ⟨lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (pos.trans_le min))
    (Nat.cast_pos.mpr pos)) lo, fit, ?_, fun c hc ↦ ?_⟩
  · have en := f.encloses (x := mean p H j)
    rw [vd] at en
    simpa only [Rounding.Contains, mul_comm (mean p H j)] using en lo hi
  · obtain ⟨_, hb, r⟩ := outward_spec l u d pos min ord max
    have he := (sample_raw p rawRun).trans hb
    rw [hc] at he
    cases he
    have inside := f.inside (a := c.lower.val) (b := c.upper.val)
    rw [vd] at inside
    obtain ⟨hl, hu⟩ := inside r.below r.above
    exact ⟨hl, f.ordered, hu⟩

end Mhd.LayerCertificate.Primitive.Fine
