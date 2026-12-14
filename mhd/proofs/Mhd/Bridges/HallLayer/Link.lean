import Mhd.Bridges.HallLayer.Drift
import Mhd.Bridges.HallLayer.Evaluate
import Mhd.Bridges.HallLayer.Outward
import Mhd.Bridges.HallLayer.Window

/-! The captured primitive and directed divisions enclose a real two-cell integral. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result Finset
open Mhd.Generated.HallPrimitive Mhd.Generated.HallPrimitive.enclosure
open Mhd.HallLayer Mhd.HallLayer.Reciprocal

/-- Constructor invariants of a registered profile. The prefix storage
on each side is characterized by `table_of_extend`. -/
structure Profile where
  n : U32
  bins : U16
  periods : U32
  phase : U64
  scale : U64
  low : Slice Segment
  high : Slice Segment
  lowSum : U128
  highSum : U128
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  extent : 3 ≤ n.val
  count : 0 < bins.val
  repeats : 0 < periods.val
  origin : phase.val < n.val * bins.val
  unit : 0 < scale.val
  lowSize : low.length = bins.val
  highSize : high.length = bins.val
  lower : Table low lowSum lo
  upper : Table high highSum hi
  ordered : ∀ i < bins.val, 0 < lo i ∧ lo i ≤ hi i

def sample (p : Profile) (j : U32) : Result Band :=
  evaluate ⟨p.low, p.lowSum⟩ ⟨p.high, p.highSum⟩ p.n p.bins p.periods p.phase j

variable (p : Profile)

private theorem limits (a len : ℕ) :
    let C := p.bins.val
    let W := p.n.val
    let L := Reciprocal.primitive C W p.lo (a + len) - Reciprocal.primitive C W p.lo a
    let U := Reciprocal.primitive C W p.hi (a + len) - Reciprocal.primitive C W p.hi a
    len ≤ L ∧ L ≤ U ∧ U ≤ (2^64 - 1) * len := by
  dsimp only
  have W : 0 < p.n.val := lt_of_lt_of_le (by decide : 0 < 3) p.extent
  rw [primitive_sub_eq_sum p.count W, primitive_sub_eq_sum p.count W]
  have bound (i : ℕ) : 1 ≤ p.lo ((a+i) / p.n.val % p.bins.val) ∧
      p.lo ((a+i) / p.n.val % p.bins.val) ≤ p.hi ((a+i) / p.n.val % p.bins.val) ∧
      p.hi ((a+i) / p.n.val % p.bins.val) ≤ 2^64 - 1 := by
    have hj := Nat.mod_lt ((a+i) / p.n.val) p.count
    have h := p.ordered _ hj
    refine ⟨h.1, h.2, ?_⟩
    let j : Fin p.high.length := ⟨(a+i) / p.n.val % p.bins.val, by rw [p.highSize]; exact hj⟩
    change p.hi j.val ≤ _
    rw [← p.upper.height j]
    exact Nat.le_sub_one_of_lt (p.high.val.get j).height.hmax
  refine ⟨?_, sum_le_sum fun i _ ↦ (bound i).2.1, ?_⟩
  · simpa using sum_le_sum (s := range len) fun i _ ↦ (bound i).1
  · simpa [mul_comm] using sum_le_sum (s := range len) fun i _ ↦ (bound i).2.2

noncomputable def average (H : ℝ → ℝ) (a len : ℕ) : ℝ :=
  (∫ x in (a : ℝ)..↑(a + len), H x) / len

def raw (p : Profile) (j : U32) : Result (U128 × U128 × U64) :=
  integrals ⟨p.low, p.lowSum⟩ ⟨p.high, p.highSum⟩ p.n p.bins p.periods p.phase j

noncomputable def mean (p : Profile) (H : ℝ → ℝ) (j : U32) : ℝ :=
  average H (startTick p.n.val p.bins.val p.periods.val p.phase.val j.val)
    (2 * p.periods.val * p.bins.val)

/-- Keep both integral numerators until the consumer selects its precision. -/
theorem integrals_spec {H : ℝ → ℝ} (hH : Compatible p.bins.val p.n.val p.lo p.hi H)
    (j : U32) (hj : j.val < p.n.val) :
    ∃ l u len, raw p j = ok (l, u, len) ∧
      0 < len.val ∧ len.val ≤ l.val ∧ l.val ≤ u.val ∧ u.val ≤ (2^64 - 1) * len.val ∧
      l.val / (len.val : ℝ) ≤ mean p H j ∧ mean p H j ≤ u.val / (len.val : ℝ) := by
  obtain ⟨w, hw, start, len, pos, fits⟩ :=
    window_spec p.n p.bins p.periods p.phase j p.extent p.count p.repeats p.origin hj
  obtain ⟨l, hl, vl⟩ := integral_spec p.lower p.extent fits
  obtain ⟨u, hu, vu⟩ := integral_spec p.upper p.extent fits
  rw [p.lowSize] at vl
  rw [p.highSize] at vu
  obtain ⟨hmin, hord, hmax⟩ := limits p w.start.val w.length.val
  rw [← vl] at hmin hord
  rw [← vu] at hord hmax
  refine ⟨l, u, w.length, by simp only [raw, integrals, hw, hl, hu, bind_tc_ok],
    pos, hmin, hord, hmax, ?_⟩
  unfold mean
  rw [← start, ← len]
  have ht := average_bounds p.count (lt_of_lt_of_le (by decide : 0 < 3) p.extent)
    pos hH w.start.val
  rw [← vl, ← vu] at ht
  exact ht

theorem sample_raw {j : U32} {l u : U128} {len : U64}
    (h : raw p j = ok (l, u, len)) : sample p j = outward l u len := by
  unfold raw at h
  simp only [sample, evaluate, h, bind_tc_ok]
  rfl

/-- The average is taken in reciprocal numerator units. No material
samples from the live solver enter this comparison profile. -/
theorem evaluate_spec {H : ℝ → ℝ} (hH : Compatible p.bins.val p.n.val p.lo p.hi H)
    (j : U32) (hj : j.val < p.n.val) :
    ∃ b, sample p j = ok b ∧ 0 < b.lower.val ∧ Contains b
      (average H (startTick p.n.val p.bins.val p.periods.val p.phase.val j.val)
        (2 * p.periods.val * p.bins.val)) := by
  obtain ⟨l, u, len, h, pos, hmin, hord, hmax, ht⟩ := integrals_spec p hH j hj
  obtain ⟨b, hb, hr⟩ := outward_spec l u len pos hmin hord hmax
  refine ⟨b, (sample_raw p h).trans hb, hr.positive, ?_⟩
  have hpos : (0 : ℝ) < len.val := Nat.cast_pos.mpr pos
  exact ⟨le_trans ((le_div_iff₀ hpos).mpr (by exact_mod_cast hr.below)) ht.1,
    le_trans ht.2 ((div_le_iff₀ hpos).mpr (by exact_mod_cast hr.above))⟩

end Mhd.LayerCertificate.Primitive
