import Mhd.Bridges.HallLayer.Physical
import Mhd.Bridges.HallLayer.PhysicalIntegral
import Mhd.Bridges.HallLayer.ReciprocalWord
import Mhd.Hall.Layer.Resistance

/-! Physical prefix enclosures from the prepared coefficient words and a periodic profile. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result Finset
open Mhd.Generated.HallPrimitive.enclosure Mhd.Generated.HallBinding
open Mhd.HallLayer Mhd.HallLayer.Resistance
open HallCtExactBalanceScalar (binary64Value)

variable {p : Profile} {line : Fin p.n.val → U64} {H : ℝ → ℝ} {dx : ℝ}
  {start : ℕ} {d : Drift}

/-- H is the true reciprocal profile in numerator units and phase ticks. -/
structure Material (p : Profile) (H : ℝ → ℝ) : Prop where
  band : Reciprocal.Compatible p.bins.val p.n.val p.lo p.hi H
  period : Function.Periodic H ((p.n.val * p.bins.val : ℕ) : ℝ)

/-- The traversal supplies an actual word, the result of each checked kernel
and the same accumulator to the next iteration. The proposal is untrusted. -/
structure Run (p : Profile) (line : Fin p.n.val → U64) (start : ℕ) (d : Drift) where
  valid : Chain.Valid p.n.val start
  state : ℕ → Drift
  initial : state 0 = ⟨0#i128, 0#i128, 0#u128⟩
  last : state (Chain.count p.n.val) = d
  step : ∀ i < Chain.count p.n.val, ∃ (j : U32) (x : number.Number) (a b : Band),
    j.val = Chain.center p.n.val start i ∧
    readWord (line (Chain.link p.extent start i)) = ok (some x) ∧
    reciprocal x p.scale a.lower a.upper = ok true ∧
    sample p j = ok b ∧ push (state i) a b = ok (state (i+1))

noncomputable section

def live (p : Profile) (line : Fin p.n.val → U64) (dx : ℝ) (start i : ℕ) : ℝ :=
  2 * dx / binary64Value (line (Chain.link p.extent start i))

def reference (p : Profile) (H : ℝ → ℝ) (dx : ℝ) (start i : ℕ) : ℝ :=
  let j := start + 2 * i
  ∫ x in (j : ℝ) * dx..((j + 2 : ℕ) : ℝ) * dx,
    physical H dx p.scale.val p.periods.val p.bins.val p.phase.val x

def unit (p : Profile) (dx : ℝ) : ℝ := 2 * dx / p.scale.val

theorem unit_pos (p : Profile) (hd : 0 < dx) : 0 < unit p dx :=
  div_pos (mul_pos (by norm_num) hd) (Nat.cast_pos.mpr p.unit)

def interval (p : Profile) (dx : ℝ) (d : Drift) (v : ℝ) : Prop :=
  unit p dx * d.lower.val ≤ v ∧ v ≤ unit p dx * d.upper.val ∧
    |v| ≤ unit p dx * d.peak.val

theorem scale_cover (hd : 0 < dx) (d : Drift) (v : ℝ) :
    interval p dx d v ↔ Covers d (v / unit p dx) := by
  have hu := unit_pos p hd
  rw [interval, Covers, abs_div, abs_of_pos hu, le_div_iff₀ hu, div_le_iff₀ hu,
    div_le_iff₀ hu, mul_comm (unit p dx), mul_comm (unit p dx), mul_comm (unit p dx)]

private theorem transition (run : Run p line start d) (mat : Material p H)
    (hd : 0 < dx) (i : ℕ) (hi : i < Chain.count p.n.val) :
    let r := live p line dx start i
    let s := reference p H dx start i
    0 < r ∧ 0 < s ∧ ∀ v, interval p dx (run.state i) v →
      interval p dx (run.state (i+1)) (v + (r-s)) ∧
      (run.state i).peak.val ≤ (run.state (i+1)).peak.val := by
  intro r s
  obtain ⟨j, x, a, b, hj, hw, hx, he, step⟩ := run.step i hi
  have hk := (reciprocalWord_spec hw hx).2
  have hjn : j.val < p.n.val := hj.symm ▸ (Chain.link p.extent start i).isLt
  obtain ⟨b', hb, pos, ref⟩ := evaluate_spec p mat.band j hjn
  rw [he] at hb
  cases hb
  have hu := unit_pos p hd
  have hs : (0 : ℝ) < p.scale.val := Nat.cast_pos.mpr p.unit
  have ca : Contains a (r / unit p dx) := by
    have h := hk.positive
    have e : r / unit p dx = p.scale.val / binary64Value (line (Chain.link p.extent start i)) := by
      unfold r live unit
      field_simp
    rw [e]
    exact hk.enclosure
  have cb : Contains b (s / unit p dx) := by
    rw [hj] at ref
    unfold s reference
    rw [physical_link hd hs p.repeats p.count]
    rw [show 2 * dx / (p.scale.val : ℝ) = unit p dx from rfl, mul_div_cancel_left₀ _ hu.ne']
    unfold average at ref ⊢
    rw [← average_unwrapped p.extent mat.period]
    exact ref
  refine ⟨div_pos (mul_pos (by norm_num) hd) hk.positive, ?_, ?_⟩
  · have hpos := lt_of_lt_of_le (Nat.cast_pos.mpr pos) cb.1
    simpa using (lt_div_iff₀ hu).mp hpos
  · intro v hv
    obtain ⟨hc, hp⟩ := push_spec step ((scale_cover hd _ _).mp hv) ca cb
    rw [← sub_div, ← add_div] at hc
    exact ⟨(scale_cover hd _ _).mpr hc, hp⟩

def discrepancy (p : Profile) (line : Fin p.n.val → U64) (H : ℝ → ℝ) (dx : ℝ)
    (start j : ℕ) : ℝ :=
  ∑ i ∈ range j, (live p line dx start i - reference p H dx start i)

/-- Signed totals and all anchored prefixes, including the terminal mismatch. -/
theorem physical_prefix (run : Run p line start d) (mat : Material p H) (hd : 0 < dx) :
    interval p dx d (discrepancy p line H dx start (Chain.count p.n.val)) ∧
    ∀ j ≤ Chain.count p.n.val, |discrepancy p line H dx start j| ≤ unit p dx * d.peak.val := by
  let D := discrepancy p line H dx start
  have all (k : ℕ) (hk : k ≤ Chain.count p.n.val) :
      interval p dx (run.state k) (D k) ∧
      ∀ j ≤ k, |D j| ≤ unit p dx * (run.state k).peak.val := by
    induction k with
    | zero => simp [D, discrepancy, interval, run.initial]
    | succ k ih =>
      obtain ⟨prev, bounds⟩ := ih (by omega)
      obtain ⟨curr, increase⟩ := (transition run mat hd k hk).2.2 _ prev
      have e : D (k+1) = D k + (live p line dx start k - reference p H dx start k) :=
        sum_range_succ _ _
      rw [← e] at curr
      refine ⟨curr, fun j hj ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact (bounds j (Nat.le_of_lt_succ h)).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr increase) (unit_pos p hd).le)
      · exact curr.2.2
  simpa only [run.last] using all _ le_rfl

/-- Physical discrepancy factor for inverse pairings with integrated loads. -/
def factor (p : Profile) (dx : ℝ) (d : Drift) : ℝ :=
  unit p dx * (2 * d.peak.val + max |(d.lower.val : ℝ)| |(d.upper.val : ℝ)|)

theorem inverse_of_prefix (hd : 0 < dx)
    (pos : ∀ i < Chain.count p.n.val,
      0 < live p line dx start i ∧ 0 < reference p H dx start i)
    (total : interval p dx d (discrepancy p line H dx start (Chain.count p.n.val)))
    (bound : ∀ j ≤ Chain.count p.n.val,
      |discrepancy p line H dx start j| ≤ unit p dx * d.peak.val)
    {f g u v q t : ℕ → ℝ}
    (hu : Solution (Chain.count p.n.val) (live p line dx start) f u q)
    (hv : Solution (Chain.count p.n.val) (reference p H dx start) g v t) :
    let N := Chain.count p.n.val
    |∑ i ∈ range N, (u i * g i - f i * v i)| ≤
      factor p dx d * (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  refine (inverse_bilinear_le_with_total (fun i hi ↦ (pos i hi).1)
    (fun i hi ↦ (pos i hi).2) bound hu hv).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hunit := unit_pos p hd
  let M := max |(d.lower.val : ℝ)| |(d.upper.val : ℝ)|
  have ht : |discrepancy p line H dx start (Chain.count p.n.val)| ≤ unit p dx * M := by
    apply abs_le.mpr
    constructor
    · rw [← mul_neg]
      exact le_trans (mul_le_mul_of_nonneg_left (abs_le.mp (le_max_left _ _)).1 hunit.le) total.1
    · exact total.2.1.trans
        (mul_le_mul_of_nonneg_left (abs_le.mp (le_max_right _ _)).2 hunit.le)
  refine (add_le_add_left ht _).trans_eq ?_
  unfold factor M
  ring

theorem inverse_bound (run : Run p line start d) (mat : Material p H) (hd : 0 < dx)
    {f g u v q t : ℕ → ℝ}
    (hu : Solution (Chain.count p.n.val) (live p line dx start) f u q)
    (hv : Solution (Chain.count p.n.val) (reference p H dx start) g v t) :
    let N := Chain.count p.n.val
    |∑ i ∈ range N, (u i * g i - f i * v i)| ≤
      factor p dx d * (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  obtain ⟨total, bound⟩ := physical_prefix run mat hd
  have pos := transition run mat hd
  exact inverse_of_prefix hd (fun i hi ↦ ⟨(pos i hi).1, (pos i hi).2.1⟩) total bound hu hv

/-- All x-fastest tangential copies are compared by word equality.
Apply the same profile comparison to any physical line of that prepared model. -/
theorem prepared_pairing {ny nz : ℕ} {buf : Fin (p.n.val * ny * nz) → U64} {spacing : U64}
    (run : Run p line start d) (mat : Material p H)
    (hd : 0 < binary64Value spacing)
    (copies : ∀ j : Site p.n.val ny nz, buf (offset j) = line j.1)
    (y : Fin ny) (z : Fin nz) {f g u v q t : ℕ → ℝ}
    (hu : Solution (Chain.count p.n.val)
      (live p (fun x ↦ buf (offset (x, y, z))) (binary64Value spacing) start) f u q)
    (hv : Solution (Chain.count p.n.val)
      (reference p H (binary64Value spacing) start) g v t) :
    let N := Chain.count p.n.val
    |∑ i ∈ range N, (u i * g i - f i * v i)| ≤
      factor p (binary64Value spacing) d *
        (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  rw [show (fun x ↦ buf (offset (x, y, z))) = line from funext fun x ↦ copies (x, y, z)] at hu
  exact inverse_bound run mat hd hu hv

end

end Mhd.LayerCertificate.Primitive
