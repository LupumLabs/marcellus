import Mhd.Bridges.HallLayer.FineLink

/-! Correlated fractional errors on the complete extracted centered walk. -/

namespace Mhd.LayerCertificate.Primitive.Fine

open Aeneas Aeneas.Std Result Finset
open Mhd.Generated.HallRounding.rounding
open Mhd.Generated.HallWalk.walk (WalkResult)
open Mhd.Generated.HallPrimitive.enclosure (Drift)
open Mhd.HallLayer Mhd.HallLayer.Resistance
open HallCtExactBalanceScalar (binary64Value)

/-- Report in the original unit, retaining fractions only inside the walk. -/
def report (s : State) : Drift := ⟨s.bounds.lower, s.bounds.upper, s.bounds.peak⟩

def step (p : Profile) (buf : ℕ → U64) (s : State) (site : ℕ) (t : State) : Prop :=
  ∃ j : U32, j.val = site ∧ ∃ a b, Live (buf site) p.scale a ∧ Reference p j b ∧
    push s a b = ok t

def Scan (p : Profile) (buf : ℕ → U64) (limit : ℕ) (chains : WalkResult State) : Prop :=
  Walked p.n.val Rounding.initial (step p buf) (fun s ↦ s.bounds.peak.val ≤ limit) chains

variable {buf : ℕ → U64} {p : Profile} {H : ℝ → ℝ} {dx : ℝ}
  {limit start : ℕ} {chains : WalkResult State} {s t : State}

private theorem advance (mat : Material p H) (hd : 0 < dx) (start i : ℕ)
    (h : step p buf s (Chain.center p.n.val start i) t) :
    let r := live p (fun x ↦ buf x.val) dx start i
    let v := reference p H dx start i
    0 < r ∧ 0 < v ∧ ∀ z, Rounding.Covers s (z / unit p dx) →
      Rounding.Covers t ((z + (r - v)) / unit p dx) ∧ s.bounds.peak.val ≤ t.bounds.peak.val := by
  intro r v
  obtain ⟨j, hj, a, b, ha, hb, run⟩ := h
  obtain ⟨hk, _, ca, _⟩ := live_spec ha
  have hjn : j.val < p.n.val := hj.symm ▸ (Chain.link p.extent start i).isLt
  obtain ⟨hv, _, cb, _⟩ := reference_spec mat hjn hb
  have hu := unit_pos p hd
  have hs : (0 : ℝ) < p.scale.val := Nat.cast_pos.mpr p.unit
  have er : r / unit p dx =
      p.scale.val / binary64Value (buf (Chain.center p.n.val start i)) := by
    unfold r live unit Chain.link
    dsimp only
    field_simp
  have ev : v / unit p dx = mean p H j := by
    unfold v reference mean
    rw [hj, physical_link hd hs p.repeats p.count]
    rw [show 2 * dx / (p.scale.val : ℝ) = unit p dx from rfl, mul_div_cancel_left₀ _ hu.ne']
    exact (average_unwrapped p.extent mat.period _ _ _ _ _).symm
  rw [← er] at ca
  rw [← ev] at cb hv
  refine ⟨div_pos (mul_pos (by norm_num) hd) hk, ?_, ?_⟩
  · simpa using (lt_div_iff₀ hu).mp hv
  · intro z hz
    rw [add_div, sub_div]
    exact Rounding.push_spec run hz ca cb

/-- Every fine prefix interval lies inside the previous whole-unit interval
when the two scans use the same buffer and profile. -/
private theorem dominates_step {d e : Drift} {site : ℕ}
    (mat : Material p H) (hs : site < p.n.val) (fine : step p buf s site t)
    (coarse : visit p buf d site e) (prev : Rounding.Dominated s d) :
    Rounding.Dominated t e := by
  obtain ⟨j, hj, a, b, ha, hb, run⟩ := fine
  obtain ⟨k, x, c, f, hk, hw, hc, hf, old⟩ := coarse
  have eq : k = j := (UScalar.eq_equiv ..).mpr (hk.trans hj.symm)
  subst k
  have liveRef := (live_spec ha).2.2.2 c (reciprocalWord_spec hw hc).2.enclosure
  have referenceRef := (reference_spec mat (hj.symm ▸ hs) hb).2.2.2 f hf
  exact Rounding.push_dominated run old prev liveRef referenceRef

theorem dominates {coarse : WalkResult Drift} {oldLimit : ℕ} {d : Drift}
    (mat : Material p H) (fine : Scan p buf limit chains) (fineReport : Reported chains start s)
    (old : Scanned p buf oldLimit coarse) (oldReport : Reported coarse start d) :
    Rounding.Dominated s d := by
  obtain ⟨_, _, a, ha, ea, sa⟩ := Walked.complete fine fineReport
  obtain ⟨_, _, b, hb, eb, sb⟩ := Walked.complete old oldReport
  have all (i : ℕ) (hi : i ≤ Chain.count p.n.val) : Rounding.Dominated (a i) (b i) := by
    induction i with
    | zero => rw [ha, hb]; exact Rounding.dominated_initial
    | succ i ih =>
      exact dominates_step mat (Chain.link p.extent start i).isLt
        (sa i hi) (sb i hi) (ih (by omega))
  rw [← ea, ← eb]
  exact all _ le_rfl

/-- The fractional endpoints bound every physical prefix before projection
to the public integer certificate. -/
theorem physical_prefix (scan : Scan p buf limit chains) (sel : Reported chains start s)
    (mat : Material p H) (hd : 0 < dx) :
    let line := fun i : Fin p.n.val ↦ buf i.val
    let n := Chain.count p.n.val
    s.bounds.peak.val ≤ limit ∧
    (∀ i < n, 0 < live p line dx start i ∧ 0 < reference p H dx start i) ∧
    interval p dx (report s) (discrepancy p line H dx start n) ∧
    ∀ j ≤ n, |discrepancy p line H dx start j| ≤ unit p dx * s.bounds.peak.val := by
  intro line n
  obtain ⟨_, finish, state, first, last, steps⟩ := Walked.complete scan sel
  have next (i : ℕ) (hi : i < n) := advance mat hd start i (steps i hi)
  let D := discrepancy p line H dx start
  have all (k : ℕ) (hk : k ≤ n) :
      Rounding.Covers (state k) (D k / unit p dx) ∧
      ∀ j ≤ k, |D j| ≤ unit p dx * (state k).bounds.peak.val := by
    induction k with
    | zero =>
      have e : D 0 = 0 := by simp [D, discrepancy]
      rw [e, zero_div, first]
      refine ⟨Rounding.covers_initial, fun j hj ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero hj, e, abs_zero]
      exact mul_nonneg (unit_pos p hd).le (Nat.cast_nonneg _)
    | succ k ih =>
      obtain ⟨prev, bounds⟩ := ih (by omega)
      obtain ⟨curr, increase⟩ := (next k hk).2.2 (D k) prev
      have e : D (k+1) = D k + (live p line dx start k - reference p H dx start k) :=
        sum_range_succ _ _
      change Rounding.Covers (state (k+1)) ((D k +
        (live p line dx start k - reference p H dx start k)) / unit p dx) at curr
      rw [← e] at curr
      refine ⟨curr, fun j hj ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact (bounds j (Nat.le_of_lt_succ h)).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr increase) (unit_pos p hd).le)
      · exact ((scale_cover hd (report (state (k+1))) (D (k+1))).mpr
          ⟨curr.lower, curr.upper, curr.peak⟩).2.2
  obtain ⟨curr, bounds⟩ := all n le_rfl
  change state n = s at last
  rw [last] at curr bounds
  exact ⟨finish, fun i hi ↦ ⟨(next i hi).1, (next i hi).2.1⟩,
    (scale_cover hd (report s) (D n)).mpr ⟨curr.lower, curr.upper, curr.peak⟩, bounds⟩

theorem prepared_pairing {ny nz : ℕ} {spacing : U64}
    (copies : Compared buf p.n.val (p.n.val * ny * nz))
    (scan : Scan p buf limit chains) (sel : Reported chains start s)
    (mat : Material p H) (hd : 0 < binary64Value spacing)
    (y : Fin ny) (z : Fin nz) {f g u v q t : ℕ → ℝ}
    (hu : Solution (Chain.count p.n.val)
      (live p (fun x ↦ buf (offset (x, y, z)).val) (binary64Value spacing) start) f u q)
    (hv : Solution (Chain.count p.n.val)
      (reference p H (binary64Value spacing) start) g v t) :
    let N := Chain.count p.n.val
    (report s).peak.val ≤ limit ∧
    |∑ i ∈ range N, (u i * g i - f i * v i)| ≤
      factor p (binary64Value spacing) (report s) *
        (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  obtain ⟨bound, pos, total, prefixes⟩ := physical_prefix scan sel mat hd
  rw [show (fun x : Fin p.n.val ↦ buf (offset (x, y, z)).val) = fun x ↦ buf x.val from
    funext fun x ↦ Compared.line (p := p) copies (x, y, z)] at hu
  exact ⟨bound, inverse_of_prefix hd pos total prefixes hu hv⟩

end Mhd.LayerCertificate.Primitive.Fine
