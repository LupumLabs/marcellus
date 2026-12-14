import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint records from adjacent differences of cumulative meters

Each of three cumulative analog endpoints has an independent, closed error
bound in each possible world. Subtracting consecutive endpoints reuses the
middle error with opposite signs. The two reported increments may therefore
overlap separately even when the two worlds share no whole transcript.
-/

namespace Mhd.RestartObservationSharedEndpoints

noncomputable section

structure EndpointErrors where
  first : ℝ
  middle : ℝ
  last : ℝ

def Bounded (ρ : ℝ) (e : EndpointErrors) : Prop :=
  |e.first| ≤ ρ ∧ |e.middle| ≤ ρ ∧ |e.last| ≤ ρ

/-- The same middle meter value enters both adjacent increments. -/
def report (p : ℝ × ℝ) (e : EndpointErrors) : ℝ × ℝ :=
  (p.1 + e.middle - e.first, p.2 + e.last - e.middle)

/-- Two worlds return exactly the same ordered pair of reported increments. -/
def CommonRecord (ρ : ℝ) (p q : ℝ × ℝ) : Prop :=
  ∃ e f, Bounded ρ e ∧ Bounded ρ f ∧ report p e = report q f

/-- Span of the three cumulative truth differences, relative to the first. -/
def cumulativeSpan (d₀ d₁ : ℝ) : ℝ :=
  max 0 (max d₀ (d₀ + d₁)) - min 0 (min d₀ (d₀ + d₁))

private theorem shift_iff (r d₀ d₁ : ℝ) :
    (∃ t, |t| ≤ r ∧ |t + d₀| ≤ r ∧ |t + (d₀ + d₁)| ≤ r) ↔
    cumulativeSpan d₀ d₁ ≤ 2 * r := by
  let lo := min 0 (min d₀ (d₀ + d₁))
  let hi := max 0 (max d₀ (d₀ + d₁))
  change _ ↔ hi - lo ≤ 2 * r
  constructor
  · rintro ⟨t, ht, hu, hv⟩
    obtain ⟨htl, htu⟩ := abs_le.mp ht
    obtain ⟨hul, huu⟩ := abs_le.mp hu
    obtain ⟨hvl, hvu⟩ := abs_le.mp hv
    have hhi : hi ≤ r - t :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    have hlo : -r - t ≤ lo :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    linarith only [hhi, hlo]
  · intro h
    have inside (x : ℝ) (hl : lo ≤ x) (hu : x ≤ hi) : |-r - lo + x| ≤ r :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨-r - lo, ?_, ?_, ?_⟩
    · simpa using inside 0 (min_le_left _ _) (le_max_left _ _)
    · exact inside d₀ ((min_le_right _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact inside (d₀ + d₁) ((min_le_right _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))

private theorem common_iff_shift (ρ : ℝ) (p q : ℝ × ℝ) :
    CommonRecord ρ p q ↔ ∃ t, |t| ≤ 2 * ρ ∧ |t + (p.1 - q.1)| ≤ 2 * ρ ∧
      |t + ((p.1 - q.1) + (p.2 - q.2))| ≤ 2 * ρ := by
  constructor
  · rintro ⟨e, f, he, hf, h⟩
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    change p.1 + e.middle - e.first = q.1 + f.middle - f.first at h₀
    change p.2 + e.last - e.middle = q.2 + f.last - f.middle at h₁
    have boundedDiff {x y : ℝ} (hx : |x| ≤ ρ) (hy : |y| ≤ ρ) : |y - x| ≤ 2 * ρ := by
      obtain ⟨hxl, hxu⟩ := abs_le.mp hx
      obtain ⟨hyl, hyu⟩ := abs_le.mp hy
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨f.first - e.first, boundedDiff he.1 hf.1, ?_, ?_⟩
    · rw [show f.first - e.first + (p.1 - q.1) = f.middle - e.middle by linarith]
      exact boundedDiff he.2.1 hf.2.1
    · rw [show f.first - e.first + ((p.1 - q.1) + (p.2 - q.2)) = f.last - e.last by linarith]
      exact boundedDiff he.2.2 hf.2.2
  · rintro ⟨t, ht, hu, hv⟩
    let u := t + (p.1 - q.1)
    let v := t + ((p.1 - q.1) + (p.2 - q.2))
    have split {x : ℝ} (hx : |x| ≤ 2 * ρ) : |x / 2| ≤ ρ ∧ |-(x / 2)| ≤ ρ := by
      obtain ⟨hl, hh⟩ := abs_le.mp hx
      have h : |x / 2| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨h, by simpa only [abs_neg] using h⟩
    refine ⟨⟨-(t / 2), -(u / 2), -(v / 2)⟩, ⟨t / 2, u / 2, v / 2⟩,
      ⟨(split ht).2, (split hu).2, (split hv).2⟩,
      ⟨(split ht).1, (split hu).1, (split hv).1⟩, ?_⟩
    exact Prod.ext (by dsimp [report, u]; ring) (by dsimp [report, u, v]; ring)

/-- Exact analog overlap criterion, with contact at the boundary included. -/
theorem commonRecord_iff_span (ρ : ℝ) (p q : ℝ × ℝ) :
    CommonRecord ρ p q ↔ cumulativeSpan (p.1 - q.1) (p.2 - q.2) ≤ 4 * ρ := by
  rw [common_iff_shift, shift_iff, show 2 * (2 * ρ) = 4 * ρ by ring]

/-- In the one-mode control, each marginal shares an actual report, while the
two-window transcript excludes the other world. -/
theorem quarter_marginals_without_joint :
    (∃ e f, Bounded (1 / 12) e ∧ Bounded (1 / 12) f ∧
      (report (1 / 4, 1 / 4) e).1 = (report (0, 0) f).1) ∧
    (∃ e f, Bounded (1 / 12) e ∧ Bounded (1 / 12) f ∧
      (report (1 / 4, 1 / 4) e).2 = (report (0, 0) f).2) ∧
    ¬CommonRecord (1 / 12) (1 / 4, 1 / 4) (0, 0) := by
  let e : EndpointErrors := ⟨1 / 16, -(1 / 16), 1 / 16⟩
  let f : EndpointErrors := ⟨-(1 / 16), 1 / 16, -(1 / 16)⟩
  have he : Bounded (1 / 12) e := by norm_num [e, Bounded]
  have hf : Bounded (1 / 12) f := by norm_num [f, Bounded]
  refine ⟨⟨e, f, he, hf, ?_⟩, ⟨f, e, hf, he, ?_⟩, ?_⟩
  · norm_num [e, f, report]
  · norm_num [e, f, report]
  · rw [commonRecord_iff_span]
    norm_num [cumulativeSpan]

/-- At equality both worlds can return the literal transcript (1/8, 1/8). -/
theorem quarter_boundary_record :
    cumulativeSpan (1 / 4) (1 / 4) = 4 * (1 / 8) ∧
    ∃ e f, Bounded (1 / 8) e ∧ Bounded (1 / 8) f ∧
      report (1 / 4, 1 / 4) e = (1 / 8, 1 / 8) ∧ report (0, 0) f = (1 / 8, 1 / 8) := by
  refine ⟨by norm_num [cumulativeSpan], ⟨1 / 8, 0, -(1 / 8)⟩, ⟨-(1 / 8), 0, 1 / 8⟩, ?_⟩
  norm_num [Bounded, report]

/-- info: 'Mhd.RestartObservationSharedEndpoints.commonRecord_iff_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commonRecord_iff_span

/-- info: 'Mhd.RestartObservationSharedEndpoints.quarter_marginals_without_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_marginals_without_joint

/-- info: 'Mhd.RestartObservationSharedEndpoints.quarter_boundary_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_boundary_record

end

end Mhd.RestartObservationSharedEndpoints
