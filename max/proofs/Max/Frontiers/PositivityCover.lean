import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four maximum-norm charts of a planar displacement

A pair of planar points `(s, t)` has the displacement `d = t - s` and the radius
`rad d = max |d.1| |d.2|`, the maximum norm. There are four closed sectors `Sector.east`,
`Sector.west`, `Sector.north`, `Sector.south`. Each has a leading coordinate `lead` of `d` (`d.1`,
`-d.1`, `d.2`, `-d.2`) and a free coordinate `free` (`d.2`, `d.2`, `d.1`, `d.1`), and `d` lies in
the closed sector, `Mem σ d`, when `free σ d ≤ lead σ d` and `-free σ d ≤ lead σ d`; these two
affine inequalities imply `0 ≤ lead σ d`. The direction with free coordinate `u` is `dir σ u`:
`(1, u)`, `(-1, u)`, `(u, 1)`, `(u, -1)`. The chart of `σ` is
`chart σ s r u = (s, s + r • dir σ u)`, read on the domain `0 ≤ r`, `|u| ≤ 1`.

On its closed sector the radius is the leading coordinate (`rad_eq_lead`), so `r = lead σ d` is an
affine function of the pair there. A chart point with `0 ≤ r` and `|u| ≤ 1` has its displacement in
the closed sector, with radius `r` (`mem_dir`). The image of the chart of `σ` on its domain is
exactly the set of pairs whose displacement lies in the closed sector (`mem_range_chart_iff`), every
displacement lies in some closed sector (`exists_mem`), and so the four charts together are onto all
pairs of real points (`chart_surjective`), with `r = rad (t - s)`. On the fiber `r = 0` every chart
sends every `(s, 0, u)` to `(s, s)` (`chart_zero`). Off that fiber the chart is injective on its
domain (`chart_injective`). Two opposite sectors meet only at `d = 0`, and two adjacent sectors meet
exactly on the tie `|d.1| = |d.2|` with the matching signs (`mem_east_north_iff` and its three
companions); the corner directions `u = ±1` of adjacent charts coincide (`dir_corner`). For pairs in
a box `[lo, hi]²` the radius is at most `hi - lo` (`rad_le_of_box`), so every such pair has a chart
preimage in the box `[0, hi - lo] × [-1, 1]` of `(r, u)` (`chart_surjective_box`).

Division by the radius. Let `f s d = ∑ k ∈ range (n + 1), fs k s d` where `fs k s` is homogeneous of
degree `K + k` in `d`, that is `fs k s (c • d) = c ^ (K + k) * fs k s d` for every real `c`, so that
every term of degree below `K` in `d` is absent. Then on every chart
`f s (r • dir σ u) = r ^ K * quotient fs s r (dir σ u)` with
`quotient fs s r w = ∑ k ∈ range (n + 1), r ^ k * fs k s w` (`radial_division`), a polynomial in
`r`, and at `r = 0` the quotient is `fs 0 s (dir σ u)`, the lowest normal part in the chart
direction (`quotient_zero`). Hence the quotient is positive at `(s, 0, u)` exactly when
`fs 0 s (dir σ u)` is (`quotient_zero_pos_iff`), and a lower bound `m` for it on the face `r = 0` of
a chart bounds `fs 0 s` below by `m` in every chart direction (`le_lowest_of_le_quotient`).

Eight boxes. `InK x` is `1/4 ≤ x ≤ 3/4`, and `K × K` is the set of pairs with all four coordinates
in `InK`. `slot neg w a` is the coordinate pair `(1/4 + a (1/2 - w), 1/4 + w + a (1/2 - w))` for
`neg = false` and `(1/4 + w + a (1/2 - w), 1/4 + a (1/2 - w))` for `neg = true`. For a box
`(i, ε, σ)` of three Booleans and `(R, v, a₁, a₂)`, `boxMap` puts `slot ε (R / 2)` on the leading
coordinate, the first when `i = false` and the second when `i = true`, and `slot σ (R * v / 2)` on
the other, with `a₁` and `a₂` for the first and second coordinates; the sign of the free coordinate
is the flag `σ`, so `v = |u| ∈ [0, 1]`. Every point of `[0, 1]^4` in each box maps into `K × K`
(`boxMap_mem`), and every pair in `K × K` is the image of a point of `[0, 1]^4` in one of the eight
boxes (`boxMap_surj`), including the pairs where an interval of `s` has length zero (`slot_surj`,
with `a = 0`).
-/

namespace Max.PositivityCover

set_option autoImplicit false

/-- The four closed sectors of the maximum norm. -/
inductive Sector
  | east
  | west
  | north
  | south
  deriving DecidableEq

namespace Sector

/-- The direction with free coordinate `u`: `(1, u)`, `(-1, u)`, `(u, 1)`, `(u, -1)` for east, west,
north, south. -/
def dir : Sector → ℝ → ℝ × ℝ
  | east, u => (1, u)
  | west, u => (-1, u)
  | north, u => (u, 1)
  | south, u => (u, -1)

/-- The leading coordinate of `d`: `d.1`, `-d.1`, `d.2`, `-d.2` for east, west, north, south. -/
def lead : Sector → ℝ × ℝ → ℝ
  | east, d => d.1
  | west, d => -d.1
  | north, d => d.2
  | south, d => -d.2

/-- The free coordinate of `d`: `d.2` for east and west, `d.1` for north and south. -/
def free : Sector → ℝ × ℝ → ℝ
  | east, d => d.2
  | west, d => d.2
  | north, d => d.1
  | south, d => d.1

/-- `d` lies in the closed sector: `free σ d ≤ lead σ d` and `-free σ d ≤ lead σ d`. -/
def Mem (σ : Sector) (d : ℝ × ℝ) : Prop := σ.free d ≤ σ.lead d ∧ -σ.free d ≤ σ.lead d

/-- The chart `(s, r, u) ↦ (s, s + r • dir σ u)`, for all real `s`, `r`, `u`; its domain is
`0 ≤ r`, `|u| ≤ 1`. -/
def chart (σ : Sector) (s : ℝ × ℝ) (r u : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := (s, s + r • σ.dir u)

end Sector

open Sector

/-- The maximum norm `max |d.1| |d.2|`. -/
noncomputable def rad (d : ℝ × ℝ) : ℝ := max |d.1| |d.2|

theorem lead_nonneg {σ : Sector} {d : ℝ × ℝ} (h : σ.Mem d) : 0 ≤ σ.lead d := by
  obtain ⟨h1, h2⟩ := h
  linarith

private theorem max_abs_of {a b : ℝ} (h1 : b ≤ a) (h2 : -b ≤ a) :
    max |a| |b| = a ∧ max |b| |a| = a := by
  have ha : |a| = a := abs_of_nonneg (by linarith)
  have hb : |b| ≤ a := abs_le.2 ⟨by linarith, h1⟩
  rw [ha]
  exact ⟨max_eq_left hb, max_eq_right hb⟩

/-- On its closed sector the radius is the leading coordinate. -/
theorem rad_eq_lead {σ : Sector} {d : ℝ × ℝ} (h : σ.Mem d) : rad d = σ.lead d := by
  obtain ⟨h1, h2⟩ := h
  cases σ <;> simp only [lead, free] at h1 h2 ⊢ <;> unfold rad
  · exact (max_abs_of h1 h2).1
  · rw [← abs_neg d.1]
    exact (max_abs_of h1 h2).1
  · exact (max_abs_of h1 h2).2
  · rw [← abs_neg d.2]
    exact (max_abs_of h1 h2).2

/-- A chart displacement with `0 ≤ r` and `|u| ≤ 1` lies in the closed sector and has radius `r`. -/
theorem mem_dir {σ : Sector} {r u : ℝ} (hr : 0 ≤ r) (hu : |u| ≤ 1) :
    σ.Mem (r • σ.dir u) ∧ rad (r • σ.dir u) = r := by
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have mem : σ.Mem (r • σ.dir u) := by
    cases σ <;> simp only [Mem, lead, free, dir, Prod.smul_mk, smul_eq_mul] <;>
      constructor <;> nlinarith
  refine ⟨mem, ?_⟩
  rw [rad_eq_lead mem]
  cases σ <;> simp [lead, dir]

/-- Every displacement lies in some closed sector. -/
theorem exists_mem (d : ℝ × ℝ) : ∃ σ : Sector, σ.Mem d := by
  rcases le_total |d.2| |d.1| with h | h
  · rcases le_total 0 d.1 with h1 | h1
    · refine ⟨east, ?_⟩
      have := abs_le.1 (h.trans (abs_of_nonneg h1).le)
      exact ⟨by simp only [lead, free]; linarith, by simp only [lead, free]; linarith⟩
    · refine ⟨west, ?_⟩
      have := abs_le.1 (h.trans (abs_of_nonpos h1).le)
      exact ⟨by simp only [lead, free]; linarith, by simp only [lead, free]; linarith⟩
  · rcases le_total 0 d.2 with h2 | h2
    · refine ⟨north, ?_⟩
      have := abs_le.1 (h.trans (abs_of_nonneg h2).le)
      exact ⟨by simp only [lead, free]; linarith, by simp only [lead, free]; linarith⟩
    · refine ⟨south, ?_⟩
      have := abs_le.1 (h.trans (abs_of_nonpos h2).le)
      exact ⟨by simp only [lead, free]; linarith, by simp only [lead, free]; linarith⟩

/-- On its closed sector, `d = rad d • dir σ u` with `u = free σ d / rad d` when `rad d ≠ 0`, and
`u = 0` when `rad d = 0`; that `u` has `|u| ≤ 1`. -/
theorem eq_smul_dir {σ : Sector} {d : ℝ × ℝ} (h : σ.Mem d) :
    ∃ u, |u| ≤ 1 ∧ d = rad d • σ.dir u := by
  have hr := rad_eq_lead h
  obtain ⟨h1, h2⟩ := h
  by_cases h0 : σ.lead d = 0
  · refine ⟨0, by simp, ?_⟩
    have hf : σ.free d = 0 := by linarith
    rw [hr, h0]
    cases σ <;> simp only [lead, free] at h0 hf <;> ext <;> simp [dir] <;> linarith
  · have pos : 0 < σ.lead d := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    refine ⟨σ.free d / σ.lead d, ?_, ?_⟩
    · rw [abs_le]
      constructor
      · rw [le_div_iff₀ pos]; linarith
      · rw [div_le_iff₀ pos]; linarith
    · rw [hr]
      have hne := pos.ne'
      cases σ <;> simp only [lead, free] at pos hne ⊢ <;> ext <;> simp [dir] <;>
        first
        | (have h' := neg_ne_zero.mp hne; field_simp)
        | field_simp

/-- The exact image of a chart on its domain: the pairs whose displacement lies in the closed
sector. -/
theorem mem_range_chart_iff (σ : Sector) (s s' t : ℝ × ℝ) :
    (∃ r u : ℝ, 0 ≤ r ∧ |u| ≤ 1 ∧ σ.chart s r u = (s', t)) ↔ s' = s ∧ σ.Mem (t - s) := by
  constructor
  · rintro ⟨r, u, hr, hu, h⟩
    simp only [chart, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simpa using (mem_dir (σ := σ) hr hu).1
  · rintro ⟨rfl, h⟩
    obtain ⟨u, hu, hd⟩ := eq_smul_dir h
    refine ⟨rad (t - s'), u, le_max_of_le_left (abs_nonneg _), hu, ?_⟩
    rw [chart, ← hd]
    simp

/-- The four charts are onto all pairs of real points, with `r = rad (t - s)`. -/
theorem chart_surjective (s t : ℝ × ℝ) :
    ∃ (σ : Sector) (r u : ℝ), 0 ≤ r ∧ |u| ≤ 1 ∧ r = rad (t - s) ∧ σ.chart s r u = (s, t) := by
  obtain ⟨σ, h⟩ := exists_mem (t - s)
  obtain ⟨r, u, hr, hu, hc⟩ := ((mem_range_chart_iff σ s s t).2 ⟨rfl, h⟩)
  refine ⟨σ, r, u, hr, hu, ?_, hc⟩
  simp only [chart, Prod.mk.injEq] at hc
  have : t - s = r • σ.dir u := by rw [← hc.2]; simp
  rw [this, (mem_dir hr hu).2]

/-- The fiber `r = 0`: every chart sends `(s, 0, u)` to `(s, s)`, for every `u`. -/
theorem chart_zero (σ : Sector) (s : ℝ × ℝ) (u : ℝ) : σ.chart s 0 u = (s, s) := by
  cases σ <;> simp [chart, dir, Prod.smul_mk]

/-- On its domain a chart determines `r`, and `u` when `r ≠ 0`. -/
theorem chart_injective {σ : Sector} {s s' : ℝ × ℝ} {r r' u u' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) (h : σ.chart s r u = σ.chart s' r' u') :
    s = s' ∧ r = r' ∧ (r ≠ 0 → u = u') := by
  simp only [chart, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hd : r • σ.dir u = r' • σ.dir u' := add_left_cancel h
  have hrr : r = r' := by
    rw [← (mem_dir (σ := σ) hr hu).2, ← (mem_dir (σ := σ) hr' hu').2, hd]
  refine ⟨rfl, hrr, fun h0 => ?_⟩
  subst hrr
  cases σ <;> simp only [dir, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hd <;>
    first
    | exact mul_left_cancel₀ h0 hd.2
    | exact mul_left_cancel₀ h0 hd.1

/-- Opposite sectors meet only at `d = 0`. -/
theorem mem_east_west_iff (d : ℝ × ℝ) : east.Mem d ∧ west.Mem d ↔ d = 0 := by
  simp only [Mem, lead, free]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    ext <;> simp <;> linarith
  · rintro rfl
    simp

theorem mem_north_south_iff (d : ℝ × ℝ) : north.Mem d ∧ south.Mem d ↔ d = 0 := by
  simp only [Mem, lead, free]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    ext <;> simp <;> linarith
  · rintro rfl
    simp

/-- Adjacent sectors meet exactly on a tie: east and north on `d.1 = d.2 ≥ 0`. -/
theorem mem_east_north_iff (d : ℝ × ℝ) : east.Mem d ∧ north.Mem d ↔ d.1 = d.2 ∧ 0 ≤ d.1 := by
  simp only [Mem, lead, free]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem mem_east_south_iff (d : ℝ × ℝ) : east.Mem d ∧ south.Mem d ↔ d.1 = -d.2 ∧ 0 ≤ d.1 := by
  simp only [Mem, lead, free]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem mem_west_north_iff (d : ℝ × ℝ) : west.Mem d ∧ north.Mem d ↔ -d.1 = d.2 ∧ 0 ≤ d.2 := by
  simp only [Mem, lead, free]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem mem_west_south_iff (d : ℝ × ℝ) : west.Mem d ∧ south.Mem d ↔ d.1 = d.2 ∧ d.1 ≤ 0 := by
  simp only [Mem, lead, free]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The corner directions are shared by adjacent charts. -/
theorem dir_corner :
    east.dir 1 = north.dir 1 ∧ east.dir (-1) = south.dir 1 ∧ west.dir 1 = north.dir (-1) ∧
      west.dir (-1) = south.dir (-1) := by
  simp [dir]

/-- In a box `[lo, hi]²` the radius of a pair is at most `hi - lo`. -/
theorem rad_le_of_box {lo hi : ℝ} {s t : ℝ × ℝ} (hs1 : lo ≤ s.1 ∧ s.1 ≤ hi)
    (hs2 : lo ≤ s.2 ∧ s.2 ≤ hi) (ht1 : lo ≤ t.1 ∧ t.1 ≤ hi) (ht2 : lo ≤ t.2 ∧ t.2 ≤ hi) :
    rad (t - s) ≤ hi - lo := by
  unfold rad
  refine max_le ?_ ?_ <;> rw [abs_le] <;> simp only [Prod.fst_sub, Prod.snd_sub] <;>
    constructor <;> linarith

/-- Every pair in a box `[lo, hi]²` is a chart point with `0 ≤ r ≤ hi - lo` and `|u| ≤ 1`. -/
theorem chart_surjective_box {lo hi : ℝ} {s t : ℝ × ℝ} (hs1 : lo ≤ s.1 ∧ s.1 ≤ hi)
    (hs2 : lo ≤ s.2 ∧ s.2 ≤ hi) (ht1 : lo ≤ t.1 ∧ t.1 ≤ hi) (ht2 : lo ≤ t.2 ∧ t.2 ≤ hi) :
    ∃ (σ : Sector) (r u : ℝ), 0 ≤ r ∧ r ≤ hi - lo ∧ |u| ≤ 1 ∧ σ.chart s r u = (s, t) := by
  obtain ⟨σ, r, u, hr, hu, rfl, hc⟩ := chart_surjective s t
  exact ⟨σ, _, u, hr, rad_le_of_box hs1 hs2 ht1 ht2, hu, hc⟩

/-! ## Division by the radius -/

/-- `g` is homogeneous of degree `k`: `g (c • d) = c ^ k * g d` for every real `c` and `d`. -/
def Homogeneous (k : ℕ) (g : ℝ × ℝ → ℝ) : Prop := ∀ (c : ℝ) (d : ℝ × ℝ), g (c • d) = c ^ k * g d

/-- The quotient `∑ k ∈ range (n + 1), r ^ k * fs k s w`, for all inputs. -/
def quotient (n : ℕ) (fs : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ) (s : ℝ × ℝ) (r : ℝ) (w : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), r ^ k * fs k s w

/-- Division by the radius: if `fs k s` is homogeneous of degree `K + k` in the displacement for
every `k ≤ n`, then at every chart point `∑ fs k s (r • dir σ u) = r ^ K * quotient`. -/
theorem radial_division {K n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ} {s : ℝ × ℝ}
    (hom : ∀ k ≤ n, Homogeneous (K + k) (fs k s)) (σ : Sector) (r u : ℝ) :
    ∑ k ∈ Finset.range (n + 1), fs k s (r • σ.dir u) = r ^ K * quotient n fs s r (σ.dir u) := by
  rw [quotient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hom k (by simpa [Nat.lt_succ_iff] using hk), pow_add]
  ring

/-- At `r = 0` the quotient is the lowest normal part `fs 0 s w`. -/
theorem quotient_zero (n : ℕ) (fs : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ) (s w : ℝ × ℝ) :
    quotient n fs s 0 w = fs 0 s w := by
  rw [quotient, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

/-- The quotient is positive at `(s, 0, u)` exactly when the lowest normal part is positive in the
chart direction `dir σ u`. -/
theorem quotient_zero_pos_iff (n : ℕ) (fs : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ) (s : ℝ × ℝ) (σ : Sector)
    (u : ℝ) : 0 < quotient n fs s 0 (σ.dir u) ↔ 0 < fs 0 s (σ.dir u) := by
  rw [quotient_zero]

/-- A lower bound `m` for the quotient on the face `r = 0` of a chart bounds the lowest normal
part below by `m` in every chart direction. -/
theorem le_lowest_of_le_quotient {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ} {s : ℝ × ℝ} {σ : Sector}
    {m : ℝ} (h : ∀ u, |u| ≤ 1 → m ≤ quotient n fs s 0 (σ.dir u)) (u : ℝ) (hu : |u| ≤ 1) :
    m ≤ fs 0 s (σ.dir u) := by
  simpa [quotient_zero] using h u hu

/-! ## Eight boxes -/

/-- `1/4 ≤ x ≤ 3/4`. -/
def InK (x : ℝ) : Prop := 1 / 4 ≤ x ∧ x ≤ 3 / 4

/-- One coordinate of a box map, for all real inputs: `(1/4 + a (1/2 - w), 1/4 + w + a (1/2 - w))`
when `neg = false`, so that `t = s + w`, and `(1/4 + w + a (1/2 - w), 1/4 + a (1/2 - w))` when
`neg = true`, so that `t = s - w`. -/
noncomputable def slot (neg : Bool) (w a : ℝ) : ℝ × ℝ :=
  if neg then (1 / 4 + w + a * (1 / 2 - w), 1 / 4 + a * (1 / 2 - w))
  else (1 / 4 + a * (1 / 2 - w), 1 / 4 + w + a * (1 / 2 - w))

theorem slot_mem (neg : Bool) {w a : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1 / 2) (ha : 0 ≤ a)
    (ha' : a ≤ 1) : InK (slot neg w a).1 ∧ InK (slot neg w a).2 := by
  have h1 : 0 ≤ a * (1 / 2 - w) := mul_nonneg ha (by linarith)
  have h2 : a * (1 / 2 - w) ≤ 1 / 2 - w := by nlinarith
  cases neg <;> simp only [slot, InK, Bool.false_eq_true, if_false, if_true] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Every coordinate pair `s`, `t` in `[1/4, 3/4]` with `t - s = -w` (`neg = true`) or `t - s = w`
(`neg = false`) is `slot neg w a` for some `a ∈ [0, 1]`, for every real `w`; when `w = 1/2` the
interval of `s` has length zero and `a = 0` serves. -/
theorem slot_surj (neg : Bool) {w s t : ℝ} (hs : InK s) (ht : InK t)
    (hd : t - s = if neg then -w else w) : ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ slot neg w a = (s, t) := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  cases neg <;> simp only [Bool.false_eq_true, if_false, if_true] at hd
  · rcases eq_or_lt_of_le (show w ≤ 1 / 2 by linarith) with h | h
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      simp only [slot, Bool.false_eq_true, if_false, Prod.mk.injEq]
      constructor <;> linarith
    · refine ⟨(s - 1 / 4) / (1 / 2 - w), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      simp only [slot, Bool.false_eq_true, if_false, Prod.mk.injEq]
      rw [div_mul_cancel₀ _ (by linarith)]
      constructor <;> linarith
  · rcases eq_or_lt_of_le (show w ≤ 1 / 2 by linarith) with h | h
    · refine ⟨0, le_rfl, by norm_num, ?_⟩
      simp only [slot, if_true, Prod.mk.injEq]
      constructor <;> linarith
    · refine ⟨(s - 1 / 4 - w) / (1 / 2 - w), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      simp only [slot, if_true, Prod.mk.injEq]
      rw [div_mul_cancel₀ _ (by linarith)]
      constructor <;> linarith

/-- The box map of the box `(i, ε, σ)`, for all real `R`, `v`, `a₁`, `a₂`: the leading
coordinate, the first when `i = false` and the second when `i = true`, is `slot ε (R / 2)`, and the
other is `slot σ (R * v / 2)`, with `a₁`, `a₂` for the first and the second coordinate. -/
noncomputable def boxMap (i ε σ : Bool) (R v a₁ a₂ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let p₁ := slot (if i then σ else ε) (if i then R * v / 2 else R / 2) a₁
  let p₂ := slot (if i then ε else σ) (if i then R / 2 else R * v / 2) a₂
  ((p₁.1, p₂.1), (p₁.2, p₂.2))

/-- Every point of `[0, 1]^4` in each of the eight boxes maps into `K × K`. -/
theorem boxMap_mem (i ε σ : Bool) {R v a₁ a₂ : ℝ} (hR : 0 ≤ R ∧ R ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ 1) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ 1) :
    InK (boxMap i ε σ R v a₁ a₂).1.1 ∧ InK (boxMap i ε σ R v a₁ a₂).1.2 ∧
      InK (boxMap i ε σ R v a₁ a₂).2.1 ∧ InK (boxMap i ε σ R v a₁ a₂).2.2 := by
  have hl0 : 0 ≤ R / 2 := by linarith
  have hl1 : R / 2 ≤ 1 / 2 := by linarith
  have hf0 : 0 ≤ R * v / 2 := by have := mul_nonneg hR.1 hv.1; linarith
  have hf1 : R * v / 2 ≤ 1 / 2 := by nlinarith
  cases i
  · have m₁ := slot_mem ε hl0 hl1 ha₁.1 ha₁.2
    have m₂ := slot_mem σ hf0 hf1 ha₂.1 ha₂.2
    simp only [boxMap, Bool.false_eq_true, if_false]
    exact ⟨m₁.1, m₂.1, m₁.2, m₂.2⟩
  · have m₁ := slot_mem σ hf0 hf1 ha₁.1 ha₁.2
    have m₂ := slot_mem ε hl0 hl1 ha₂.1 ha₂.2
    simp only [boxMap, if_true]
    exact ⟨m₁.1, m₂.1, m₁.2, m₂.2⟩

private theorem radius_split {dl df : ℝ} (h : |df| ≤ |dl|) (hl : |dl| ≤ 1 / 2) :
    ∃ R v : ℝ, (0 ≤ R ∧ R ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧ R / 2 = |dl| ∧ R * v / 2 = |df| := by
  by_cases h0 : dl = 0
  · have : |df| = 0 := le_antisymm (by simpa [h0] using h) (abs_nonneg _)
    refine ⟨0, 0, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, by simp [h0], by simp [this]⟩
  · have pos : 0 < |dl| := abs_pos.2 h0
    refine ⟨2 * |dl|, |df| / |dl|, ⟨by positivity, by linarith⟩,
      ⟨by positivity, (div_le_one pos).2 h⟩, by ring, ?_⟩
    field_simp

private theorem signed_abs (d : ℝ) : d = if decide (d < 0) then -|d| else |d| := by
  by_cases h : d < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.1 h)]

private theorem abs_sub_le_half {x y : ℝ} (hx : InK x) (hy : InK y) : |y - x| ≤ 1 / 2 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [abs_le]
  constructor <;> linarith

/-- Every pair in `K × K` is the image of a point of `[0, 1]^4` in one of the eight boxes. -/
theorem boxMap_surj {s t : ℝ × ℝ} (hs1 : InK s.1) (hs2 : InK s.2) (ht1 : InK t.1)
    (ht2 : InK t.2) :
    ∃ (i ε σ : Bool) (R v a₁ a₂ : ℝ), (0 ≤ R ∧ R ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧
      (0 ≤ a₁ ∧ a₁ ≤ 1) ∧ (0 ≤ a₂ ∧ a₂ ≤ 1) ∧ boxMap i ε σ R v a₁ a₂ = (s, t) := by
  have b1 := abs_sub_le_half hs1 ht1
  have b2 := abs_sub_le_half hs2 ht2
  rcases le_total |t.2 - s.2| |t.1 - s.1| with h | h
  · obtain ⟨R, v, hR, hv, hw1, hw2⟩ := radius_split h b1
    obtain ⟨a₁, ha₁, ha₁', e₁⟩ := slot_surj (decide (t.1 - s.1 < 0)) hs1 ht1
      (w := R / 2) (by rw [hw1]; exact signed_abs _)
    obtain ⟨a₂, ha₂, ha₂', e₂⟩ := slot_surj (decide (t.2 - s.2 < 0)) hs2 ht2
      (w := R * v / 2) (by rw [hw2]; exact signed_abs _)
    refine ⟨false, decide (t.1 - s.1 < 0), decide (t.2 - s.2 < 0), R, v, a₁, a₂, hR, hv,
      ⟨ha₁, ha₁'⟩, ⟨ha₂, ha₂'⟩, ?_⟩
    simp only [boxMap, Bool.false_eq_true, if_false, e₁, e₂]
  · obtain ⟨R, v, hR, hv, hw2, hw1⟩ := radius_split h b2
    obtain ⟨a₁, ha₁, ha₁', e₁⟩ := slot_surj (decide (t.1 - s.1 < 0)) hs1 ht1
      (w := R * v / 2) (by rw [hw1]; exact signed_abs _)
    obtain ⟨a₂, ha₂, ha₂', e₂⟩ := slot_surj (decide (t.2 - s.2 < 0)) hs2 ht2
      (w := R / 2) (by rw [hw2]; exact signed_abs _)
    refine ⟨true, decide (t.2 - s.2 < 0), decide (t.1 - s.1 < 0), R, v, a₁, a₂, hR, hv,
      ⟨ha₁, ha₁'⟩, ⟨ha₂, ha₂'⟩, ?_⟩
    simp only [boxMap, if_true, e₁, e₂]

end Max.PositivityCover

/-- info: 'Max.PositivityCover.chart_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCover.chart_surjective

/-- info: 'Max.PositivityCover.mem_range_chart_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCover.mem_range_chart_iff

/-- info: 'Max.PositivityCover.chart_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCover.chart_injective

/-- info: 'Max.PositivityCover.chart_surjective_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCover.chart_surjective_box

/-- info: 'Max.PositivityCover.boxMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCover.boxMap_mem

/-- info: 'Max.PositivityCover.boxMap_surj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCover.boxMap_surj

/-- info: 'Max.PositivityCover.radial_division' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityCover.radial_division
