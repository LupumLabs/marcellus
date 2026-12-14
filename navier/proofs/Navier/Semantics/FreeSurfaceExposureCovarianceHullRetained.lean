import Navier.Semantics.FreeSurfaceExposureCovarianceHullJoint

/-! Ladder D, the consistent set with a retained bound `v ≤ V`. Emptiness reduces to one
dimension: `K_V` is nonempty iff `0 ≤ V`, the witness is ordered, and some `b ∈ B` has
`F(b) = dist(A b, C)² + V b² ≤ V d₁` and `b² ≤ d₁` (`existsV_iff`; the last conjunct follows
from the test when `V > 0`). On each half of `B` the test at the ends, `0`, the two kinks and
the two branch vertices is exact. `RetainedNonempty` performs every check on its own words and
is exact on every witness (`existsV_iff_candidates`). The evaluation that intersects the free
hull with the joint hull of the two-stage box is sound for every `V`. D16: convexity of the
slice infimum. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceHull

open Set FreeSurfaceExposureCovariance

set_option autoImplicit false

noncomputable section

/-! ### One-dimensional reduction -/

namespace Witness

variable (w : Witness)

/-- `dist(A b, C)`: the distance from `0` to the slice `[c₀ - max(A b), c₁ - min(A b)]`. -/
def crossGap (b : ℝ) : ℝ := max 0 (max (w.crossLow b) (-w.crossHigh b))

/-- `F(b) = dist(A b, C)² + V b²`. -/
def retainedTest (V b : ℝ) : ℝ := w.crossGap b ^ 2 + V * b ^ 2

variable {w}

theorem crossLow_le_crossHigh (hC : w.cLo ≤ w.cHi) (b : ℝ) :
    w.crossLow b ≤ w.crossHigh b := by
  unfold crossLow crossHigh
  linarith [min_le_max (a := w.aLo * b) (b := w.aHi * b)]

theorem crossGap_le_abs {b m : ℝ} (hm : m ∈ Icc (w.crossLow b) (w.crossHigh b)) :
    w.crossGap b ≤ |m| :=
  max_le (abs_nonneg m) (max_le (hm.1.trans (le_abs_self m)) (by linarith [neg_abs_le m, hm.2]))

theorem crossGap_attained (hC : w.cLo ≤ w.cHi) (b : ℝ) :
    max (w.crossLow b) (min 0 (w.crossHigh b)) ∈ Icc (w.crossLow b) (w.crossHigh b) ∧
      max (w.crossLow b) (min 0 (w.crossHigh b)) ^ 2 = w.crossGap b ^ 2 := by
  have hlh := crossLow_le_crossHigh hC b
  refine ⟨⟨le_max_left _ _, max_le hlh (min_le_right _ _)⟩, ?_⟩
  unfold crossGap
  rcases le_total 0 (w.crossLow b) with h1 | h1
  · rw [min_eq_left (h1.trans hlh), max_eq_left h1, max_eq_right (le_max_of_le_left h1),
      max_eq_left (by linarith)]
  · rcases le_total 0 (w.crossHigh b) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, max_eq_left (max_le h1 (by linarith))]
    · rw [min_eq_right h2, max_eq_right (by linarith : w.crossLow b ≤ w.crossHigh b),
        max_eq_right (le_max_of_le_right (by linarith)), max_eq_right (by linarith)]
      ring

/-- T4: `K_V` is nonempty iff `0 ≤ V`, the witness is ordered, and `F(b) ≤ V d₁`, `b² ≤ d₁`
for some `b ∈ B`. No hypothesis on the words. -/
theorem existsV_iff {V : ℝ} :
    (∃ a b c d v, w.ConsistentV V a b c d v) ↔
      0 ≤ V ∧ w.Ordered ∧
        ∃ b ∈ Icc w.bLo w.bHi, w.retainedTest V b ≤ V * w.dHi ∧ b ^ 2 ≤ w.dHi := by
  constructor
  · rintro ⟨a, b, c, d, v, ⟨⟨⟨ha, hb, hc, hd⟩, hadm⟩, hv⟩⟩
    have hA : w.aLo ≤ w.aHi := ha.1.trans ha.2
    have hC : w.cLo ≤ w.cHi := hc.1.trans hc.2
    have hV : 0 ≤ V := hadm.retained.trans hv
    obtain ⟨hm, -⟩ := (w.slice_iff (b := b) hA hC).mp ⟨a, c, d, ha, hc, hd, rfl, rfl⟩
    have hg := crossGap_le_abs hm
    have hg0 : 0 ≤ w.crossGap b := le_max_left _ _
    have hsq : w.crossGap b ^ 2 ≤ (c - a * b) ^ 2 := by
      rw [← sq_abs (c - a * b)]; exact pow_le_pow_left₀ hg0 hg 2
    have hcs := hadm.cauchySchwarz
    have ht := hadm.omitted
    have hvt : v * (d - b ^ 2) ≤ V * (w.dHi - b ^ 2) :=
      mul_le_mul hv (by linarith [hd.2]) ht hV
    refine ⟨hV, ⟨hA, hb.1.trans hb.2, hC, hd.1.trans hd.2⟩, b, hb, ?_, by linarith [hd.2]⟩
    unfold retainedTest
    nlinarith
  · rintro ⟨hV, ⟨hA, hB, hC, hD⟩, b, hb, hF, hbd⟩
    unfold retainedTest at hF
    obtain ⟨hm, hm2⟩ := crossGap_attained hC b
    set m := max (w.crossLow b) (min 0 (w.crossHigh b))
    obtain ⟨a, c, d, ha, hc, hd, hcm, hdt⟩ :=
      (w.slice_iff (b := b) (m := m) (t := w.dHi - b ^ 2) hA hC).mpr
        ⟨hm, ⟨by linarith, le_rfl⟩⟩
    refine ⟨a, b, c, d, V, ⟨⟨⟨ha, hb, hc, hd⟩, hV, by linarith, ?_⟩, le_rfl⟩⟩
    rw [hcm, hdt, hm2]
    nlinarith

end Witness

/-! ### Candidates on an interval -/

/-- `{b ∈ [x, y] | k b ≤ c}` lies in `[clipLo, clipHi]` (`clip_mem`), with equality when
`k ≠ 0` or `0 ≤ c`. At `k = 0` the endpoints are unchanged, so for `c < 0` the interval is
`[x, y]` while the set is empty: `k = 0`, `c = -1`, `x = 0`, `y = 1`. `clip_sub` therefore takes
a witness of the inequality. -/
def clipLo (k c x : ℝ) : ℝ := if k < 0 then max x (c / k) else x

def clipHi (k c y : ℝ) : ℝ := if 0 < k then min y (c / k) else y

theorem clip_mem {k c x y b : ℝ} (hb : b ∈ Icc x y) (hkb : k * b ≤ c) :
    b ∈ Icc (clipLo k c x) (clipHi k c y) := by
  unfold clipLo clipHi
  constructor
  · split_ifs with h
    · exact max_le hb.1 ((div_le_iff_of_neg h).mpr (by linarith))
    · exact hb.1
  · split_ifs with h
    · exact le_min hb.2 ((le_div_iff₀ h).mpr (by linarith))
    · exact hb.2

theorem clip_sub {k c x y b z : ℝ} (hkb : k * b ≤ c)
    (hz : z ∈ Icc (clipLo k c x) (clipHi k c y)) : z ∈ Icc x y ∧ k * z ≤ c := by
  unfold clipLo clipHi at hz
  obtain ⟨h1, h2⟩ := hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · split_ifs at h1 with h
    · exact (le_max_left _ _).trans h1
    · exact h1
  · split_ifs at h2 with h
    · exact h2.trans (min_le_left _ _)
    · exact h2
  · rcases lt_trichotomy k 0 with h | h | h
    · rw [if_pos h] at h1
      have := (div_le_iff_of_neg h).mp ((le_max_right _ _).trans h1)
      linarith
    · rw [h]; rw [h] at hkb; linarith
    · rw [if_pos h] at h2
      have := (le_div_iff₀ h).mp (h2.trans (min_le_right _ _))
      linarith

theorem clipLo_cases (k c x : ℝ) : clipLo k c x = x ∨ clipLo k c x = c / k := by
  unfold clipLo; split_ifs
  · exact max_choice _ _
  · exact Or.inl rfl

theorem clipHi_cases (k c y : ℝ) : clipHi k c y = y ∨ clipHi k c y = c / k := by
  unfold clipHi; split_ifs
  · exact min_choice _ _
  · exact Or.inl rfl

/-- The clamp is the nearest point of `[x, y]`. -/
theorem clamp_sq_le {x y v b : ℝ} (hb : b ∈ Icc x y) : (clampTo x y v - v) ^ 2 ≤ (b - v) ^ 2 := by
  have hxy : x ≤ y := hb.1.trans hb.2
  unfold clampTo
  rcases le_total v y with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total x v with h2 | h2
    · rw [max_eq_right h2, sub_self]; nlinarith [sq_nonneg (b - v)]
    · rw [max_eq_left h2]; nlinarith [hb.1]
  · rw [min_eq_right h1, max_eq_right hxy]; nlinarith [hb.2]

/-- The branch `(c - k z)² + V z²`, vertex `c k / (k² + V)`. -/
def branch (V c k z : ℝ) : ℝ := (c - k * z) ^ 2 + V * z ^ 2

def vertex (V c k : ℝ) : ℝ := c * k / (k ^ 2 + V)

theorem branch_clamp_le {V c k x y b : ℝ} (hV : 0 < V) (hb : b ∈ Icc x y) :
    branch V c k (clampTo x y (vertex V c k)) ≤ branch V c k b := by
  have hα : 0 < k ^ 2 + V := by positivity
  have key : ∀ z, branch V c k z = (k ^ 2 + V) * (z - vertex V c k) ^ 2 +
      (c ^ 2 - (c * k) ^ 2 / (k ^ 2 + V)) := fun z => by
    unfold branch vertex; field_simp; ring
  rw [key, key]
  have := clamp_sq_le (v := vertex V c k) hb
  nlinarith

/-- `F` on a half: `max(0, c₁ - k₁ z, k₂ z - c₂)² + V z²`. -/
def halfTest (V c1 k1 c2 k2 z : ℝ) : ℝ := max 0 (max (c1 - k1 * z) (k2 * z - c2)) ^ 2 + V * z ^ 2

/-- The candidates on a half `[lo, hi]`: ends, `0`, kinks, vertices. -/
def HalfCandidate (V c1 k1 c2 k2 lo hi z : ℝ) : Prop :=
  z = lo ∨ z = hi ∨ z = 0 ∨ z = c1 / k1 ∨ z = c2 / k2 ∨ z = vertex V c1 k1 ∨ z = vertex V c2 k2

/-- On a half, a point with zero gap has a candidate with zero gap no farther from `0`. -/
theorem zero_gap_candidate {V c1 k1 c2 k2 lo hi b : ℝ} (hb : b ∈ Icc lo hi)
    (h1 : c1 - k1 * b ≤ 0) (h2 : k2 * b - c2 ≤ 0) :
    ∃ z, HalfCandidate V c1 k1 c2 k2 lo hi z ∧ z ∈ Icc lo hi ∧ c1 - k1 * z ≤ 0 ∧
      k2 * z - c2 ≤ 0 ∧ z ^ 2 ≤ b ^ 2 := by
  have hk1 : (-k1) * b ≤ -c1 := by linarith
  have hk2 : k2 * b ≤ c2 := by linarith
  set x' := clipLo (-k1) (-c1) lo
  set y' := clipHi (-k1) (-c1) hi
  have hbJ' := clip_mem hb hk1
  set x := clipLo k2 c2 x'
  set y := clipHi k2 c2 y'
  have hbJ := clip_mem hbJ' hk2
  set z := clampTo x y 0
  have hzJ : z ∈ Icc x y := clampTo_mem (hbJ.1.trans hbJ.2) _
  obtain ⟨hzJ', hkz2⟩ := clip_sub hk2 hzJ
  obtain ⟨hzI, hkz1⟩ := clip_sub hk1 hzJ'
  have hle : (z - 0) ^ 2 ≤ (b - 0) ^ 2 := clamp_sq_le hbJ
  refine ⟨z, ?_, hzI, by linarith, by linarith, by simpa using hle⟩
  have hdiv : -c1 / -k1 = c1 / k1 := neg_div_neg_eq _ _
  rcases clampTo_cases x y 0 with h | h | h <;> simp only [z, h]
  · rcases clipLo_cases k2 c2 x' with h' | h' <;> simp only [x, h']
    · rcases clipLo_cases (-k1) (-c1) lo with h'' | h'' <;> simp only [x', h'', hdiv] <;>
        unfold HalfCandidate <;> tauto
    · unfold HalfCandidate; tauto
  · unfold HalfCandidate; tauto
  · rcases clipHi_cases k2 c2 y' with h' | h' <;> simp only [y, h']
    · rcases clipHi_cases (-k1) (-c1) hi with h'' | h'' <;> simp only [y', h'', hdiv] <;>
        unfold HalfCandidate <;> tauto
    · unfold HalfCandidate; tauto

/-- T4, exactness of the candidate test on a half where the two gaps never overlap. -/
theorem half_candidates {V c1 k1 c2 k2 lo hi R : ℝ} (hV : 0 < V)
    (hdis : ∀ z ∈ Icc lo hi, (c1 - k1 * z) + (k2 * z - c2) ≤ 0) :
    (∃ z ∈ Icc lo hi, halfTest V c1 k1 c2 k2 z ≤ R) ↔
      ∃ z, HalfCandidate V c1 k1 c2 k2 lo hi z ∧ z ∈ Icc lo hi ∧ halfTest V c1 k1 c2 k2 z ≤ R := by
  constructor
  · rintro ⟨b, hb, hF⟩
    rcases lt_or_ge 0 (c1 - k1 * b) with h1 | h1
    · -- first branch
      have hkb : k1 * b ≤ c1 := by linarith
      set x := clipLo k1 c1 lo
      set y := clipHi k1 c1 hi
      have hbJ := clip_mem hb hkb
      set z := clampTo x y (vertex V c1 k1)
      have hzJ : z ∈ Icc x y := clampTo_mem (hbJ.1.trans hbJ.2) _
      obtain ⟨hzI, hkz⟩ := clip_sub hkb hzJ
      have hFz : halfTest V c1 k1 c2 k2 z = branch V c1 k1 z := by
        have := hdis z hzI
        unfold halfTest branch
        rw [max_eq_left (by linarith : k2 * z - c2 ≤ c1 - k1 * z), max_eq_right (by linarith)]
      have hFb : halfTest V c1 k1 c2 k2 b = branch V c1 k1 b := by
        have := hdis b hb
        unfold halfTest branch
        rw [max_eq_left (by linarith : k2 * b - c2 ≤ c1 - k1 * b), max_eq_right (by linarith)]
      refine ⟨z, ?_, hzI, by rw [hFz]; exact (branch_clamp_le hV hbJ).trans (hFb ▸ hF)⟩
      rcases clampTo_cases x y (vertex V c1 k1) with h | h | h <;> simp only [z, h]
      · rcases clipLo_cases k1 c1 lo with h' | h' <;> simp only [x, h'] <;> unfold HalfCandidate <;>
          tauto
      · unfold HalfCandidate; tauto
      · rcases clipHi_cases k1 c1 hi with h' | h' <;> simp only [y, h'] <;> unfold HalfCandidate <;>
          tauto
    rcases lt_or_ge 0 (k2 * b - c2) with h2 | h2
    · -- second branch
      have hkb : (-k2) * b ≤ -c2 := by linarith
      set x := clipLo (-k2) (-c2) lo
      set y := clipHi (-k2) (-c2) hi
      have hbJ := clip_mem hb hkb
      set z := clampTo x y (vertex V c2 k2)
      have hzJ : z ∈ Icc x y := clampTo_mem (hbJ.1.trans hbJ.2) _
      obtain ⟨hzI, hkz⟩ := clip_sub hkb hzJ
      have hFz : halfTest V c1 k1 c2 k2 z = branch V c2 k2 z := by
        have := hdis z hzI
        unfold halfTest branch
        rw [max_eq_right (by linarith : c1 - k1 * z ≤ k2 * z - c2), max_eq_right (by linarith)]
        ring
      have hFb : halfTest V c1 k1 c2 k2 b = branch V c2 k2 b := by
        have := hdis b hb
        unfold halfTest branch
        rw [max_eq_right (by linarith : c1 - k1 * b ≤ k2 * b - c2), max_eq_right (by linarith)]
        ring
      have hdiv : -c2 / -k2 = c2 / k2 := neg_div_neg_eq _ _
      refine ⟨z, ?_, hzI, by rw [hFz]; exact (branch_clamp_le hV hbJ).trans (hFb ▸ hF)⟩
      rcases clampTo_cases x y (vertex V c2 k2) with h | h | h <;> simp only [z, h]
      · rcases clipLo_cases (-k2) (-c2) lo with h' | h' <;> simp only [x, h', hdiv] <;>
          unfold HalfCandidate <;> tauto
      · unfold HalfCandidate; tauto
      · rcases clipHi_cases (-k2) (-c2) hi with h' | h' <;> simp only [y, h', hdiv] <;>
          unfold HalfCandidate <;> tauto
    · -- zero gap
      obtain ⟨z, hzc, hzI, hz1, hz2, hle⟩ := zero_gap_candidate (V := V) hb h1 h2
      have hzero : ∀ u, c1 - k1 * u ≤ 0 → k2 * u - c2 ≤ 0 → halfTest V c1 k1 c2 k2 u = V * u ^ 2 := by
        intro u hu1 hu2
        unfold halfTest
        rw [max_eq_left (max_le hu1 hu2)]; ring
      refine ⟨z, hzc, hzI, ?_⟩
      rw [hzero z hz1 hz2]
      rw [hzero b (by linarith) (by linarith)] at hF
      nlinarith
  · rintro ⟨z, -, hz, hF⟩
    exact ⟨z, hz, hF⟩

/-- T4, the candidate test with the `z² ≤ D` conjunct, exact for every `V ≥ 0`: for `V > 0`
by `half_candidates`, for `V = 0` (zero gap) by `zero_gap_candidate`. -/
theorem half_candidates_sq {V c1 k1 c2 k2 lo hi D : ℝ} (hV : 0 ≤ V)
    (hdis : ∀ z ∈ Icc lo hi, (c1 - k1 * z) + (k2 * z - c2) ≤ 0) :
    (∃ z ∈ Icc lo hi, halfTest V c1 k1 c2 k2 z ≤ V * D ∧ z ^ 2 ≤ D) ↔
      ∃ z, HalfCandidate V c1 k1 c2 k2 lo hi z ∧ z ∈ Icc lo hi ∧
        halfTest V c1 k1 c2 k2 z ≤ V * D ∧ z ^ 2 ≤ D := by
  constructor
  · rintro ⟨b, hb, hF, hbD⟩
    rcases hV.lt_or_eq with hpos | hzero
    · obtain ⟨z, hzc, hzI, hFz⟩ := (half_candidates hpos hdis).mp ⟨b, hb, hF⟩
      refine ⟨z, hzc, hzI, hFz, ?_⟩
      have : V * z ^ 2 ≤ V * D := by
        unfold halfTest at hFz; nlinarith [sq_nonneg (max 0 (max (c1 - k1 * z) (k2 * z - c2)))]
      exact le_of_mul_le_mul_left this hpos
    · subst hzero
      have hg : max 0 (max (c1 - k1 * b) (k2 * b - c2)) = 0 := by
        unfold halfTest at hF
        have h0 := le_max_left 0 (max (c1 - k1 * b) (k2 * b - c2))
        nlinarith
      have h1 : c1 - k1 * b ≤ 0 := by
        have := (le_max_left _ _).trans (le_max_right 0 (max (c1 - k1 * b) (k2 * b - c2))); linarith
      have h2 : k2 * b - c2 ≤ 0 := by
        have := (le_max_right _ _).trans (le_max_right 0 (max (c1 - k1 * b) (k2 * b - c2))); linarith
      obtain ⟨z, hzc, hzI, hz1, hz2, hle⟩ := zero_gap_candidate (V := 0) hb h1 h2
      refine ⟨z, hzc, hzI, ?_, hle.trans hbD⟩
      unfold halfTest
      rw [max_eq_left (max_le hz1 hz2)]; ring_nf; exact le_rfl
  · rintro ⟨z, -, hz, hF⟩
    exact ⟨z, hz, hF⟩

/-! ### The halves of `B` and the root-free emptiness test -/

namespace Witness

variable {w : Witness}

theorem retainedTest_pos {V b : ℝ} (hA : w.aLo ≤ w.aHi) (hb : 0 ≤ b) :
    w.retainedTest V b = halfTest V w.cLo w.aHi w.cHi w.aLo b := by
  unfold retainedTest crossGap halfTest
  rw [crossLow_of_nonneg w hA hb, crossHigh_of_nonneg w hA hb]
  ring_nf

theorem retainedTest_neg {V b : ℝ} (hA : w.aLo ≤ w.aHi) (hb : b ≤ 0) :
    w.retainedTest V b = halfTest V w.cLo w.aLo w.cHi w.aHi b := by
  unfold retainedTest crossGap halfTest
  rw [crossLow_of_nonpos w hA hb, crossHigh_of_nonpos w hA hb]
  ring_nf

/-- The candidate list on each half, without the sign and order checks: some candidate `z`
of a half has `F(z) ≤ V d₁` and `z² ≤ d₁`. -/
def RetainedCandidates (w : Witness) (V : ℝ) : Prop :=
  (w.bLo ≤ 0 ∧ ∃ z, HalfCandidate V w.cLo w.aLo w.cHi w.aHi w.bLo (min w.bHi 0) z ∧
      z ∈ Icc w.bLo (min w.bHi 0) ∧ halfTest V w.cLo w.aLo w.cHi w.aHi z ≤ V * w.dHi ∧
      z ^ 2 ≤ w.dHi) ∨
    (0 ≤ w.bHi ∧ ∃ z, HalfCandidate V w.cLo w.aHi w.cHi w.aLo (max w.bLo 0) w.bHi z ∧
      z ∈ Icc (max w.bLo 0) w.bHi ∧ halfTest V w.cLo w.aHi w.cHi w.aLo z ≤ V * w.dHi ∧
      z ^ 2 ≤ w.dHi)

/-- The root-free emptiness test with `V`: the sign `0 ≤ V`, the order of the intervals, and the
candidate list. Every check its theorem needs is on its own words. -/
def RetainedNonempty (w : Witness) (V : ℝ) : Prop := 0 ≤ V ∧ w.Ordered ∧ w.RetainedCandidates V

/-- T4, the refusal contract with `V`, on every witness: `K_V` is nonempty iff the test passes. -/
theorem existsV_iff_candidates (w : Witness) (V : ℝ) :
    (∃ a b c d v, w.ConsistentV V a b c d v) ↔ w.RetainedNonempty V := by
  rw [existsV_iff]
  unfold RetainedNonempty
  refine and_congr_right fun hV => and_congr_right fun hO => ?_
  obtain ⟨hA, hB, hC, hD⟩ := hO
  have hdisN : ∀ z ∈ Icc w.bLo (min w.bHi 0), (w.cLo - w.aLo * z) + (w.aHi * z - w.cHi) ≤ 0 := by
    intro z hz
    have : z ≤ 0 := hz.2.trans (min_le_right _ _)
    nlinarith
  have hdisP : ∀ z ∈ Icc (max w.bLo 0) w.bHi, (w.cLo - w.aHi * z) + (w.aLo * z - w.cHi) ≤ 0 := by
    intro z hz
    have : 0 ≤ z := (le_max_right _ _).trans hz.1
    nlinarith
  unfold RetainedCandidates
  rw [← half_candidates_sq hV hdisN, ← half_candidates_sq hV hdisP]
  constructor
  · rintro ⟨b, hb, hF, hbd⟩
    rcases le_total b 0 with h | h
    · exact Or.inl ⟨hb.1.trans h, b, ⟨hb.1, le_min hb.2 h⟩, by rwa [← retainedTest_neg hA h], hbd⟩
    · exact Or.inr ⟨h.trans hb.2, b, ⟨max_le hb.1 h, hb.2⟩, by rwa [← retainedTest_pos hA h], hbd⟩
  · rintro (⟨-, b, hb, hF, hbd⟩ | ⟨-, b, hb, hF, hbd⟩)
    · have h : b ≤ 0 := hb.2.trans (min_le_right _ _)
      exact ⟨b, ⟨hb.1, hb.2.trans (min_le_left _ _)⟩, by rwa [retainedTest_neg hA h], hbd⟩
    · have h : 0 ≤ b := (le_max_right _ _).trans hb.1
      exact ⟨b, ⟨(le_max_left _ _).trans hb.1, hb.2⟩, by rwa [retainedTest_pos hA h], hbd⟩

end Witness

/-! ### The intersected evaluation is sound -/

namespace Witness

variable (w : Witness)

def stageBox : MomentBox := ⟨w.aLo, w.aHi, w.bLo, w.bHi, w.cLo, w.cHi, w.dLo, w.dHi⟩

/-- Free hull cut by the joint hull of the two-stage box. -/
def intersectLower (V : ℝ) : ℝ :=
  max w.freeLower (jointLower V w.stageBox.crossLower w.stageBox.crossUpper
    w.stageBox.omittedLower w.stageBox.omittedUpper)

def intersectUpper (V : ℝ) : ℝ :=
  min w.freeUpper (jointUpper V w.stageBox.crossUpper w.stageBox.omittedUpper)

variable {w}

theorem rangeV_subset_range (V : ℝ) : w.rangeV V ⊆ w.range := by
  rintro _ ⟨a, b, c, d, v, ⟨h, -⟩, rfl⟩
  exact ⟨a, b, c, d, v, h, rfl⟩

/-- At `V = 0` the closed form `jointLower` is still a lower bound: `m = 0` and `t* ≤ t`. -/
theorem jointLower_le_of_zero {mlo mhi tlo thi m t : ℝ}
    (h : JointPoint 0 mlo mhi tlo thi m t) : jointLower 0 mlo mhi tlo thi ≤ 2 * m + t := by
  obtain ⟨hm, ht, h0, hcs⟩ := (jointPoint_iff le_rfl).mp h
  have hm0 : m = 0 := by nlinarith [sq_nonneg m]
  subst hm0
  have hmlo : mlo ≤ 0 := hm.1
  have hs : jointStar 0 mlo mhi tlo thi ≤ t := by
    unfold jointStar jointFloor jointTurn
    rw [div_zero, div_zero, div_zero, max_self, min_self]
    exact max_le (max_le (max_le ht.1 h0) h0) ((min_le_left _ _).trans h0)
  unfold jointLower jointG
  rw [zero_mul, Real.sqrt_zero, neg_zero, max_eq_right hmlo]
  linarith

/-- The intersected evaluation is sound for every `V`. -/
theorem rangeV_subset_intersect (V : ℝ) :
    w.rangeV V ⊆ Icc (w.intersectLower V) (w.intersectUpper V) := by
  rintro _ ⟨a, b, c, d, v, ⟨⟨hbox, hadm⟩, hv⟩, rfl⟩
  have hV0 : 0 ≤ V := hadm.retained.trans hv
  have ht : b ^ 2 ≤ d := by linarith [hadm.omitted]
  have hm := MomentBox.cross_mem (w := w.stageBox) hbox
  have hq := MomentBox.omitted_mem (w := w.stageBox) hbox ht
  have hj : JointPoint V w.stageBox.crossLower w.stageBox.crossUpper w.stageBox.omittedLower
      w.stageBox.omittedUpper (c - a * b) (d - b ^ 2) := ⟨hm, hq, v, hadm, hv⟩
  have hfree := w.range_subset_Icc ⟨a, b, c, d, v, ⟨hbox, hadm⟩, rfl⟩
  have e : 2 * (c - a * b) + (d - b ^ 2) = change a b c d := rfl
  have hlow : jointLower V w.stageBox.crossLower w.stageBox.crossUpper w.stageBox.omittedLower
      w.stageBox.omittedUpper ≤ 2 * (c - a * b) + (d - b ^ 2) := by
    rcases hV0.lt_or_eq with hV | hV
    · exact jointLower_le hV hj
    · subst hV; exact jointLower_le_of_zero hj
  exact ⟨max_le hfree.1 (e ▸ hlow), le_min hfree.2 (e ▸ jointUpper_ge hV0 hj)⟩

end Witness

/-! ### D16: with `d₀ ≤ b²` the slice infimum is convex on each half -/

/-- The slice infimum at `b` for `m ∈ [c₀ - k₁ b, c₁ - k₂ b]`, `t ∈ [d₀ - b², d₁ - b²]`. -/
def sliceLower (V cLo cHi k1 k2 dLo dHi b : ℝ) : ℝ :=
  jointLower V (cLo - k1 * b) (cHi - k2 * b) (dLo - b ^ 2) (dHi - b ^ 2)

/-- D16, generic: once `t ≥ d₀ - b²` is slack, the constraints are jointly convex in
`(b, m, t)` and the slice infimum is convex. -/
theorem sliceLower_convexOn {V cLo cHi k1 k2 dLo dHi : ℝ} {S : Set ℝ} (hV : 0 < V)
    (hS : Convex ℝ S) (hd : ∀ b ∈ S, dLo ≤ b ^ 2)
    (hne : ∀ b ∈ S, cLo - k1 * b ≤ cHi - k2 * b ∧
      jointFloor V (cLo - k1 * b) (cHi - k2 * b) (dLo - b ^ 2) ≤ dHi - b ^ 2) :
    ConvexOn ℝ S (sliceLower V cLo cHi k1 k2 dLo dHi) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨m1, t1, hp1, e1⟩ := jointLower_attained hV (hne x hx).1 (hne x hx).2
  obtain ⟨m2, t2, hp2, e2⟩ := jointLower_attained hV (hne y hy).1 (hne y hy).2
  obtain ⟨hm1, ht1, h01, hc1⟩ := (jointPoint_iff hV.le).mp hp1
  obtain ⟨hm2, ht2, h02, hc2⟩ := (jointPoint_iff hV.le).mp hp2
  have hz : a * x + b * y ∈ S := by
    have := hS hx hy ha hb hab; simpa only [smul_eq_mul] using this
  have hb' : b = 1 - a := by linarith
  subst hb'
  set z := a * x + (1 - a) * y
  have hconv : z ^ 2 ≤ a * x ^ 2 + (1 - a) * y ^ 2 := by
    have : a * x ^ 2 + (1 - a) * y ^ 2 - z ^ 2 = a * (1 - a) * (x - y) ^ 2 := by simp only [z]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have hmconv : (a * m1 + (1 - a) * m2) ^ 2 ≤ a * m1 ^ 2 + (1 - a) * m2 ^ 2 := by
    have : a * m1 ^ 2 + (1 - a) * m2 ^ 2 - (a * m1 + (1 - a) * m2) ^ 2 =
        a * (1 - a) * (m1 - m2) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (m1 - m2))]
  have hp : JointPoint V (cLo - k1 * z) (cHi - k2 * z) (dLo - z ^ 2) (dHi - z ^ 2)
      (a * m1 + (1 - a) * m2) (a * t1 + (1 - a) * t2) := by
    refine (jointPoint_iff hV.le).mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [z]; nlinarith [mul_le_mul_of_nonneg_left hm1.1 ha, mul_le_mul_of_nonneg_left hm2.1 hb]
    · simp only [z]; nlinarith [mul_le_mul_of_nonneg_left hm1.2 ha, mul_le_mul_of_nonneg_left hm2.2 hb]
    · have := hd z hz; nlinarith [mul_nonneg ha h01, mul_nonneg hb h02]
    · nlinarith [mul_le_mul_of_nonneg_left ht1.2 ha, mul_le_mul_of_nonneg_left ht2.2 hb]
    · nlinarith [mul_nonneg ha h01, mul_nonneg hb h02]
    · nlinarith [mul_le_mul_of_nonneg_left hc1 ha, mul_le_mul_of_nonneg_left hc2 hb]
  have := jointLower_le hV hp
  unfold sliceLower
  rw [← e1, ← e2]
  nlinarith

namespace Witness

variable {w : Witness}

/-- D16 on the half `b ≥ 0`: the slice infimum `b ↦ min over the slice box with v ≤ V` is
convex on any convex set of nonnegative `b` with nonempty slices, when `d₀ ≤ b²` there. -/
theorem sliceLower_convexOn_nonneg {V : ℝ} {S : Set ℝ} (hA : w.aLo ≤ w.aHi) (hV : 0 < V)
    (hS : Convex ℝ S) (h0 : ∀ b ∈ S, 0 ≤ b) (hd : ∀ b ∈ S, w.dLo ≤ b ^ 2)
    (hne : ∀ b ∈ S, w.crossLow b ≤ w.crossHigh b ∧
      jointFloor V (w.crossLow b) (w.crossHigh b) (w.dLo - b ^ 2) ≤ w.dHi - b ^ 2) :
    ConvexOn ℝ S (fun b => jointLower V (w.crossLow b) (w.crossHigh b) (w.dLo - b ^ 2)
      (w.dHi - b ^ 2)) := by
  have heq : EqOn (sliceLower V w.cLo w.cHi w.aHi w.aLo w.dLo w.dHi)
      (fun b => jointLower V (w.crossLow b) (w.crossHigh b) (w.dLo - b ^ 2) (w.dHi - b ^ 2)) S := by
    intro b hb
    simp only [sliceLower, crossLow_of_nonneg w hA (h0 b hb), crossHigh_of_nonneg w hA (h0 b hb)]
  refine (sliceLower_convexOn hV hS hd fun b hb => ?_).congr heq
  rw [← crossLow_of_nonneg w hA (h0 b hb), ← crossHigh_of_nonneg w hA (h0 b hb)]
  exact hne b hb

theorem sliceLower_convexOn_nonpos {V : ℝ} {S : Set ℝ} (hA : w.aLo ≤ w.aHi) (hV : 0 < V)
    (hS : Convex ℝ S) (h0 : ∀ b ∈ S, b ≤ 0) (hd : ∀ b ∈ S, w.dLo ≤ b ^ 2)
    (hne : ∀ b ∈ S, w.crossLow b ≤ w.crossHigh b ∧
      jointFloor V (w.crossLow b) (w.crossHigh b) (w.dLo - b ^ 2) ≤ w.dHi - b ^ 2) :
    ConvexOn ℝ S (fun b => jointLower V (w.crossLow b) (w.crossHigh b) (w.dLo - b ^ 2)
      (w.dHi - b ^ 2)) := by
  have heq : EqOn (sliceLower V w.cLo w.cHi w.aLo w.aHi w.dLo w.dHi)
      (fun b => jointLower V (w.crossLow b) (w.crossHigh b) (w.dLo - b ^ 2) (w.dHi - b ^ 2)) S := by
    intro b hb
    simp only [sliceLower, crossLow_of_nonpos w hA (h0 b hb), crossHigh_of_nonpos w hA (h0 b hb)]
  refine (sliceLower_convexOn hV hS hd fun b hb => ?_).congr heq
  rw [← crossLow_of_nonpos w hA (h0 b hb), ← crossHigh_of_nonpos w hA (h0 b hb)]
  exact hne b hb

/-- The slice infimum is the infimum of the slice of `K_V` (D13 with H17). -/
theorem sliceLower_isLeast {V b : ℝ} (hA : w.aLo ≤ w.aHi) (hC : w.cLo ≤ w.cHi) (hV : 0 < V)
    (hb : b ∈ Icc w.bLo w.bHi)
    (hne : w.crossLow b ≤ w.crossHigh b ∧
      jointFloor V (w.crossLow b) (w.crossHigh b) (w.dLo - b ^ 2) ≤ w.dHi - b ^ 2) :
    IsLeast {x | ∃ a c d v, w.ConsistentV V a b c d v ∧ change a b c d = x}
      (jointLower V (w.crossLow b) (w.crossHigh b) (w.dLo - b ^ 2) (w.dHi - b ^ 2)) := by
  constructor
  · obtain ⟨m, t, ⟨hm, ht, v, hadm, hv⟩, e⟩ := jointLower_attained hV hne.1 hne.2
    obtain ⟨a, c, d, ha, hc, hd, rfl, rfl⟩ := (w.slice_iff (b := b) hA hC).mpr ⟨hm, ht⟩
    exact ⟨a, c, d, v, ⟨⟨⟨ha, hb, hc, hd⟩, hadm⟩, hv⟩, e⟩
  · rintro _ ⟨a, c, d, v, ⟨⟨⟨ha, -, hc, hd⟩, hadm⟩, hv⟩, rfl⟩
    obtain ⟨hm, ht⟩ := (w.slice_iff (b := b) hA hC).mp ⟨a, c, d, ha, hc, hd, rfl, rfl⟩
    exact jointLower_le hV ⟨hm, ht, v, hadm, hv⟩

end Witness

end
end Navier.Semantics.FreeSurfaceExposureCovarianceHull

-- axiom guards (generated)

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossLow_le_crossHigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossLow_le_crossHigh

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossGap_le_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossGap_le_abs

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossGap_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.crossGap_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.existsV_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.existsV_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.clip_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.clip_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.clip_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.clip_sub

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.clipLo_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.clipLo_cases

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.clipHi_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.clipHi_cases

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.clamp_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.clamp_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.branch_clamp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.branch_clamp_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.zero_gap_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.zero_gap_candidate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.half_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.half_candidates

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.half_candidates_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.half_candidates_sq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.retainedTest_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.retainedTest_pos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.retainedTest_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.retainedTest_neg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.existsV_iff_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.existsV_iff_candidates

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.rangeV_subset_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.rangeV_subset_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.jointLower_le_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.jointLower_le_of_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.rangeV_subset_intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.rangeV_subset_intersect

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.sliceLower_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.sliceLower_convexOn

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sliceLower_convexOn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sliceLower_convexOn_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sliceLower_convexOn_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sliceLower_convexOn_nonpos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sliceLower_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sliceLower_isLeast
