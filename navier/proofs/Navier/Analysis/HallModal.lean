import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hall cycle trial on a rephased real mode

Coordinates are magnetic and velocity amplitudes in the two polarizations,
in that order. The modal residual uses the four entries of the symmetric
offset (7.1). The trial has an exact scalar test at a common rate.
-/

namespace Navier.Analysis.Hall

set_option autoImplicit false
noncomputable section

def Nonneg (Q : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop := ∀ x v y w, 0 ≤ Q x v y w

def Positive (Q : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x v y w, x ≠ 0 ∨ v ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0 → 0 < Q x v y w

/-- Pair the symmetric storage in (7.1), including its diagonal, with a test vector. -/
def pairing (c u z f x v y w X V Y W : ℝ) : ℝ :=
  (6 / 5 * x + c * v + u * y) * X + (6 / 5 * v + c * x + z * w) * V +
  (6 / 5 * y + u * x + f * w) * Y + (6 / 5 * w + z * v + f * y) * W

/-- Supply and the pairing of storage with the generator in (1.1). -/
def linearPart (l s c u z f x v y w : ℝ) : ℝ :=
  -(x ^ 2 + v ^ 2) + 7 / 5 * (y ^ 2 + w ^ 2) +
    4 * l * pairing c u z f x v y w (s * v - s ^ 2 * y) (-s * x) (s ^ 2 * x + s * w) (-s * y)

def residual (l s c u z f x v y w : ℝ) : ℝ :=
  linearPart l s c u z f x v y w - 15 / 4 * ((u * x + f * w) ^ 2 + (z * v + f * y) ^ 2)

/-- The rephased trial from (7.4), with polynomial value p. -/
def trial (l s p : ℝ) := residual l s (p * s / 2) p (p * (1 - s ^ 2 / 2)) (-p * s / 2)

def cost (h g : ℝ) : ℝ :=
  15 * g ^ 2 / (16 * h ^ 2) * (1 / (g - 1) + h / (4 * (7 / 5 - g)))

/-- Diagonal form minus a rank one penalty. -/
def block (a b k r t x y : ℝ) : ℝ := a * x ^ 2 + b * y ^ 2 - k * (r * x - t * y) ^ 2

variable {l s p g a b k r t : ℝ}

theorem trial_blocks (hg : g = 2 * l * p * s ^ 2) (x v y w : ℝ) :
    trial l s p x v y w =
      block (g - 1) (7 / 5 - g) (15 / 4 * p ^ 2) 1 (s / 2) x w +
      block (g - 1) (7 / 5 - g) (15 / 4 * p ^ 2) (1 - s ^ 2 / 2) (s / 2) v y := by
  rw [hg]
  unfold trial residual linearPart pairing block
  ring

private theorem block_pos (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    (hd : k * (b * r ^ 2 + a * t ^ 2) < a * b)
    (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) : 0 < block a b k r t x y := by
  have hp : 0 < a * x ^ 2 + b * y ^ 2 := by
    rcases hne with hx | hy <;> positivity
  apply pos_of_mul_pos_right _ (mul_pos ha hb).le
  rw [show a * b * block a b k r t x y =
      (a * b - k * (b * r ^ 2 + a * t ^ 2)) * (a * x ^ 2 + b * y ^ 2) +
      k * (a * t * x + b * r * y) ^ 2 by unfold block; ring]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hd) hp) (by positivity)

private theorem first_block_test (hk : 0 ≤ k)
    (h : ∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < block a b k 1 t x y) :
    0 < a ∧ 0 < b ∧ k * (b + a * t ^ 2) < a * b := by
  have ha : 0 < a := by
    have h₁ := h 1 0 (.inl one_ne_zero)
    unfold block at h₁
    linarith only [h₁, hk]
  have hb : 0 < b := by
    have h₂ := h 0 1 (.inr one_ne_zero)
    unfold block at h₂
    linarith only [h₂, mul_nonneg hk (sq_nonneg t)]
  have test := h b (-a * t) (.inl hb.ne')
  rw [show block a b k 1 t b (-a * t) =
      (b + a * t ^ 2) * (a * b - k * (b + a * t ^ 2)) by unfold block; ring] at test
  exact ⟨ha, hb, sub_pos.mp (pos_of_mul_pos_right test (by positivity))⟩

private theorem trial_test (hs : 0 ≤ s) (hu : s ≤ 1)
    (hg : g = 2 * l * p * s ^ 2) :
    Positive (trial l s p) ↔
    0 < g - 1 ∧ 0 < 7 / 5 - g ∧
      15 / 4 * p ^ 2 * (7 / 5 - g + (g - 1) * (s / 2) ^ 2) < (g - 1) * (7 / 5 - g) := by
  constructor
  · intro h
    apply first_block_test (by positivity)
    intro x w hxw
    have ht := h x 0 0 w (by simpa using hxw)
    rw [trial_blocks hg] at ht
    simpa [block] using ht
  rintro ⟨ha, hb, hd⟩ x v y w hne
  rw [trial_blocks hg]
  have hk : 0 ≤ 15 / 4 * p ^ 2 := by positivity
  have hr : (1 - s ^ 2 / 2) ^ 2 ≤ 1 := by
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg s]
  have hd' : 15 / 4 * p ^ 2 *
      ((7 / 5 - g) * (1 - s ^ 2 / 2) ^ 2 + (g - 1) * (s / 2) ^ 2) <
      (g - 1) * (7 / 5 - g) := by
    apply lt_of_le_of_lt _ hd
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_of_le_one_right hb.le hr) _) hk
  have h₁ := block_pos (r := 1) (t := s / 2) ha hb hk (by simpa using hd)
  have h₂ := block_pos ha hb hk hd'
  by_cases hxw : x ≠ 0 ∨ w ≠ 0
  · by_cases hvy : v ≠ 0 ∨ y ≠ 0
    · exact add_pos (h₁ x w hxw) (h₂ v y hvy)
    push Not at hvy
    simpa [hvy.1, hvy.2, block] using h₁ x w hxw
  push Not at hxw
  have hvy : v ≠ 0 ∨ y ≠ 0 := by simpa [hxw.1, hxw.2] using hne
  simpa [hxw.1, hxw.2, block] using h₂ v y hvy

/-- Exact strict rate test, including the two open gain constraints. -/
theorem trial_positive_iff (hl : 0 < l) (hs : 0 < s) (hu : s ≤ 1)
    (hg : g = 2 * l * p * s ^ 2) :
    Positive (trial l s p) ↔ 1 < g ∧ g < 7 / 5 ∧ cost (s ^ 2) g < l ^ 2 := by
  rw [trial_test hs.le hu hg, ← sub_pos (a := g) (b := 1), ← sub_pos (a := 7 / 5) (b := g)]
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  have scale : cost (s ^ 2) g * ((g - 1) * (7 / 5 - g)) =
      l ^ 2 * (15 / 4 * p ^ 2 * (7 / 5 - g + (g - 1) * (s / 2) ^ 2)) := by
    unfold cost
    have hden : 7 - g * 5 ≠ 0 := by linarith only [hb]
    field_simp
    rw [hg]
    ring
  conv_rhs =>
    rw [← mul_lt_mul_iff_left₀ (mul_pos ha hb), scale, mul_lt_mul_iff_right₀ (sq_pos_of_pos hl)]

/-- One rate for all live samples. -/
theorem common_rate_iff {ι : Type*} {s p g : ι → ℝ} (hl : 0 < l)
    (hs : ∀ i, 0 < s i) (hu : ∀ i, s i ≤ 1)
    (hg : ∀ i, g i = 2 * l * p i * s i ^ 2) :
    (∀ i, Positive (trial l (s i) (p i))) ↔
    ∀ i, 1 < g i ∧ g i < 7 / 5 ∧ cost (s i ^ 2) (g i) < l ^ 2 :=
  forall_congr' fun i => trial_positive_iff hl (hs i) (hu i) (hg i)

/-- Squared norm of the unscaled trial block, bounded uniformly in s. -/
private theorem trial_norm_bound (hs : 0 ≤ s) (hu : s ≤ 1) (v y : ℝ) :
    (s / 2 * v + y) ^ 2 + ((1 - s ^ 2 / 2) * v - s / 2 * y) ^ 2 ≤
    (7 + Real.sqrt 13) / 8 * (v ^ 2 + y ^ 2) := by
  let k := (7 + Real.sqrt 13) / 8
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have hk : 1 < k := by
    unfold k
    nlinarith [Real.sqrt_nonneg 13]
  have hs' : 0 ≤ 1 - s ^ 2 := by nlinarith
  have prod : (k - 1 / 2) * (k - 5 / 4) = 1 / 16 := by
    unfold k
    linarith only [sq]
  have cross : s / 2 * v * y ≤ (k - 1 / 2) * v ^ 2 + (k - 5 / 4) * y ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < k - 1 / 2 by linarith)
    linarith only [sq_nonneg ((k - 1 / 2) * v - s / 4 * y),
      mul_nonneg hs' (sq_nonneg y), congrArg (fun r => r * y ^ 2) prod]
  have rem := mul_nonneg hs' (show 0 ≤
    (k - 1) * (v ^ 2 + y ^ 2) + s ^ 2 / 4 * v ^ 2 from
      add_nonneg (mul_nonneg (sub_nonneg.mpr hk.le) (by positivity)) (by positivity))
  change _ ≤ k * _
  linarith only [rem, mul_le_mul_of_nonneg_left cross (sq_nonneg s)]

def energy (x v y w : ℝ) : ℝ := x ^ 2 + v ^ 2 + y ^ 2 + w ^ 2

/-- Quadratic pairing with the trial storage in (7.4). -/
def storage (s p x v y w : ℝ) : ℝ :=
  pairing (p * s / 2) p (p * (1 - s ^ 2 / 2)) (-p * s / 2) x v y w x v y w

/-- Squared Rayleigh bound with the constant in (7.7). -/
theorem trial_storage_bound (hs : 0 ≤ s) (hu : s ≤ 1) (h : Positive (trial l s p))
    (x v y w : ℝ) (hne : x ≠ 0 ∨ v ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0) :
    (storage s p x v y w - 6 / 5 * energy x v y w) ^ 2 <
    (7 + Real.sqrt 13) / 75 * energy x v y w ^ 2 := by
  have hp : p ^ 2 < 8 / 75 := by
    unfold Positive trial residual linearPart pairing at h
    linarith only [h 1 0 0 0 (.inl one_ne_zero), h 0 0 0 1 (.inr (.inr (.inr one_ne_zero))),
      sq_nonneg (p * s)]
  let k := (7 + Real.sqrt 13) / 8
  let A := s / 2 * v + y
  let B := (1 - s ^ 2 / 2) * v - s / 2 * y
  have he : 0 < energy x v y w := by
    unfold energy
    rcases hne with hx | hv | hy | hw <;> positivity
  have hk : 0 < k := by unfold k; positivity
  have hn : A ^ 2 + B ^ 2 ≤ k * (v ^ 2 + y ^ 2) := trial_norm_bound hs hu v y
  have bound : (2 * (x * A + w * B)) ^ 2 ≤ k * energy x v y w ^ 2 := by
    unfold energy
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ x ^ 2 + w ^ 2 by positivity),
      sq_nonneg (x * B - w * A), mul_nonneg hk.le (sq_nonneg (x ^ 2 + w ^ 2 - v ^ 2 - y ^ 2))]
  calc
    _ = p ^ 2 * (2 * (x * A + w * B)) ^ 2 := by unfold storage pairing energy A B; ring
    _ ≤ p ^ 2 * (k * energy x v y w ^ 2) := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ < 8 / 75 * (k * energy x v y w ^ 2) := mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by unfold k; ring

theorem trial_storage_window (hs : 0 ≤ s) (hu : s ≤ 1) (h : Positive (trial l s p))
    (x v y w : ℝ) (hne : x ≠ 0 ∨ v ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0) :
    1 / 2 * energy x v y w < storage s p x v y w ∧
      storage s p x v y w < 2 * energy x v y w := by
  have bound := trial_storage_bound hs hu h x v y w hne
  have he : 0 ≤ energy x v y w := by unfold energy; positivity
  have hk : (7 + Real.sqrt 13) / 75 ≤ 49 / 100 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]
  have hl : (storage s p x v y w - 6 / 5 * energy x v y w) ^ 2 <
      (7 / 10 * energy x v y w) ^ 2 := by
    linarith only [bound, mul_le_mul_of_nonneg_right hk (sq_nonneg (energy x v y w))]
  rw [sq_lt_sq, abs_of_nonneg (show 0 ≤ 7 / 10 * energy x v y w by positivity), abs_lt] at hl
  constructor <;> linarith only [hl.1, hl.2, he]

end
end Navier.Analysis.Hall

/-- info: 'Navier.Analysis.Hall.trial_blocks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.trial_blocks

/-- info: 'Navier.Analysis.Hall.trial_positive_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.trial_positive_iff

/-- info: 'Navier.Analysis.Hall.common_rate_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.common_rate_iff

/-- info: 'Navier.Analysis.Hall.trial_storage_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.trial_storage_bound

/-- info: 'Navier.Analysis.Hall.trial_storage_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.trial_storage_window
