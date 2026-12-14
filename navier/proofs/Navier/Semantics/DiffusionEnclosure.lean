import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Positive cube-root brackets for the radial diffusion coefficient.

Midpoint refinement models successful exact arithmetic. Rust refusal and cost
accounting remain implementation obligations.
-/

namespace Navier.Semantics.DiffusionEnclosure

noncomputable section

structure RootBracket (value : ℝ) where
  low : ℝ
  high : ℝ
  low_nonneg : 0 ≤ low
  ordered : low ≤ high
  lower_cube : low ^ 3 ≤ value
  upper_cube : value ≤ high ^ 3

namespace RootBracket

variable {v : ℝ}

def midpoint (b : RootBracket v) : ℝ := (b.low + b.high) / 2

theorem midpoint_bounds (b : RootBracket v) : b.low ≤ b.midpoint ∧ b.midpoint ≤ b.high := by
  unfold midpoint
  constructor <;> linarith [b.ordered]

def bisect (b : RootBracket v) : RootBracket v :=
  if hl : b.midpoint ^ 3 < v then
    { low := b.midpoint
      high := b.high
      low_nonneg := b.low_nonneg.trans b.midpoint_bounds.1
      ordered := b.midpoint_bounds.2
      lower_cube := hl.le
      upper_cube := b.upper_cube }
  else if hh : v < b.midpoint ^ 3 then
    { low := b.low
      high := b.midpoint
      low_nonneg := b.low_nonneg
      ordered := b.midpoint_bounds.1
      lower_cube := b.lower_cube
      upper_cube := hh.le }
  else
    { low := b.midpoint
      high := b.midpoint
      low_nonneg := b.low_nonneg.trans b.midpoint_bounds.1
      ordered := le_rfl
      lower_cube := le_of_not_gt hh
      upper_cube := le_of_not_gt hl }

theorem bisect_width (b : RootBracket v) :
    b.bisect.high - b.bisect.low ≤ (b.high - b.low) / 2 := by
  unfold bisect
  split_ifs <;> dsimp <;> unfold midpoint <;> linarith [b.ordered]

def refine : ℕ → RootBracket v → RootBracket v
  | 0, b => b
  | n + 1, b => refine n b.bisect

theorem refine_width (n : ℕ) (b : RootBracket v) :
    (refine n b).high - (refine n b).low ≤ (b.high - b.low) / (2 : ℝ) ^ n := by
  induction n generalizing b with
  | zero => simp [refine]
  | succ n ih =>
    calc
      _ ≤ (b.bisect.high - b.bisect.low) / (2 : ℝ) ^ n := ih b.bisect
      _ ≤ ((b.high - b.low) / 2) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right b.bisect_width (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem encloses (b : RootBracket v) (r : ℝ) (hr : r ^ 3 = v) :
    r ∈ Set.Icc b.low b.high := by
  have hm : StrictMono (fun x : ℝ => x ^ 3) := (show Odd 3 by decide).strictMono_pow
  constructor
  · apply hm.le_iff_le.mp
    simpa [hr] using b.lower_cube
  · apply hm.le_iff_le.mp
    simpa [hr] using b.upper_cube

theorem coefficient (b : RootBracket v) (r : ℝ) (hr : r ^ 3 = v) :
    Real.rpow v ((4 : ℝ) / 3) ∈ Set.Icc (b.low ^ 4) (b.high ^ 4) := by
  have h := b.encloses r hr
  have hn : 0 ≤ r := b.low_nonneg.trans h.1
  have power : Real.rpow v ((4 : ℝ) / 3) = r ^ 4 := by
    rw [← hr, Real.rpow_eq_pow, ← Real.rpow_natCast_mul hn 3 ((4 : ℝ) / 3)]
    norm_num
  rw [power]
  exact ⟨pow_le_pow_left₀ b.low_nonneg h.1 4, pow_le_pow_left₀ hn h.2 4⟩

theorem coefficient_range (b : RootBracket v) :
    Real.rpow v ((4 : ℝ) / 3) ∈ Set.Icc (b.low ^ 4) (b.high ^ 4) := by
  have hv : 0 ≤ v := (pow_nonneg b.low_nonneg 3).trans b.lower_cube
  exact b.coefficient (v ^ ((3 : ℝ)⁻¹))
    (Real.rpow_inv_natCast_pow hv (show (3 : ℕ) ≠ 0 by decide))

end RootBracket

theorem intersected_cube_bounds (x low high minimum outer r : ℝ)
    (hx : x ∈ Set.Icc low high) (hminimum : 0 ≤ minimum)
    (hr : r ∈ Set.Icc minimum outer) (hcube : r ^ 3 = 3 * x) :
    3 * x ∈ Set.Icc (max (3 * low) (minimum ^ 3)) (min (3 * high) (outer ^ 3)) := by
  have hn : 0 ≤ r := hminimum.trans hr.1
  constructor
  · apply max_le
    · linarith [hx.1]
    · rw [← hcube]
      exact pow_le_pow_left₀ hminimum hr.1 3
  · apply le_min
    · linarith [hx.2]
    · rw [← hcube]
      exact pow_le_pow_left₀ hn hr.2 3

theorem between_brackets {lower upper v : ℝ}
    (lo : RootBracket lower) (hi : RootBracket upper)
    (hv : v ∈ Set.Icc lower upper) :
    Real.rpow v ((4 : ℝ) / 3) ∈ Set.Icc (lo.low ^ 4) (hi.high ^ 4) := by
  have hm : StrictMono (fun x : ℝ => x ^ 3) := (show Odd 3 by decide).strictMono_pow
  have ordered : lo.low ≤ hi.high :=
    hm.le_iff_le.mp (lo.lower_cube.trans (hv.1.trans (hv.2.trans hi.upper_cube)))
  let bracket : RootBracket v :=
    { low := lo.low
      high := hi.high
      low_nonneg := lo.low_nonneg
      ordered := ordered
      lower_cube := lo.lower_cube.trans hv.1
      upper_cube := hv.2.trans hi.upper_cube }
  exact bracket.coefficient_range

end
end Navier.Semantics.DiffusionEnclosure

/-- info: 'Navier.Semantics.DiffusionEnclosure.RootBracket.refine_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DiffusionEnclosure.RootBracket.refine_width

/-- info: 'Navier.Semantics.DiffusionEnclosure.RootBracket.coefficient_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DiffusionEnclosure.RootBracket.coefficient_range

/-- info: 'Navier.Semantics.DiffusionEnclosure.between_brackets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DiffusionEnclosure.between_brackets
