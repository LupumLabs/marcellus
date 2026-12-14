import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Nonnegative patch decompositions with an exact shared coordinate. -/

namespace Max.SixthMomentSeparator

set_option autoImplicit false

/-- All private pairs on a nonempty Cartesian fiber admit one real transfer.
The supremum is finite because any evaluation on the right bounds it. -/
theorem additive_transfer_iff {X Y : Type*} [Nonempty X] [Nonempty Y]
    (f : X → ℝ) (g : Y → ℝ) :
    (∀ x y, 0 ≤ f x + g y) ↔
      ∃ c : ℝ, (∀ x, 0 ≤ f x + c) ∧ (∀ y, 0 ≤ g y - c) := by
  constructor
  · intro joint
    let values := Set.range (fun x => -f x)
    have bound (y : Y) : g y ∈ upperBounds values := by
      rintro _ ⟨x, rfl⟩
      linarith only [joint x y]
    have bounded : BddAbove values := ⟨_, bound (Classical.arbitrary Y)⟩
    refine ⟨sSup values, fun x => ?_, fun y => ?_⟩
    · have le := le_csSup bounded (Set.mem_range_self x)
      linarith only [le]
    · exact sub_nonneg.mpr (csSup_le (Set.range_nonempty _) (bound y))
  · rintro ⟨c, left, right⟩ x y
    linarith only [left x, right y]

/-- The physical fiber may have redundant coordinates. Surjectivity of its
joint decoder ensures every pair of locally admitted states can be tested. -/
theorem admitted_fiber_transfer_iff {S : Type*} {X Y P : S → Type*}
    [∀ s, Nonempty (X s)] [∀ s, Nonempty (Y s)]
    (decode : ∀ s, P s → X s × Y s) (onto : ∀ s, Function.Surjective (decode s))
    (f : ∀ s, X s → ℝ) (g : ∀ s, Y s → ℝ) :
    (∀ s p, 0 ≤ f s (decode s p).1 + g s (decode s p).2) ↔
      ∃ h : S → ℝ, (∀ s x, 0 ≤ f s x + h s) ∧ (∀ s y, 0 ≤ g s y - h s) := by
  constructor
  · intro joint
    have transfer (s : S) := (additive_transfer_iff (f s) (g s)).mp (by
      intro x y
      obtain ⟨p, hp⟩ := onto s (x, y)
      simpa only [hp] using joint s p)
    choose h left right using transfer
    exact ⟨h, left, right⟩
  · rintro ⟨h, left, right⟩ s p
    linarith only [left s (decode s p).1, right s (decode s p).2]

/-- Cartesian admission is necessary and sufficient for a transfer guarantee
uniform over all real-valued local objectives. A missing pair is detected by
objectives whose sum is negative at that pair alone. -/
theorem universal_transfer_iff_surjective {X Y P : Type*} [Nonempty X] [Nonempty Y]
    (decode : P → X × Y) :
    (∀ (f : X → ℝ) (g : Y → ℝ), (∀ p, 0 ≤ f (decode p).1 + g (decode p).2) →
      ∃ c : ℝ, (∀ x, 0 ≤ f x + c) ∧ (∀ y, 0 ≤ g y - c)) ↔ Function.Surjective decode := by
  classical
  constructor
  · intro transfer
    rintro ⟨x, y⟩
    by_contra missing
    let f (a : X) : ℝ := if a = x then -1 else 0
    let g (b : Y) : ℝ := if b = y then 0 else 1
    have joint (p : P) : 0 ≤ f (decode p).1 + g (decode p).2 := by
      by_cases hx : (decode p).1 = x
      · have hy : (decode p).2 ≠ y := fun h => missing ⟨p, Prod.ext hx h⟩
        simp [f, g, hx, hy]
      · by_cases hy : (decode p).2 = y <;> simp [f, g, hx, hy]
    have h := (additive_transfer_iff f g).mpr (transfer f g joint) x y
    norm_num [f, g] at h
  · intro onto f g joint
    apply (additive_transfer_iff f g).mp
    intro x y
    obtain ⟨p, hp⟩ := onto (x, y)
    simpa only [hp] using joint p

/-- A sextic on a private real module and one scalar shared coordinate. -/
def HomogeneousSixth {X : Type*} [SMul ℝ X] (f : X → ℝ → ℝ) : Prop :=
  ∀ a x s, f (a • x) (a * s) = a ^ 6 * f x s

private theorem scale_transfer {X : Type*} [AddCommGroup X] [Module ℝ X]
    {f : X → ℝ → ℝ} (homogeneous : HomogeneousSixth f) {c : ℝ}
    (unit : ∀ x, 0 ≤ f x 1 + c) (zero : ∀ x, 0 ≤ f x 0) (x : X) (s : ℝ) :
    0 ≤ f x s + c * s ^ 6 := by
  by_cases hs : s = 0
  · simpa only [hs, zero_pow (by decide : 6 ≠ 0), mul_zero, add_zero] using zero x
  have heq := homogeneous s (s⁻¹ • x) 1
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul, mul_one] at heq
  rw [heq, mul_comm c, ← mul_add]
  exact mul_nonneg (by positivity) (unit _)

/-- For a one-dimensional shared coordinate, a homogeneous polynomial transfer
of degree six suffices. The private modules can have arbitrary dimension. -/
theorem scalar_transfer_iff {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (f : X → ℝ → ℝ) (g : Y → ℝ → ℝ)
    (hf : HomogeneousSixth f) (hg : HomogeneousSixth g) :
    (∀ x y s, 0 ≤ f x s + g y s) ↔
      ∃ c : ℝ, (∀ x s, 0 ≤ f x s + c * s ^ 6) ∧ (∀ y s, 0 ≤ g y s - c * s ^ 6) := by
  constructor
  · intro joint
    obtain ⟨c, left, right⟩ := (additive_transfer_iff (f · 1) (g · 1)).mp (fun x y => joint x y 1)
    have f0 : f 0 0 = 0 := by simpa using hf 0 0 0
    have g0 : g 0 0 = 0 := by simpa using hg 0 0 0
    refine ⟨c, scale_transfer hf left (fun x => by simpa [g0] using joint x 0 0), fun y s => ?_⟩
    have unit (z : Y) : 0 ≤ g z 1 + -c := by simpa [sub_eq_add_neg] using right z
    simpa [sub_eq_add_neg] using
      scale_transfer hg unit (fun z => by simpa [f0] using joint 0 z 0) y s
  · rintro ⟨c, left, right⟩ x y s
    linarith only [left x s, right y s]

/-- If only the total is homogeneous, move the separator trace `f 0 s` to
the right first. The resulting patch terms are individually homogeneous. -/
theorem scalar_transfer_of_homogeneous_sum {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (f : X → ℝ → ℝ) (g : Y → ℝ → ℝ)
    (homogeneous : ∀ (a : ℝ) x y s,
      f (a • x) (a * s) + g (a • y) (a * s) = a ^ 6 * (f x s + g y s))
    (joint : ∀ x y s, 0 ≤ f x s + g y s) :
    ∃ c : ℝ, (∀ x s, 0 ≤ f x s - f 0 s + c * s ^ 6) ∧
      (∀ y s, 0 ≤ f 0 s + g y s - c * s ^ 6) := by
  let left (x : X) (s : ℝ) := f x s - f 0 s
  let right (y : Y) (s : ℝ) := f 0 s + g y s
  have leftHomogeneous : HomogeneousSixth left := by
    intro a x s
    have hx := homogeneous a x 0 s
    have hz := homogeneous a 0 0 s
    simp only [smul_zero] at hx hz
    dsimp only [left]
    linarith only [hx, hz]
  have rightHomogeneous : HomogeneousSixth right := by
    intro a y s
    simpa only [right, smul_zero] using homogeneous a 0 y s
  apply (scalar_transfer_iff left right leftHomogeneous rightHomogeneous).mp
  intro x y s
  dsimp only [left, right]
  linarith only [joint x y s]

/-- Replay on physical states with a supplied jointly surjective decoder on
every scalar fiber. Only the decoded local sextics require homogeneity. -/
theorem scalar_admitted_transfer_iff {X Y : Type*} {P : ℝ → Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (decode : ∀ s, P s → X × Y) (onto : ∀ s, Function.Surjective (decode s))
    (f : X → ℝ → ℝ) (g : Y → ℝ → ℝ) (hf : HomogeneousSixth f) (hg : HomogeneousSixth g) :
    (∀ s p, 0 ≤ f (decode s p).1 s + g (decode s p).2 s) ↔
      ∃ c : ℝ, (∀ x s, 0 ≤ f x s + c * s ^ 6) ∧ (∀ y s, 0 ≤ g y s - c * s ^ 6) := by
  rw [← scalar_transfer_iff f g hf hg]
  constructor
  · intro joint x y s
    obtain ⟨p, hp⟩ := onto s (x, y)
    simpa only [hp] using joint s p
  · exact fun joint s p => joint _ _ s

end Max.SixthMomentSeparator

/-- info: 'Max.SixthMomentSeparator.admitted_fiber_transfer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SixthMomentSeparator.admitted_fiber_transfer_iff

/-- info: 'Max.SixthMomentSeparator.scalar_transfer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SixthMomentSeparator.scalar_transfer_iff
