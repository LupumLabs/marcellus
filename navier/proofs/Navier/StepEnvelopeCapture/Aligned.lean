import Navier.StepEnvelopeCapture.Value
import Mathlib.Analysis.Real.Sqrt

/-! The common exponent ordering and zero/overflow dispatch for the sum,
maximum and Euclidean norm. -/

namespace Navier.StepEnvelopeCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture NavierStepRootsCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false
noncomputable section

/-- No assumption on the bits returned by the library approximations. -/
structure Hints where
  norm : Positive → Positive → U64
  square : Positive → U64
  cube : Positive → U64

def aligned (k : Positive → Positive → Result Amount) : Amount → Amount → Result Amount
  | .zero, b => ok b
  | a, .zero => ok a
  | .finite a, .finite b => if b.exp.val ≤ a.exp.val then k a b else k b a
  | _, _ => ok .overflow

private theorem both (k : Positive → Positive → Result Amount) (f : ℝ → ℝ → ℝ)
    (zero : ∀ x, 0 ≤ x → f 0 x = x) (symm : ∀ x y, f x y = f y x)
    (inputs : ∀ a b : Positive, b.exp.val ≤ a.exp.val → ∀ x y, 0 ≤ x → 0 ≤ y →
      x ≤ a.value → y ≤ b.value → k a b ⦃ c => Covers c (f x y) ⦄)
    {a b : Amount} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : Covers a x) (hb : Covers b y) :
    aligned k a b ⦃ c => Covers c (f x y) ⦄ := by
  cases a with
  | zero =>
    rw [aligned, spec_ok, le_antisymm (show x ≤ 0 from ha) hx, zero _ hy]
    exact hb
  | overflow => cases b <;> simp [aligned, Covers]
  | finite a =>
    cases b with
    | zero =>
      simp only [aligned, spec_ok]
      rw [le_antisymm (show y ≤ 0 from hb) hy, symm, zero _ hx]
      exact ha
    | overflow => simp [aligned, Covers]
    | finite b =>
      rw [aligned]
      split
      · exact inputs a b (by assumption) x y hx hy ha hb
      · rw [symm x y]
        exact inputs b a (by omega) y x hy hx hb ha

def sum (a b : Positive) : Result Amount := do
  let p ← significand.sum a.sig b.sig (gap a b)
  upper a.exp.val p

theorem add_spec {a b : Amount} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : Covers a x) (hb : Covers b y) :
    aligned sum a b ⦃ c => Covers c (x + y) ⦄ := by
  refine both sum (· + ·) (fun _ _ => zero_add _) add_comm ?_ hx hy ha hb
  intro u v order x y _ _ xle yle
  obtain ⟨p, run, _, _, bound⟩ := spec_imp_exists
    (StepSignificandCapture.sum_spec _ _ _ _ u.norm v.norm (gap u v))
  specialize bound u.exp.val
  rw [gap_eq u v order] at bound
  obtain ⟨z, up, cert⟩ := spec_imp_exists (ceiling_upper _ _ _ bound)
  simp only [sum, run, bind_tc_ok, up, spec_ok]
  exact cert.weaken (add_le_add xle yle)

def norm (h : Hints) (a b : Positive) : Result Amount := do
  let p ← roots.hypot a.sig b.sig (gap a b) (h.norm a b)
  upper a.exp.val p

theorem hypot_spec (h : Hints) {a b : Amount} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : Covers a x) (hb : Covers b y) :
    aligned (norm h) a b ⦃ c => Covers c (Real.sqrt (x^2 + y^2)) ⦄ := by
  refine both (norm h) (fun x y => Real.sqrt (x^2 + y^2))
    (fun y hy => by simp [Real.sqrt_sq hy]) (fun x y => by rw [add_comm]) ?_ hx hy ha hb
  intro u v order x y x0 y0 xle yle
  obtain ⟨p, run, _, _, q, normal, bound⟩ := spec_imp_exists
    (StepRootsCapture.hypot_spec _ _ _ _ u.norm v.norm (gap u v) (h.norm u v))
  specialize bound u.exp.val
  rw [gap_eq u v order] at bound
  obtain ⟨z, up, cert⟩ := spec_imp_exists (upper_spec p u.exp.val q normal)
  simp only [norm, run, bind_tc_ok, up, spec_ok]
  apply cert.weaken
  apply (Real.sqrt_le_iff).mpr
  exact ⟨mul_nonneg (by positivity) (zpow_pos (by norm_num) _).le,
    (add_le_add (pow_le_pow_left₀ x0 xle 2) (pow_le_pow_left₀ y0 yle 2)).trans bound.2⟩

private theorem ordered_value (a b : Positive)
    (order : a.exp.val < b.exp.val ∨ (a.exp.val = b.exp.val ∧ a.sig.val ≤ b.sig.val)) :
    a.value ≤ b.value := by
  have nz : (2:ℝ) ≠ 0 := by norm_num
  rcases order with strict | ⟨same, le⟩
  · calc
      _ ≤ ((2*bit : ℕ) : ℝ) * 2^(b.exp.val - 52 - 1) :=
        mul_le_mul (Nat.cast_le.mpr a.norm.high.le) (zpow_le_zpow_right₀ (by norm_num) (by omega))
          (zpow_pos (by norm_num) _).le (by positivity)
      _ = rate bit b.exp.val := by
        rw [rate, Nat.cast_mul, Nat.cast_ofNat, zpow_sub₀ nz (b.exp.val-52) 1, zpow_one]
        ring
      _ ≤ b.value := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b.norm.low)
        (zpow_pos (by norm_num) _).le
  · rw [a.norm.encoded, b.norm.encoded] at le
    rw [Positive.value, same]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zpow_pos (by norm_num) _).le

def higher (a b : Positive) : Result Amount :=
  if a.exp.val = b.exp.val ∧ a.sig.val < b.sig.val then ok (.finite b) else ok (.finite a)

theorem max_spec {a b : Amount} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : Covers a x) (hb : Covers b y) :
    aligned higher a b ⦃ c => Covers c (max x y) ⦄ := by
  refine both higher max (fun _ h => max_eq_right h) max_comm ?_ hx hy ha hb
  intro u v order x y _ _ xle yle
  unfold higher
  split
  · rename_i h
    exact max_le (xle.trans (ordered_value u v (.inr ⟨h.1, h.2.le⟩))) yle
  · rename_i h
    exact max_le xle (yle.trans (ordered_value v u (by omega)))

end
end Navier.StepEnvelopeCapture
