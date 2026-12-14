import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Stability in physical-state and outgoing-wave difference coordinates.
The observation may have a kernel and may take values in a different space. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

structure History (X P : Type*) where
  state : X
  recent : P
  older : P

variable {X P : Type*} [NormedAddCommGroup X] [NormedAddCommGroup P]

noncomputable def History.weightedNorm (Y : History X P) : ℝ :=
  max ‖Y.state‖ (max (16 * ‖Y.recent‖) (8 * ‖Y.older‖))

theorem History.components_le (Y : History X P) :
    ‖Y.state‖ ≤ Y.weightedNorm ∧ 16 * ‖Y.recent‖ ≤ Y.weightedNorm ∧
    8 * ‖Y.older‖ ≤ Y.weightedNorm :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The first difference uses the observation of the *change* in physical state.
The old first difference fills the second memory slot. -/
def shift (H : X → P) (endpoint : History X P → X) (Y : History X P) : History X P :=
  ⟨endpoint Y, H (endpoint Y - Y.state), Y.recent⟩

def assembled (T : X → X) (U V : P → X) (Y : History X P) : X :=
  T Y.state + U Y.recent + V Y.older

/-- Pointwise norm bounds for the four blocks of the eliminated endpoint. -/
structure BlockBounds (h : ℝ) (T : X → X) (U V : P → X) : Prop where
  physical : ∀ x, ‖T x‖ ≤ (1 - h * (1 - 2 * h)) * ‖x‖
  increment : ∀ x, ‖T x - x‖ ≤ 3 * h * ‖x‖
  recent : ∀ d, ‖U d‖ ≤ 2 * h * ‖d‖
  older : ∀ e, ‖V e‖ ≤ h * ‖e‖

/-- The arithmetic for the three distinct rows, including the first row's slack. -/
theorem row_coefficients {h : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1/64) :
    1 - h * (1 - 2*h) + 2*h/16 + h/8 ≤ 1 - 5*h/8 ∧
    1 - 5*h/8 ≤ 1 - h/2 ∧
    16 * (3*h + 2*h/16 + h/8) = 52*h ∧
    52*h ≤ 1 - h/2 ∧ (8/16 : ℝ) ≤ 1 - h/2 := by
  refine ⟨?_, by linarith, by ring, by linarith, by linarith⟩
  nlinarith [mul_nonneg hh (show 0 ≤ 1/16 - h by linarith)]

private theorem norm_three_le (u v w : X) : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private theorem estimated_row (Y : History X P) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {u v w : X}
    (hu : ‖u‖ ≤ a * ‖Y.state‖) (hv : ‖v‖ ≤ b * ‖Y.recent‖)
    (hw : ‖w‖ ≤ c * ‖Y.older‖) :
    ‖u + v + w‖ ≤ (a + b/16 + c/8) * Y.weightedNorm := by
  obtain ⟨hx, hd, he⟩ := Y.components_le
  calc
    _ ≤ ‖u‖ + ‖v‖ + ‖w‖ := norm_three_le _ _ _
    _ ≤ a * Y.weightedNorm + b * (Y.weightedNorm / 16) + c * (Y.weightedNorm / 8) :=
      add_le_add (add_le_add (hu.trans (mul_le_mul_of_nonneg_left hx ha))
        (hv.trans (mul_le_mul_of_nonneg_left (by linarith only [hd]) hb)))
        (hw.trans (mul_le_mul_of_nonneg_left (by linarith only [he]) hc))
    _ = _ := by ring

/-- The three weighted component bounds of one shifted update. -/
theorem shift_rows {h : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1/64)
    {T : X → X} {U V : P → X} (blocks : BlockBounds h T U V)
    {H : X → P} (obs : ∀ u, ‖H u‖ ≤ ‖u‖) (Y : History X P) :
    let Z := shift H (assembled T U V) Y
    ‖Z.state‖ ≤ (1-5*h/8)*Y.weightedNorm ∧
    16*‖Z.recent‖ ≤ 52*h*Y.weightedNorm ∧ 8*‖Z.older‖ ≤ (1/2)*Y.weightedNorm := by
  have hN := (norm_nonneg Y.state).trans Y.components_le.1
  obtain ⟨hp, _, hi, _, _⟩ := row_coefficients hh hs
  have hb : 0 ≤ 1 - h*(1-2*h) := by nlinarith [sq_nonneg h]
  have h2 : 0 ≤ 2*h := by positivity
  have h3 : 0 ≤ 3*h := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact (estimated_row Y _ _ _ hb h2 hh (blocks.physical _) (blocks.recent _)
      (blocks.older _)).trans (mul_le_mul_of_nonneg_right hp hN)
  · have hincr : assembled T U V Y - Y.state =
        (T Y.state - Y.state) + U Y.recent + V Y.older := by unfold assembled; abel
    have hdelta := obs (assembled T U V Y - Y.state)
    rw [hincr] at hdelta
    have hrow := hdelta.trans (estimated_row Y _ _ _ h3 h2 hh
      (blocks.increment _) (blocks.recent _) (blocks.older _))
    change 16 * ‖H (assembled T U V Y - Y.state)‖ ≤ _
    rw [hincr]
    calc
      _ ≤ 16 * ((3*h + 2*h/16 + h/8) * Y.weightedNorm) :=
        mul_le_mul_of_nonneg_left hrow (by norm_num)
      _ = (52*h) * Y.weightedNorm := by rw [← mul_assoc, hi]
  · change 8 * ‖Y.recent‖ ≤ _
    linarith only [Y.components_le.2.1]

/-- One application of the actual shift contracts in the 16/8 norm. -/
theorem shift_contracts {h : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1/64)
    {T : X → X} {U V : P → X} (blocks : BlockBounds h T U V)
    {H : X → P} (obs : ∀ u, ‖H u‖ ≤ ‖u‖) (Y : History X P) :
    (shift H (assembled T U V) Y).weightedNorm ≤ (1-h/2)*Y.weightedNorm := by
  obtain ⟨x,d,e⟩ := shift_rows hh hs blocks obs Y
  obtain ⟨_, hx, _, hd, he⟩ := row_coefficients hh hs
  have hN := (norm_nonneg Y.state).trans Y.components_le.1
  exact max_le (x.trans (mul_le_mul_of_nonneg_right hx hN))
    (max_le (d.trans (mul_le_mul_of_nonneg_right hd hN))
      (e.trans (mul_le_mul_of_nonneg_right (by linarith only [he]) hN)))

/-- The propagator bound is uniform over all macro counts and all admitted step lengths. -/
theorem shift_iterate {h : ℝ} (hh : 0 ≤ h) (hs : h ≤ 1/64)
    {T : X → X} {U V : P → X} (blocks : BlockBounds h T U V)
    {H : X → P} (obs : ∀ u, ‖H u‖ ≤ ‖u‖) (Y : History X P) (n : ℕ) :
    ((shift H (assembled T U V))^[n] Y).weightedNorm ≤ (1 - h/2)^n * Y.weightedNorm := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (shift_contracts hh hs blocks obs _).trans
      ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq (mul_assoc _ _ _).symm)

theorem geometric_le_exp {h : ℝ} (hs : h ≤ 1/64) (n : ℕ) :
    (1 - h/2)^n ≤ Real.exp (-(n : ℝ)*h/2) := by
  have hq : 1 - h/2 ≤ Real.exp (-h/2) := by
    linarith only [Real.add_one_le_exp (-h/2)]
  calc
    _ ≤ (Real.exp (-h/2))^n := pow_le_pow_left₀ (by linarith) hq n
    _ = Real.exp ((n : ℝ)*(-h/2)) := (Real.exp_nat_mul _ _).symm
    _ = _ := by congr 1; ring

end Navier.Semantics.RadauHistoryContraction
