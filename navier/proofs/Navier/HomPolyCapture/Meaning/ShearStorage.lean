import Navier.HomPolyCapture.Meaning.StrictRatio
import Navier.Analysis.ShearStorageGrid

/-! #. The signed profile in backward time -/

namespace Navier.HomPolyCapture.Meaning.ShearStorage

open Navier.Shear Navier.Shear.Nonlinear Set MeasureTheory

set_option autoImplicit false

def knots : List ℕ := [
    0, 2312448, 4624896, 6921200, 9185021, 11402816, 13563486, 15658067, 17791735, 20035368,
    22408054, 24992819, 27815511, 30903995, 34288460, 38001738, 42079638, 46561304, 51489600,
    56911527, 62878679, 69447741, 76681029, 84647087, 93421341, 103086815, 113734918, 125466314,
    138391872, 152633718, 168326389, 185618107, 204672178, 225668537, 248805447, 274301373,
    302397044, 333357728, 367475737, 405073187, 446505039, 492162451, 542476471, 597922109,
    659022819, 726355442, 800555653, 882323962, 972432326, 1071731439, 1181158764, 1301747381,
    1434635742, 1581078419, 1742457948, 1920297881, 2116277169, 2332246016, 2570243342, 2832516035,
    3121540163, 3440044350, 3791035537, 4177827369, 4604071479]

def ticks (i : ℕ) : ℕ := knots[i]?.getD 0
def ceiling : StrictRatio := ⟨ticks 64, 10^8, 47, 1⟩

noncomputable def price (i : ℕ) : ℝ := (ticks i : ℝ) / 10^8

private theorem fits : ceiling.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem accepted : ceiling.Accepted := by
  rw [ceiling.accepted_iff fits]
  decide

theorem prices (i : ℕ) (hi : i < 64) :
    0 ≤ price i ∧ price i ≤ price (i+1) ∧ price (i+1) ≤ 47 := by
  have chain : ∀ j : Fin 64, ticks j.val ≤ ticks (j.val+1) ∧ ticks (j.val+1) ≤ ticks 64 := by
    decide
  obtain ⟨h, k⟩ := chain ⟨i, hi⟩
  have bound : price 64 < 47 := by
    simpa only [price, ceiling, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_one] using
      ceiling.bound fits accepted (by decide) rfl
  refine ⟨by unfold price; positivity, ?_, le_trans ?_ bound.le⟩
  · unfold price
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  · unfold price
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr k) (by positivity)

/-- Only the endpoint Fourier and physical comparison data remain external.
The Aeneas product bound supplies the uniform price ceiling. -/
theorem certified_weight {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : EnergyForms V H} {S : Set (ℝ → H)} {C : H → ℂ} {ε t : ℝ}
    {q : ResidualTrial S C ε t} {a : ObservableTest P q}
    (ht : t ∈ Icc (0:ℝ) 1) (radial : q.a ≤ q.μ)
    (cells : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : ℕ, i < 64 →
      64*(t-s)-i ∈ Ioo (0:ℝ) 1 → ∀ x : V,
      Joint.OnCell (t-s) (Joint.mix (64*(t-s)-i) (price i) (price (i+1)))
        (64*(price i-price (i+1))) (P.L x x) (a.B s (P.lift x) (P.lift x)) (‖P.lift x‖^2)) :
    ∃ p, LateStorage a p :=
  LateStorage.of_grid price ht radial prices cells

end Navier.HomPolyCapture.Meaning.ShearStorage

/-- info: 'Navier.HomPolyCapture.Meaning.ShearStorage.prices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearStorage.prices

/-- info: 'Navier.HomPolyCapture.Meaning.ShearStorage.certified_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearStorage.certified_weight
