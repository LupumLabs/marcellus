import Navier.HomPolyCapture.Meaning.StrictRatio
import Navier.Analysis.ShearColumnPanelData

/-!
# Dyadic endpoints of the eight-pair panel proposal

Compare the detector mass to 0.768 times the price gap. Each operand
fits four limbs, even though the reduced trial price does not. The
Fourier endpoint identification remains a separate premise.
-/

namespace Navier.HomPolyCapture.Meaning.ShearPanel

open Navier.Shear.Nonlinear.Column LaunchTail BranchPrice

set_option autoImplicit false

def detector : ℕ :=
  632174096600807530431095021449782883763411429933113754694491584201893897273

def reading : ℕ := 99154193039945127939781883892709

def lower : StrictRatio :=
  ⟨detector, 2^252, 10560328850181581409781511371214146739298219,
    120892581961462917470617600000000000000000000⟩

def upper : StrictRatio :=
  ⟨264008221254539535012424026914344866938869683,
    3022314549036572936765440000000000000000000000, detector, 2^252⟩

theorem accepted : (lower.Fits ∧ lower.Accepted) ∧ (upper.Fits ∧ upper.Accepted) := by
  have l : lower.Fits := ⟨rfl,rfl,rfl,rfl⟩
  have u : upper.Fits := ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨⟨l,(lower.accepted_iff l).mpr (by decide)⟩,
    ⟨u,(upper.accepted_iff u).mpr (by decide)⟩⟩

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {q : H} {y : ℝ}

theorem bracket (spend : c.spend = 3.404525) (mass : ‖q‖^2 = (detector:ℝ)/2^252)
    (terminal : y = (reading:ℝ)/2^105) :
    1.6769299013024158575 < trialPrice c q y ∧ trialPrice c q y < 1.6769299013024158576 := by
  have l := lower.bound accepted.1.1 accepted.1.2 (by decide) (e := ‖q‖^2)
    (by rw [mass]; norm_num [lower])
  have u := upper.bound accepted.2.1 accepted.2.2 (by decide)
    (e := (upper.num:ℝ)/upper.den) rfl
  have m : (upper.units:ℝ)/upper.scale = ‖q‖^2 := by rw [mass]; norm_num [upper]
  rw [m] at u
  rw [trialPrice,terminal,spend]
  norm_num [upper,lower,reading] at l u ⊢
  constructor <;> linarith only [l,u]

/-- Each row uses the original decimal scale, without conversion
through binary64 or the rounded summary maxima. -/
def cap (i : Fin 64) (field : Fin 6) : StrictRatio :=
  let r := Panel.rows.getD i.val ⟨0,0,0,0,0,0⟩
  match field with
  | 0 => ⟨r.sigma, Panel.scale, 51, 10⟩
  | 1 => ⟨r.gp, Panel.scale, 3, 1⟩
  | 2 => ⟨r.gu, Panel.scale, 28, 1⟩
  | 3 => ⟨r.rb, Panel.scale, 1, 125000000⟩
  | 4 => ⟨r.rp, Panel.scale, 67, 125000000⟩
  | 5 => ⟨r.ru, Panel.scale, 7, 5000000⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem ledger : ∀ i j, (cap i j).Fits ∧
    (cap i j).num * (cap i j).scale < (cap i j).units * (cap i j).den := by
  unfold StrictRatio.Fits
  decide +kernel

theorem caps (i : Fin 64) (field : Fin 6) :
    (cap i field).Fits ∧ (cap i field).Accepted :=
  ⟨(ledger i field).1, ((cap i field).accepted_iff (ledger i field).1).mpr (ledger i field).2⟩

/-- The captured comparisons discharge the price premise. Reconstructing
the fields and their panel energy tests remains external. -/
theorem center [InnerProductSpace ℝ H] {J : ℝ} {V : ℕ → Panel.Triple (ℝ → ℝ)}
    (spend : c.spend = 3.404525) (mass : ‖q‖^2 = (detector:ℝ)/2^252)
    (terminal : y = (reading:ℝ)/2^105)
    (e : Panel.Chain 63 Panel.width Panel.caps V (Panel.injection 0))
    (trace : ‖c.passive - q‖ ≤ (V 0).p Panel.width)
    (unit_reading : |c.amplitude (launch q) - y| ≤ (V 63).u Panel.width)
    (time : |J - price c| ≤ 0.00000000026) :
    J ∈ Set.Icc 1.676929858404074318 1.676929944200757961 := by
  obtain ⟨lo,hi⟩ := bracket spend mass terminal
  refine Panel.center_price e trace unit_reading ?_ time
  rw [abs_le]
  constructor <;> linarith only [lo,hi]

end Navier.HomPolyCapture.Meaning.ShearPanel

/-- info: 'Navier.HomPolyCapture.Meaning.ShearPanel.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearPanel.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearPanel.bracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearPanel.bracket

/-- info: 'Navier.HomPolyCapture.Meaning.ShearPanel.caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearPanel.caps

/-- info: 'Navier.HomPolyCapture.Meaning.ShearPanel.center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearPanel.center
