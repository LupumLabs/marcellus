import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCover
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCancel
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveJetShort

/-! # Two possible obstructions to the shared real chart

Use one radius T = gap/(768nD). If the measured chart test fails,
either every first-n axial coefficient and every normalized source
power sum is small at T, or the two Bézout identities are expensive for
one explicitly dominant order in every admissible real frame. The price
is measured at unit radius and is invariant under scaling all charges.
No uniqueness of the winner or of the selected radius is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFailure

open Electrostatics Conditioned BranchJetPick BranchJetMeasure BranchJetMenu BranchJetCover
open HeightAdaptiveDecay HeightAdaptivePower BranchJetExpansion
open SplitScale (gap gap_pos)

set_option autoImplicit false
noncomputable section

variable {n m k d K J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {D r : ℝ}

def Cancelled (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (D : ℝ) (K : ℕ) : Prop :=
  let M := gap p c * slope p q c / 2^K
  Initial p q c (outer p c D) M ∧
    ∀ z : NullDirection, ‖z.u‖ = 1 → ∀ j < n, ‖power p q c (outer p c D) z j‖ ≤ 2*M

def Refused (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (D : ℝ) (d : ℕ) : Prop :=
  ∃ m k r, Wins p q c D m ∧ m ≤ d ∧ Picked p q c D m k r ∧ ¬ Priced p q c k D

theorem outer_control (off : ∀ i, c ≠ p i) (dp : 1 ≤ D) (w : Wins p q c D m) :
    Controls p q c (outer p c D / 192) (amp p q c (outer p c D) m) := by
  have dd := zero_lt_one.trans_le dp
  have tp := positive off dd
  refine ⟨off,by positivity,nonneg ..,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (192:ℝ) ≠ 0),outer,mul_div_assoc',div_le_iff₀]
    · have h := mul_le_mul_of_nonneg_left dp
        (show 0 ≤ 768*n*gap p c by have := gap_pos off; positivity)
      linarith only [h,show 0 ≤ (n:ℝ)*gap p c by have := gap_pos off; positivity]
    have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
    positivity
  rw [mul_div_cancel₀ _ (by norm_num : (192:ℝ) ≠ 0)]
  apply initial off
  intro j hj
  rw [identity p q c tp,identity p q c tp]
  exact w.upper j hj

theorem ready (off : ∀ i, c ≠ p i) (dp : 1 ≤ D) (h : Picked p q c D m k r)
    (md : m ≤ d) (budget : loss n d D ≤ 2^J) (price : Priced p q c k D) :
    HeightAdaptiveJetCover.Ready p q J c := by
  obtain ⟨F,B,cert⟩ := h.witness off dp price
  apply HeightAdaptiveJetRate.centre cert
  exact (room dp h md).trans
    (mul_le_mul_of_nonneg_right budget (mul_nonneg h.pos.le cert.lo.le))

theorem failure (inj : Function.Injective p) (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (dp : 1 ≤ D) (budget : loss n d D ≤ 2^J) (order : 12*2^K ≤ (12*n*D)^(d+1))
    (miss : ¬HeightAdaptiveJetShort.Measured p q K J c) :
    Cancelled p q c D K ∨ Refused p q c D d := by
  obtain ⟨m,w⟩ := winner inj live root.1 (zero_lt_one.trans_le dp)
  by_cases h : Initial p q c (outer p c D) (gap p c*slope p q c/2^K)
  · exact Or.inl ⟨h,fun _ one => HeightAdaptiveDecay.start root.1 h one⟩
  have md : m ≤ d := le_of_not_gt fun late =>
    h (BranchJetCancel.small root.1 dp w late order)
  obtain ⟨k,r,sel⟩ := pick root dp w
  refine Or.inr ⟨m,k,r,w,md,sel,fun price => miss
    ⟨ready root.1 dp sel md budget price,_,_,outer_control root.1 dp w,?_⟩⟩
  rw [HeightAdaptiveJetSignal.Signal,mul_div_cancel₀ _ (by norm_num : (192:ℝ) ≠ 0)]
  exact h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetFailure
