import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCharge

/-! # A weighted criterion requiring only local sender tests and replacements

The single largest receiver is chosen on the same full array as the
remaining angular mass. Above a fixed integer cutoff l, pay n−1 on
the named rows where more than l opposing donors fail both tests.
The bound allows full credit for fresh shortened roots as before.
The criterion remains open. No regularity of the bias terminal
beyond the underlying reached estimates is imposed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTarget

open Electrostatics Level Challenge SignSpread JointWeakDeleteGeneric
open JointWeakDeleteCharge JointMixedStar JointWeakFloor JointMixedReplacement
open Filter
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n r l A B a : ℕ}

def Test (n r l A B a : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
    Floor p q τ ∧ Hub q j ∧
    ↑(n-1 : ℕ) * mass s τ j r l ≤ ↑(returned p q j + A*maxCount n + B*n^a : ℕ)

/-- The heavy rows are selected using only their local transfer tests and signs. -/
def Target (r l A B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n r l A B a

theorem sufficient (h : Target r l A B a) : JointMixedRelief.Target r (A+l) B a := by
  filter_upwards [h] with n yes
  intro instanceN
  obtain ⟨p,q,z,s,τ,j,ok,full,floor,hub,price⟩ := yes
  have hp := ok.prepared.inj
  have hq := ok.prepared.active
  refine ⟨p,q,z,s,τ,j,ok,full,floor,hub,?_⟩
  apply (JointWeakDeleteCharge.bound ⟨j,hq j⟩ s τ j r).trans
  apply (truncate hp hq s τ j r l).trans
  apply (add_le_add le_rfl price).trans_eq
  push_cast
  ring

theorem recurrence (hr : 1 ≤ r) (h : Target r l A B a) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, n * (maxCount n - maxCount (n-1)) ≤
      (2*(A+l+r*64)+1)*maxCount n + C*n^(max a 56) :=
  JointMixedRelief.recurrence hr (sufficient h)

theorem polynomial (hr : 1 ≤ r) (h : Target r l A B a) : PolynomialMaxwell :=
  JointMixedRelief.polynomial hr (sufficient h)

theorem forced (no : ¬PolynomialMaxwell) (hr : 1 ≤ r) (l A B a : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j →
        ↑(returned p q j + A*maxCount n + B*n^a : ℕ) < ↑(n-1 : ℕ) * mass s τ j r l := by
  have fail : ¬Target r l A B a := fun h => no (polynomial hr h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTarget
