import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePrices
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteThick

/-! # Conditional polynomial recurrence from a plane at each heavy row

One receiver of greatest charge magnitude is fixed for the whole
maximizing array. Only missed opposing senders are budgeted against
new shortened roots, a constant per original root, and a polynomial
error. The estimate is open. On generic arrays the finite-menu bill
is necessary for this criterion, even with sender-specific matrices.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialPlan

open Electrostatics Level Challenge SignSpread JointWeakDeleteGeneric
open JointWeakDeletePrices JointWeakDeletePlane JointMixedStar JointWeakFloor
open JointMixedReplacement Filter
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n r A B a : ℕ}

def Test (n r A B a : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (ask : Space → ℕ),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Plan s τ j r ask ∧
      cost s τ r ask ≤ ↑(returned p q j + A*maxCount n + B*n^a : ℕ)

/-- A sufficient estimate allowing a separately chosen normal at each start. -/
def Target (r A B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n r A B a

theorem sufficient (h : Target r A B a) : JointMixedRelief.Target r A B a := by
  filter_upwards [h] with n ok
  intro inst
  obtain ⟨p,q,z,s,τ,j,ask,ready,full,f,hub,plan,price⟩ := ok
  exact ⟨p,q,z,s,τ,j,ready,full,f,hub,(actual ⟨j,ready.prepared.active j⟩ plan).trans price⟩

theorem recurrence (hr : 1 ≤ r) (h : Target r A B a) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, n * (maxCount n - maxCount (n-1)) ≤
      (2*(A+r*64)+1)*maxCount n + C*n^(max a 56) :=
  JointMixedRelief.recurrence hr (sufficient h)

theorem polynomial (hr : 1 ≤ r) (h : Target r A B a) : PolynomialMaxwell :=
  JointMixedRelief.polynomial hr (sufficient h)

theorem blocked [NeZero n] (hn : 512 ≤ n) {p : Fin n → Space} {q : Fin n → ℝ}
    {z : Fin (maxCount n) → Space} {s : Sample p q 0 z} {τ c : ℝ} {j : Fin n}
    (ready : Ready p q) (f : Floor p q τ) (hc : 0 ≤ c) (th : Thick p q c)
    (high : ↑(returned p q j + A*maxCount n + B*n^a : ℕ) < bill s τ j r) :
    ∀ ask, Plan s τ j r ask →
      ↑(returned p q j + A*maxCount n + B*n^a : ℕ) < cost s τ r ask :=
  fun _ plan => high.trans_le
    (necessary hn ready.prepared.inj ready.prepared.active f hc th plan)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialPlan
