import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIncrement
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGrowth

/-! # Polynomial Maxwell from the overlap of two families of physical paths

One original maximizer, one positive floor, one fixed receiver at a
largest strength and the entire original angular window are used.
Charge a remaining physical bias endpoint once for each sending site
whose transfer to this receiver loses a start reaching the endpoint.
A linear total in the population plus any fixed polynomial suffices.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGate

open Electrostatics Challenge Level SignSpread JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteMultiplicity JointWeakDeleteInventory
open JointWeakDeletePolynomialStep JointTailCensus JointTailNamed JointPolynomialCrowd
open JointMixedReached JointTailRoster JointPolynomialPrice JointWeakFloor RayReached
open JointMixedStar
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {A B a n : ℕ}

/-- The only unproved estimate is the upper bound on the summed angular charge. -/
def Test (n A B a : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
    Floor p q τ ∧ Hub q j ∧ bill s τ j ≤ ↑(A*maxCount n + B*n^a : ℕ)

def Target (A B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n A B a

theorem available (hn : 4 ≤ n) [NeZero n] :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
      (_s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
      Floor p q τ ∧ Hub q j := by
  obtain ⟨w,z,r,f,s⟩ := JointWeakDeleteGeneric.maximum hn
  obtain ⟨τ,h⟩ := exists_floor r.prepared.inj r.prepared.active r.net
  obtain ⟨j,big⟩ := JointMixedStar.choose w.2
  exact ⟨w.1,w.2,z,s,τ,j,r,f,h,big⟩

theorem recurrence (h : Target A B a) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, n * (maxCount n - maxCount (n-1)) ≤
      (65+2*A) * maxCount n + C * n^(max 56 a) := by
  obtain ⟨K,bd⟩ := JointPolynomialCrowd.bounds
  refine ⟨K+2*B,?_⟩
  filter_upwards [eventually_ge_atTop 128,h] with n hn ok
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,q,z,s,τ,j,r,f,good,hub,cap⟩ := ok
  exact JointMixedIncrement.bound hn r f hub s good (bd hn ⟨0,r.prepared.active 0⟩ s) cap

theorem isolated (h : Target A B a) :
    ∃ C : ℕ, IsolatedBound (fun n => C * n^(max (max 56 a) (132+4*A))) := by
  obtain ⟨C,rec⟩ := recurrence h
  rw [show 132+4*A = 2*(65+2*A)+2 by omega]
  exact JointWeakDeleteGrowth.isolated rec

theorem polynomial (h : Target A B a) : PolynomialMaxwell := by
  obtain ⟨C,rec⟩ := recurrence h
  exact JointWeakDeleteGrowth.polynomial rec

theorem forced (no : ¬PolynomialMaxwell) (A B a : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → ↑(A*maxCount n + B*n^a : ℕ) < bill s τ j := by
  have fail : ¬Target A B a := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGate
