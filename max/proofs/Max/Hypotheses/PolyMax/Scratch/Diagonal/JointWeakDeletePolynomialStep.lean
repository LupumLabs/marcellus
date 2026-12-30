import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGeneric
import Max.Hypotheses.PolyMax.Challenge.Bound

/-! # Polynomial loss in one exact shortening

A receipt at size n supplies distinct regular observations on a
single (n−1)-site array. Its positions and strengths come from one
directed merge of a full regular maximizer. No signed count is used
as a substitute for the survivors. The recurrence is valid separately
at every size carrying such a receipt.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialStep

open Electrostatics Challenge SignSpread Chamber Height
open JointWeakDeleteGeneric JointWeakDeleteMerge JointWeakDeleteTips
open JointWeakDeleteFamily JointWeakDeleteIndex

set_option autoImplicit false
noncomputable section

variable {n m L C a : ℕ}

/-- Remove i and deposit its entire charge on j. The surviving
observations must all be regular for this particular array. -/
def Survives (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) (L : ℕ) :=
  let A := drop p (merge q i j) i
  Good (parameters A.1 A.2) ∧
    ∃ y : Fin ((all p q).card - L) → Space, Function.Injective y ∧
      ∀ k, Nondegenerate A.1 A.2 (y k)

/-- The input and the directed edge are both chosen before the survivors. -/
def Paid : ℕ → ℕ → Prop
  | 0, _ => False
  | m+1, L => ∃ (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)),
      Ready p q ∧ DeleteStart.Full p q ∧ Directed q i j ∧ Survives p q i j L

theorem step (hn : 2 ≤ n) (h : Paid n L) :
    maxCount n ≤ maxCount (n-1) + L := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨p,q,i,j,_,full,_,_,y,inj,reg⟩ := h
    have bound := JointWeakDeleteCount.regular_bound (by omega : 0 < m) inj reg
    have eq : (all p q).card = maxCount (m+1) :=
      (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full
    rw [Fintype.card_fin,eq] at bound
    rw [Nat.succ_sub_one]
    omega

/-- The +5 lower bound applies to unsigned receipts at every size. -/
theorem necessary (hn : 4 ≤ n) (h : Paid n L) : 5 ≤ L := by
  have := step (by omega) h
  have := JointWeakDeleteMaximum.five hn
  omega

/-- Unroll one step per size. The base takes care of every finite prefix. -/
theorem sum {b : ℕ} (hb : 0 < b)
    (next : ∀ n, b < n → maxCount n ≤ maxCount (n-1) + C * n^a)
    (hn : 0 < n) : maxCount n ≤ maxCount b + n * (C * n^a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases small : n+1 ≤ b
    · exact (maxCount_mono hn small).trans (Nat.le_add_right ..)
    have mul : C * n^a ≤ C * (n+1)^a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    have now := (ih (by omega)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left n mul) (maxCount b))
    have inc := next (n+1) (by omega)
    rw [Nat.succ_sub_one] at inc
    rw [Nat.succ_mul]
    omega

theorem explicit {b : ℕ} (hb : 0 < b)
    (next : ∀ n, b < n → maxCount n ≤ maxCount (n-1) + C * n^a) :
    IsolatedBound (fun n => (maxCount b + C) * n^(a+1)) := by
  apply (bound_iff_isolated _).mp
  apply (bound_iff_maxCount _).mpr
  intro n hn
  refine (sum hb next hn).trans ?_
  have h := Nat.mul_le_mul_left (maxCount b)
    (show 1 ≤ n^(a+1) from Nat.one_le_pow (a+1) n hn)
  rw [Nat.mul_one] at h
  rw [Nat.add_mul,show n * (C * n^a) = C * n^(a+1) by ring]
  exact Nat.add_le_add_right h _

/-- An open, unsigned sufficient condition with no angular hypotheses. -/
def Budget (C a : ℕ) := ∀ n, 4 ≤ n → Paid n (C * n^a)

theorem polynomial (h : Budget C a) :
    IsolatedBound (fun n => (maxCount 3 + C) * n^(a+1)) :=
  explicit (by decide : 0 < 3) fun n hn => step (by omega) (h n hn)

theorem maxwell (h : Budget C a) : PolynomialMaxwell :=
  ⟨maxCount 3 + C,a+1,polynomial h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialStep
