import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalKept
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialGate

/-! # Isolating the cost of the empty test set in K261

Even before the section is sampled, a bound on the initial
minority term alone implies a direct bound on the full maximum.
The coefficient of the maximum affects only the starting size.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalSnapshot

open Electrostatics Challenge Level SignSpread RaySurface JointWeakDeleteGeneric
open JointMixedKept JointMixedSectionPrice JointWeakFloor JointTailCensus
open JointMixedConfinement JointMixedRepeat JointMixedStationary Filter Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n A B d : ℕ}

def Initial (n A B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (b : ℝ) (u : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q b ∧ Cheap s b u ∧
      ∃ l ≤ 18, n * charge p q (kept s b 8 u) 18 l ≤ A*maxCount n + B*n^d

def Target (A B d : ℕ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Initial n A B d

theorem initial (h : JointMixedSnapshotTarget.Target A B d) : Target A B d := by
  filter_upwards [h] with n test
  intro _
  obtain ⟨p,q,z,s,b,j,u,r,f,g,_,obs,I,live,_,l,le,τ,_,_,pay⟩ := test
  have zero := pay ∅ (by simp)
  rw [card_empty,zero_add,mul_left_comm] at zero
  exact ⟨p,q,z,s,b,u,r,f,g,obs,l,le,le_of_mul_le_mul_left zero (card_pos.mpr live)⟩

theorem absorb {K m v : ℕ} (big : 2*(2*A+140) ≤ n)
    (low : n*m ≤ 2*v + 140*m + K*n^62) (high : v ≤ A*m+B*n^d) :
    m ≤ (4*B+2*K)*n^(max 61 (d-1)) := by
  have pos : 0 < n := by omega
  have small := Nat.mul_le_mul_right m big
  have pay : n*m ≤ 4*(B*n^d)+2*(K*n^62) := by
    rw [mul_assoc 2,add_mul,mul_assoc 2] at small
    omega
  let e := max 61 (d-1)
  have h := Nat.mul_le_mul_left B (Nat.pow_le_pow_right pos (show d ≤ e+1 by unfold e; omega))
  have g := Nat.mul_le_mul_left K (Nat.pow_le_pow_right pos (show 62 ≤ e+1 by unfold e; omega))
  apply le_of_mul_le_mul_left _ pos
  exact (pay.trans (Nat.add_le_add (Nat.mul_le_mul_left 4 h)
    (Nat.mul_le_mul_left 2 g))).trans_eq (by unfold e; ring)

theorem direct (h : Target A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(max 61 (d-1))) := by
  obtain ⟨K,price⟩ := JointGlobalKept.lower
  apply JointPolynomialGate.extend (c := 4*B+2*K)
  filter_upwards [h,eventually_ge_atTop 200000000,eventually_ge_atTop (2*(2*A+140))]
    with n test hn big
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,q,z,s,b,u,r,f,g,obs,l,le,hi⟩ := test
  have lo := price hn r f g s obs l le
  exact absorb big (lo.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos n)
      (show max 56 (3*l+8) ≤ 62 by omega)))
    _)) hi

theorem degree (h : JointMixedSnapshotTarget.Target A B d) :
    ∃ C : ℕ, IsolatedBound (fun n => C*n^(max 61 (d-1))) :=
  direct (initial h)

theorem forced (no : ¬ PolynomialMaxwell) (A B d : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (b : ℝ) (u : Plane),
        Ready p q → DeleteStart.Full p q → Floor p q b → Cheap s b u → ∀ l ≤ 18,
        A*maxCount n + B*n^d < n * charge p q (kept s b 8 u) 18 l := by
  have fail : ¬ Target A B d := by
    intro h
    obtain ⟨C,cap⟩ := direct h
    exact no ⟨C,_,cap⟩
  unfold Target Initial at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalSnapshot
