import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOriginal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionConfine

/-! # The unpaid off-band alternative on the original angular remainder

For each arriving label satisfying the off-band and transverse tests,
one frame contains the entire physical lift. One component of this
frame contains many original starts and refuses both comparisons.
That component need not contain the given label.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionWitness

open Electrostatics Level RayIntegral Resolution JointTailRoster JointTailNamed
open JointWeakFloor JointTailGrid JointPolynomialPrice JointPolynomialCrowd
open RayPruneSectionInterval RayPruneSectionGraph RayPruneSectionTrace
open RayPruneSectionTicket RayPruneSectionEvent RayPruneSectionMany
open RayPruneSectionOriginal Set

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {j : Fin m} {τ : ℝ} {y : Space}

def scale (n : ℕ) := JointTailChord.bits (bits n) (bits n)

def Rich (s : Sample p q 0 z) (j : Fin m) (y : Space) :=
  ∃ (i l : Fin n) (f : Frame p q) (r R v : ℝ),
    f.x = z j ∧ f.a = bearing p q y ∧ f.c = p i ∧ f.s = RayLengths.group p i l ∧
    f.L = bits n ∧ f.K = bits n ∧
    r = left p q i l (scale n) ∧ R = right p i l (scale n) ∧
    Complete f r R ∧ JointTailTrace.path p q (z j) (field p q y) ⊆ strip f r R ∧
    v ∈ frontier (patch f r R) ∧ ↑(6*linear n+2 : ℕ) < (part s f r R v).encard ∧
    ¬ Ticket (height f) (connectedComponentIn (patch f r R) v) (linear n) ∧
    ¬ Ticket (rate f) (connectedComponentIn (patch f r R) v) (linear n)

theorem witness (s : Sample p q 0 z) (miss : y ∈ leftOver s τ) (arr : arrives s j y)
    (ann : RayPruneSectionConfine.Annulus p q (z j) y (bits n) (bits n)) :
    Rich s j y := by
  obtain ⟨i,l,e,_,lay,act,test,all⟩ := ann
  have init := all _ ⟨_,subset_closure (JointTailLong.start s j y),rfl⟩
  let f : Frame p q := ⟨p i,RayLengths.group p i l,z j,e,bearing p q y,
    bits n,bits n,lay,init.2,test⟩
  let r := left p q i l (scale n)
  let R := right p i l (scale n)
  have full : Complete f r R := fun _ ht => wide act ht.1 ht.2
  have large : 4*(6*linear n+2) < (roster z (strip f r R)).card :=
    dense s miss arr init.1
  obtain ⟨v,hv,high⟩ := numerous s full large
  exact ⟨i,l,f,r,R,v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,full,
    fun t ht => (all t ht).1,hv,high,fail s full high⟩

omit [NeZero n] in
theorem affordable {b : ℕ} (high : 2^(b+8) ≤ n) :
    2 * scale n + b + 38 ≤ linear n := by
  have ht : b+8 ≤ bits n := Nat.le_log_of_pow_le (by decide) high
  change 2 * (bits n + bits n + 5) + b + 38 ≤ 2^(bits n)
  have room (t : ℕ) (le : 8 ≤ t) : 5*t+48 ≤ 2^t := by
    induction t,le using Nat.le_induction with
    | base => decide
    | succ t _ ih => rw [pow_succ]; omega
  have := room _ (show 8 ≤ bits n by omega)
  omega

theorem actual :
    ∃ N : ℕ, ∀ {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space} {τ : ℝ} {y : Space} {j : Fin m},
      N ≤ n → Function.Injective p → (∀ i, q i ≠ 0) → Floor p q τ →
      ∀ s : Sample p q 0 z, y ∈ leftOver s τ → arrives s j y →
        ¬ BranchSpectrum.Flat p q (z j) (bits n) →
        ¬ band p q (scale n) (z j) → Rich s j y := by
  obtain ⟨C,bounds⟩ := RayShiftMixedRate.universal
  obtain ⟨b,price⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨2^(b+8),?_⟩
  intro n m _ p q z τ y j high hp hq h s miss arr strong out
  exact witness s miss arr (RayPruneSectionConfine.annular hp hq h bounds price.le
    (affordable high) s miss.1.1 arr strong out)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionWitness
