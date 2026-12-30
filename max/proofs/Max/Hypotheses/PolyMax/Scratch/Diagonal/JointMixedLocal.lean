import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTiles

/-! # One local inequality implying Polynomial Maxwell

Fix k before choosing the maximizing arrays. In one occupied component
fix k+1 senders into the designated receiver. Count only the remaining
bias positions reached by a start that stops for every listed sender.
A polynomial bound uniform over these local choices suffices.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLocal

open Electrostatics Level Challenge Resolution JointWeakFloor JointTailNamed
open JointMixedReached JointMixedProfile JointMixedOverlap JointMixedStar
open JointPolynomialCrowd JointPolynomialPrice JointTailRoster JointTailComponent
open RayDirection RayReached RaySurface RayAngle RayAtlas RayIntegral
open JointMixedMenu JointMixedOwners RayPruneSectionOriginal
open JointMixedTiles JointWeakDeleteGeneric SignSpread
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n k B a C : ℕ}

def Test (n k B a : ℕ) [NeZero n] :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : Ready p q),
    DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧
      ∀ v ∈ menu p r.prepared.active j k,
        JointMixedTiles.amount s τ j v ≤ ↑(B*n^a : ℕ)

/-- Existence of a single eligible witness at each sufficiently large size. -/
def Local (k B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n k B a

theorem price (hn : 128 ≤ n) [NeZero n] (h : Test n k B a)
    (count : ∀ (p : Fin n → Space) {q : Fin n → ℝ} (hq : ∀ i, q i ≠ 0) (j : Fin n),
      (menu p hq j k).card ≤ C*n^(k+5)) :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
      (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
      Floor p q τ ∧ Hub q j ∧
      ↑(n-1 : ℕ) * JointMixedProfile.price s τ j (2*k) ≤ ↑((C*B+32)*n^(k+a+6) : ℕ) := by
  obtain ⟨p,q,z,s,τ,j,r,f,g,hub,cap⟩ := h
  refine ⟨p,q,z,s,τ,j,r,f,g,hub,?_⟩
  have charge := JointMixedTiles.debit r.prepared.inj r.prepared.active s τ j k
  have pay := charge.trans (add_le_add (Finset.sum_le_sum cap) le_rfl)
  rw [Finset.sum_const,nsmul_eq_mul] at pay
  apply (mul_le_mul_right pay _).trans
  have rate : (n-1)*((menu p r.prepared.active j k).card * (B*n^a) + 32*n^3) ≤
      (C*B+32)*n^(k+a+6) := by
    refine (Nat.mul_le_mul (Nat.sub_le n 1) (Nat.add_le_add
      (Nat.mul_le_mul_right _ (count p r.prepared.active j))
      (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by omega : 0 < n)
        (show 3 ≤ k+a+5 by omega))))).trans_eq ?_
    ring
  exact_mod_cast rate

theorem exception (h : Local k B a) :
    ∃ D, JointMixedCriterion.Exception (2*k) 0 D (k+a+6) := by
  obtain ⟨C,cap⟩ := JointMixedMenu.bound
  refine ⟨C*B+32,?_⟩
  filter_upwards [eventually_ge_atTop 128,h] with n hn test
  intro inst
  simpa only [zero_mul,zero_add] using price hn test (C := C)
    (fun p _ hq j => cap p hq j k hn)

theorem polynomial (h : Local k B a) : PolynomialMaxwell := by
  obtain ⟨_,ok⟩ := exception h
  exact JointMixedCriterion.polynomial ok

theorem forced (no : ¬PolynomialMaxwell) (k B a : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : Ready p q),
        DeleteStart.Full p q → Floor p q τ → Hub q j →
        ∃ v ∈ menu p r.prepared.active j k,
          ↑(B*n^a : ℕ) < JointMixedTiles.amount s τ j v := by
  have fail : ¬Local k B a := fun h => no (polynomial h)
  unfold Local Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLocal
