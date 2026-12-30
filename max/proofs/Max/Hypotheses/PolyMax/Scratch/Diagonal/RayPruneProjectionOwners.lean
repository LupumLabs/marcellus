import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionPolarity
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStrong

/-! # A paid class of roots across all actual loss labels

All stopped senders at a given row must exceed a common signed
margin. Negative compensation from unstopped labels is allowed.
The test and margin may change with the named root. Its full
weighted bill over all qualifying roots is at most k per sample row.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionOwners

open Electrostatics Level JointTailCensus JointWeakFloor JointMixedOwners JointMixedStrong
open Resolution.BranchCone Resolution.BranchEigen
open RayPruneProjectionForm RayPruneProjectionCenter RayPruneProjectionPolarity
open JointMixedRoot (losses)
open scoped RealInnerProductSpace ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x : Space} {τ : ℝ} {j : Fin n}

def Separated (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n) (k : ℕ) :=
  ∃ (L W : ℕ) (e v : Space) (b t : ℝ), 0 < t ∧
    2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n ∧
    Axis p q x e ∧ Transverse p q x e L ∧ ⟪v,e⟫ = 0 ∧
    (∀ i ∈ send p q j x, t ≤ term (center p q x e v b) p q x e j i) ∧
    allowance p q x b W + negative (center p q x e v b) p q x e j (send p q j x) <
      (k+1 : ℝ) * t

theorem cap (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x) (sep : Separated p q x j k) :
    losses p q j x ≤ k := by
  obtain ⟨L,W,e,v,b,t,tp,fine,ax,tr,perp,low,hi⟩ := sep
  have pay := contrast hn hp hq floor s hx pos fine ax tr perp b j (send p q j x)
  have lt := (Finset.sum_le_sum low).trans_lt (pay.trans_lt hi)
  rw [Finset.sum_const,nsmul_eq_mul] at lt
  have lt' : (send p q j x).card < k+1 := by
    exact_mod_cast lt_of_mul_lt_mul_right lt tp.le
  exact Nat.le_of_lt_succ lt'

theorem none (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (sep : Separated p q x j k) (many : k < losses p q j x) :
    JointMixedRoot.weight s τ x = 0 := by
  by_contra nz
  exact many.not_ge (cap hn hp hq floor s hx (pos_of_ne_zero nz) sep)

theorem paid (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (j : Fin n) (k : ℕ)
    {S : Finset Space} (sub : S ⊆ rows s) (ok : ∀ x ∈ S, Separated p q x j k) :
    (∑ x ∈ S, (losses p q j x : ℝ≥0∞) * JointMixedRoot.weight s τ x) ≤ ↑(m*k : ℕ) := by
  have part (x) (hx : x ∈ S) :
      (losses p q j x : ℝ≥0∞) * JointMixedRoot.weight s τ x ≤ k := by
    rcases le_or_gt (losses p q j x) k with low|high
    · exact (mul_le_mul_right (JointMixedRoot.one hp hq s τ (sub hx)) _).trans
        ((mul_one _).trans_le (Nat.cast_le.mpr low))
    rw [none hn hp hq floor s (sub hx) (ok x hx) high,mul_zero]
    exact bot_le
  apply (Finset.sum_le_sum part).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right k ((Finset.card_le_card sub).trans_eq
    (JointTailCensus.count s))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionOwners
