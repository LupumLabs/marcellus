import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSafe
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAlong

/-! # Original and newly observed roots of either orientation

The sign is that of the spatial derivative of the physical field.
Lost labels are original roots whose regular branch ends at a first
event, possibly at the erased pole. Fresh roots are equilibria on the
shortened array with no regular continuation from any original start.
These definitions do not enumerate branches present only in the middle.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSigned

open Electrostatics Challenge Index
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSafe
open JointWeakDeleteGeneric JointWeakDeletePairs JointWeakDeleteFamily
open JointWeakDeleteInventory JointWeakDeleteMultiplicity JointWeakDeleteIndex
open JointWeakDeleteRegion
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x : Space}

def side (p : Fin n → Space) (q : Fin n → ℝ) (A : Finset Space) (σ : Bool) :=
  A.filter fun x => if σ then 0 < jac p q x else jac p q x < 0

def sign (σ : Bool) : ℝ := if σ then 1 else -1

def lostSide (r : Ready p q) (d : Directed q i j) (σ : Bool) :=
  side p q (lost r d) σ

theorem mem_lostSide (r : Ready p q) (d : Directed q i j) (σ : Bool) :
    x ∈ lostSide r d σ ↔ (∃ t y, Hits p q i j t y x) ∧
      (if σ then 0 < jac p q x else jac p q x < 0) := by
  rw [lostSide,side,Finset.mem_filter,listed]

theorem sub (r : Ready p q) (d : Directed q i j) (σ : Bool) :
    lostSide r d σ ⊆ all p q := by
  intro x hx
  obtain ⟨⟨_,_,h,_⟩,_⟩ := (mem_lostSide r d σ).mp hx
  exact (JointWeakDeletePartition.member r.prepared.initial).mpr h.1

theorem split (A : Finset Space) (reg : ∀ x ∈ A, Nondegenerate p q x) (σ : Bool) :
    2 * ((side p q A σ).card : ℝ) = A.card + sign σ * signed p q A := by
  have total : (side p q A true).card + (side p q A false).card = A.card :=
    card_partition A reg
  have diff : signed p q A =
      ((side p q A true).card : ℝ) - (side p q A false).card := by
    simp only [signed,orientation,Finset.sum_sub_distrib,Finset.sum_boole,side,jac]
    simp
  rw [diff,← total,Nat.cast_add]
  cases σ <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring

variable {m : ℕ} {P : Fin (m+1) → Space} {Q : Fin (m+1) → ℝ} {a b : Fin (m+1)}

def fresh (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) :=
  let B := drop p (merge q i j) i
  (all B.1 B.2).filter fun z => ¬ ∃ x, At p q i j 1 x z

def freshSide (p : Fin (m+1) → Space) (q : Fin (m+1) → ℝ) (i j : Fin (m+1)) (σ : Bool) :=
  let B := drop p (merge q i j) i
  side B.1 B.2 (fresh p q i j) σ

theorem mem_freshSide (r : Ready P Q) (d : Directed Q a b) (σ : Bool) :
    let B := drop P (merge Q a b) a
    x ∈ freshSide P Q a b σ ↔ Equilibrium B.1 B.2 x ∧ (¬ ∃ z, At P Q a b 1 z x) ∧
      (if σ then 0 < jac B.1 B.2 x else jac B.1 B.2 x < 0) := by
  have good := JointWeakDeleteActual.legal r.prepared.inj r.prepared.active r.net
    d.ne (r.active a b) (r.endpoint a b)
  have reg : Regular (drop P (merge Q a b) a).1 (drop P (merge Q a b) a).2 := good.regular
  dsimp only [freshSide,side,fresh]
  rw [Finset.mem_filter,Finset.mem_filter,JointWeakDeletePartition.member reg,and_assoc]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSigned
