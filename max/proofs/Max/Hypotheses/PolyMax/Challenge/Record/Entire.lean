import Max.Hypotheses.PolyMax.Challenge.Record.Exhaustive
import Max.Hypotheses.PolyMax.Challenge.Record.Test

/-! # Exact records within one small-field component

Use one label pair throughout the full equilibrium set. Require the
integer input to beat all smaller full-span arrays. At any positive
tolerances, this still costs only one site and gains one root.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i j : Fin n} {δ τ : ℝ} {y : Fin m → Space}

/-- Exactly one above the old maximum. No assertion of maximality
among arrays of the new size is needed. -/
theorem entire (hn : 0 < n) (h : ℕ) (ang : 0 < δ) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ) (v : Fin (maxCount n + 1) → Space),
      Integral h a r ∧ Exhaustive δ τ a r 0 (Fin.succ ⟨0,hn⟩) v ∧
      Minimal (n+1) (maxCount n + 1) := by
  obtain ⟨C,_,gp,_,mass,size⟩ := maxCount_certified 0 hn
  have eq : {x | Equilibrium (sites C) (charges C) x} = equilibria (charges C) (sites C) :=
    Set.ext fun _ => mem_iff.symm
  have card : {x | Equilibrium (sites C) (charges C) x}.ncard = maxCount n := by
    rw [eq,Set.ncard,size,ENat.toNat_coe]
  obtain ⟨a,r,v,int,all⟩ := one_more gp.injective gp.active mass gp.nondegenerate
    ⟨0,hn⟩ h ang low card
  exact ⟨a,r,v,int,all,minimal (Nat.lt_succ_self _)⟩

/-- Count only arrays whose entire equilibrium set passes the same pair
test and fits in one component. -/
def EntireBound (angle level : ℕ → ℝ) (cutoff B : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (_hn : 4 ≤ n) (p : Fin n → Space) (q : Fin n → ℝ),
    Integral (cutoff n) p q → ∀ (i j : Fin n) (m : ℕ) (v : Fin m → Space),
    Minimal n m → (letI : NeZero n := ⟨by omega⟩
                   Exhaustive (angle n) (level n) p q i j v) → m ≤ B n

variable {angle level : ℕ → ℝ} {cutoff B : ℕ → ℕ}

theorem entireBound_of_bound (h : Bound B) : EntireBound angle level cutoff B := by
  intro n hn p q int i j m v _ all
  letI : NeZero n := ⟨by omega⟩
  have gp := int.1
  exact ENat.coe_le_coe.mp (all.count.ge.trans
    (h n (by omega) _ _ gp.injective gp.active gp.regular))

theorem EntireBound.shift (h : EntireBound angle level cutoff B)
    (ang : ∀ m, 0 < angle m) (low : ∀ m, 0 < level m) (hn : 3 ≤ n) :
    maxCount n + 1 ≤ B (n+1) := by
  obtain ⟨a,r,v,int,all,min⟩ :=
    entire (n := n) (by omega) (cutoff (n+1)) (ang (n+1)) (low (n+1))
  exact h _ (by omega) a r int _ _ _ v min all

theorem power_iff_entire (ang : ∀ m, 0 < angle m) (low : ∀ m, 0 < level m)
    (cutoff : ℕ → ℕ) (d : ℕ) :
    (∃ C : ℕ, Bound (fun n => C*n^d)) ↔
      ∃ C : ℕ, EntireBound angle level cutoff (fun n => C*n^d) := by
  refine ⟨fun ⟨C,h⟩ => ⟨C,entireBound_of_bound h⟩,?_⟩
  rintro ⟨C,h⟩
  refine ⟨C*4^d,(bound_iff_maxCount _).mpr fun n hn => ?_⟩
  have le : max 3 n + 1 ≤ 4*n := by omega
  have bound := h.shift ang low (le_max_left 3 n)
  refine (maxCount_mono hn (le_max_right 3 n)).trans
    ((Nat.le_of_succ_le bound).trans ?_)
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le d)

end
end Max.Hypotheses.PolyMax.Challenge.Record
