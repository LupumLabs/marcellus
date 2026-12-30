import Max.Hypotheses.PolyMax.ComplexDegree.Physical
import Max.Hypotheses.PolyMax.ComplexRoots.Peak
import Max.Hypotheses.PolyMax.Sheet.Anchored

/-! # Real sheets in the complex count, including singular isolated equilibria -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics Lift Sheet

variable {n B : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- Simple complex solutions projecting to real space. -/
def realFiber (p : Fin n → Space) (q : Fin n → ℝ) : Set (Point n) :=
  {z | Simple (system p (fun i => (q i : ℂ))) z ∧ RealPosition z}

theorem regular_finite (p : Fin n → Space) (q : Fin n → ℝ) :
    {x | Nondegenerate p q x}.Finite := by
  refine (isolated_equilibria_finite p q).1.subset ?_
  intro x hx
  exact ⟨hx.1,hx.isolated.mono fun _ h e => h e.2⟩

/-- Root counts add exactly, even if different signs give the same point. -/
theorem real_count (p : Fin n → Space) (q : Fin n → ℝ) :
    (realFiber p q).ncard = ∑ s : Signs n, {x | Nondegenerate p (charges q s) x}.ncard := by
  let R (s) := {x | Nondegenerate p (charges q s) x}
  letI (s : Signs n) : Fintype (R s) := (regular_finite _ _).fintype
  letI : Fintype (realFiber p q) := Fintype.ofEquiv (Σ s, R s) (realEquiv p q)
  have eq : Fintype.card (realFiber p q) = Fintype.card (Σ s, R s) :=
    Fintype.card_congr (realEquiv p q).symm
  rw [Set.fintypeCard_eq_ncard,Fintype.card_sigma] at eq
  simpa only [Set.fintypeCard_eq_ncard,R] using eq

theorem real_le (h : Bounded (system p) B) (q : Fin n → ℝ) :
    (realFiber p q).ncard ≤ B :=
  (Set.ncard_le_ncard (show realFiber p q ⊆ {z | Simple (system p (fun i => (q i : ℂ))) z}
      from fun _ hz => hz.1) (h.finite _)).trans (by
        rw [Set.ncard_eq_toFinset_card _ (h.finite _)]
        exact h.card _)

/-- One displacement suffices to make every sheet regular without
decreasing the sum of isolated counts. Only one charge must be nonzero. -/
theorem all_signs (bound : ∀ w : Fin n → Space, Bounded (system w) B)
    (hp : Function.Injective p) (j : Fin n) (hq : q j ≠ 0) :
    (∑ s : Signs n, (isolatedLocus p (charges q s)).ncard) ≤ B := by
  obtain ⟨b,_,reg,le⟩ := regularize_family (q := charges q) hp j
    (fun s => mul_ne_zero (polarity_ne _) hq)
  refine le.trans (le_trans ?_ (real_le (bound b) q))
  rw [real_count]
  apply Finset.sum_le_sum
  intro s _
  exact Set.ncard_le_ncard (fun x hx => reg s x hx.1) (regular_finite _ _)

/-- Global sign reversal contributes an equal count. -/
theorem twice (bound : ∀ w : Fin n → Space, Bounded (system w) B)
    (hp : Function.Injective p) (j : Fin n) (hq : q j ≠ 0) :
    2 * (isolatedLocus p q).ncard ≤ B := by
  have le := all_signs bound hp j hq
  rw [anchored_sum p q j,mul_comm] at le
  exact (Nat.mul_le_mul_left _ (le_anchored_sum p q j)).trans le

end
end Max.Hypotheses.PolyMax.ComplexDegree
