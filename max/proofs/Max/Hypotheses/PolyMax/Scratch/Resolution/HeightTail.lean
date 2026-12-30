import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightProject
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightSharp
import Max.Hypotheses.PolyMax.Challenge.Height

/-! # Density of regular roots with a small normalized determinant

The existing coarse degree bound makes the projection overhead at most
6n + 23 bits, even on the full regular locus of an arbitrary array with
n labels. The bit cost is shared across the roots. For an integer input
of height ≤ 2^h, each additional L bits of determinant loss divides the
available population by L. Arbitrary subsets and nonuniform losses are
permitted.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightTail

open Electrostatics LiftInteger LiftProject Set

set_option autoImplicit false
noncomputable section

def allowance (n h : ℕ) := HeightSharp.cost (n + 4) (128 * h + (6 * n + 20) + 3) 7

variable {n h L : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}
  {p : Fin n → Space} {r : Fin n → ℝ} {s : Set Space} {t : Finset Space}

theorem subset (reg : ∀ x ∈ s, Nondegenerate p r x) : s ⊆ isolatedLocus p r :=
  Challenge.le_isolated s fun x hx => Challenge.mem_nondegenerate_iff.mpr (reg x hx)

theorem finite (reg : ∀ x ∈ s, Nondegenerate p r x) : s.Finite :=
  (isolated_equilibria_finite p r).1.subset (subset reg)

theorem size (reg : ∀ x ∈ t, Nondegenerate p r x) :
    (t.card + 1) ^ 2 ≤ 2 ^ (6 * n + 20) := by
  have small : t.card ≤ 8 ^ (3 + n) := by
    have c := isolated_equilibria_finite p r
    have bd := encard_mono (subset (s := (t : Set Space)) reg)
    rw [encard_coe_eq_coe_finsetCard, ← c.1.cast_ncard_eq, ENat.coe_le_coe] at bd
    simpa only [Fintype.card_fin] using bd.trans c.2
  have one : 1 ≤ 8 ^ (3 + n) := Nat.one_le_pow _ _ (by decide)
  have main : t.card + 1 ≤ 8 ^ (3 + n) * 2 := by omega
  refine (Nat.pow_le_pow_left main _).trans_eq ?_
  rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_succ, ← pow_mul]
  congr 1
  ring

theorem total (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ t, Nondegenerate (sites a) (charges q) x) {bits : Space → ℕ}
    (low : ∀ x ∈ t, (2 : ℝ) ^ (bits x + 6 * n + 23) *
      |relative (sites a) (charges q) x| ≤ 1) :
    ∑ x ∈ t, bits x ≤ allowance n h := by
  obtain ⟨c, bd, inj, nz⟩ := projection reg (HeightFloor.active live)
  have sm (j) := (bd j).trans (size reg)
  have dim : Fintype.card (Lift.Slot n) = n + 4 := by
    simp only [Lift.Slot, Lift.Index, Annulus.Lift.Coord, Fintype.card_option, Fintype.card_sum,
      Fintype.card_fin]
    omega
  rw [allowance, ← dim]
  have cost := HeightProject.bound H sm
  have val (x) (hx : x ∈ t) := HeightProject.observable a q c (reg x hx).1.1
  refine HeightSharp.total (by decide : 4 * (25 + 1) ≤ 2 ^ 7)
    (fun i => (cost i).degree) (fun i => (cost i).bits)
    (HeightProject.equations a q c) (x := atRoot (sites a) (charges q))
    (fun x hx => section_at (reg x hx) (HeightFloor.active live)) ?_ ?_ ?_
  · intro x hx y hy e
    exact inj hx hy ((val x hx).symm.trans (e.trans (val y hy)))
  · intro x hx
    exact fun e => nz x hx ((val x hx).symm.trans e)
  intro x hx
  rw [val x hx]
  exact small sm (by
    rw [show bits x + (6 * n + 20) + 3 = bits x + 6 * n + 23 by omega]
    exact low x hx)

theorem population (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ s, Nondegenerate (sites a) (charges q) x)
    (low : ∀ x ∈ s, (2 : ℝ) ^ (L + 6 * n + 23) *
      |relative (sites a) (charges q) x| ≤ 1) :
    s.encard * L ≤ (allowance n h : ℕ∞) := by
  have fin := finite reg
  have bound := total H live (t := fin.toFinset) (bits := fun _ => L)
    (fun x hx => reg x (fin.mem_toFinset.mp hx)) (fun x hx => low x (fin.mem_toFinset.mp hx))
  rw [Finset.sum_const, smul_eq_mul] at bound
  rw [fin.encard_eq_coe_toFinset_card, ← Nat.cast_mul, ENat.coe_le_coe]
  exact bound

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightTail
