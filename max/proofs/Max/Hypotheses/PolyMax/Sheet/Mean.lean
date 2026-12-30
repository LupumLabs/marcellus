import Max.Hypotheses.PolyMax.Sheet.Augmented

/-! # The corrected cubic sign average

The two-block count is shared over signings modulo reversal. Each
representative spends n+1 slots on auxiliary roots. The correction
applies even to neutral or singular configurations.
-/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}

/-- Reserve the pole and infinity slots for every selected sheet.
The input may have neutral signings and singular isolated roots. -/
theorem lifted_slots {ι : Type} [Fintype ι] {mask : ι → Anchored j} {k : ℕ}
    (distinct : Function.Injective mask) (bound : LiftedBound.{0} mask k)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    (∑ s, (isolatedLocus p (charges q (mask s))).ncard) + Fintype.card ι * (n+1) ≤ k := by
  obtain ⟨b,inj,reg,keep⟩ := regularize_family
    (q := fun s => charges q (mask s)) hp j (fun s => charges_ne hq _ _)
  let R (s : ι) := isolatedLocus b (charges q (mask s))
  letI (s : ι) : Fintype (R s) := (isolated_equilibria_finite b (charges q (mask s))).1.fintype
  have le := regular_slots (mask := mask) (J := fun s => R s) (x := fun s (a : R s) => a.val)
    distinct bound inj hq (fun _ => Subtype.val_injective) (fun s (a : R s) => reg s _ a.property.1)
  simp only [Set.fintypeCard_eq_ncard,R] at le
  exact (Nat.add_le_add_right keep _).trans le

/-- Eight times the mean over all 2^n signings is at most this cubic. -/
def cubic (n : ℕ) : ℕ := 9*n^3 + n - 10

theorem anchored_total (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (j : Fin n) :
    16 * (∑ s : Anchored j, (isolatedLocus p (charges q s)).ncard) ≤ 2^n * cubic n := by
  let A := ∑ s : Anchored j, (isolatedLocus p (charges q s)).ncard
  unfold cubic
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  apply Nat.le_of_add_le_add_right (b := 2^n * (8*n))
  calc
    16 * A + 2^n * 10 + 2^n * (8*n) =
        16 * (A + Fintype.card (Anchored j) * (n+1)) + 2^(n+1) := by
          rw [pow_succ,← anchored_card j]
          ring
    _ ≤ 16 * Bidegree.budget (Relative.degrees j) 4 + 2^(n+1) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 16 (lifted_slots Function.injective_id (all_lifted j) hp hq)) _
    _ = 2^n * (9*n^3 + n) + 2^n * (8*n) := by rw [Relative.budget_eq_add j]; ring

/-- All isolated roots count, even in the presence of other components. -/
theorem mean (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    8 * (∑ s : Signs n, (isolatedLocus p (charges q s)).ncard) ≤ 2^n * cubic n := by
  rw [anchored_sum p q ⟨0,hn⟩,mul_comm _ 2,← mul_assoc]
  exact anchored_total hp hq _

/-- A single sign assignment and its global negative have the same roots. -/
theorem worst (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    16 * (isolatedLocus p q).ncard ≤ 2^n * cubic n :=
  (Nat.mul_le_mul_left _ (le_anchored_sum p q ⟨0,hn⟩)).trans (anchored_total hp hq _)

end
end Max.Hypotheses.PolyMax.Sheet
