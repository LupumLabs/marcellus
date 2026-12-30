import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateCount

/-! # Charging arbitrary menus on the original directional sample

A row is charged if it starts in a selected chart and either exits the
enlarged ball by the terminal contact or passes the complex growth
test. Each terminal position is counted just once even when several
rows or menu entries claim it. Menus may be chosen after the bearing.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateMenu

open Electrostatics Diagonal Diagonal.Level Diagonal.RayDirection
open Diagonal.RaySurface Diagonal.RayAngle Diagonal.RayReached Diagonal.RayIntegral
open Diagonal.RayPartition BranchPairsRayGateCount
open Metric Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m k J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {a : Plane} (s : Sample p q 0 z)

def paid (s : Sample p q 0 z) (a : Plane) (x : Space) (ρ : ℝ) (J : ℕ) :=
  {y ∈ row s a x ρ | Chart p q a x ρ ∧ (8*ρ < dist y x ∨ Fits p q a x ρ J)}

theorem one (ok : Good p q (dir a)) (x : Space) (ρ : ℝ) (J : ℕ) :
    (paid s a x ρ J).encard ≤ ↑(J+3) := by
  by_cases used : (paid s a x ρ J).Nonempty
  · obtain ⟨_,_,chart,_⟩ := used
    by_cases growth : Fits p q a x ρ J
    · exact (encard_mono (show paid s a x ρ J ⊆ row s a x ρ from fun _ h => h.1)).trans
        (BranchPairsRayGateCount.all s ok growth)
    have sub : paid s a x ρ J ⊆ row s a x ρ \ closedBall x (8*ρ) := by
      intro y hy
      exact ⟨hy.1,fun inside => (hy.2.2.resolve_right growth).not_ge (mem_closedBall.mp inside)⟩
    have cap : (2:ℕ∞) ≤ ↑(J+3) := by exact_mod_cast (by omega : 2 ≤ J+3)
    exact (encard_mono sub).trans ((far s ok chart).trans cap)
  simp [not_nonempty_iff_eq_empty.mp used]

def bought (s : Sample p q 0 z) (X : Plane → Fin k → Space) (r : Plane → Fin k → ℝ)
    (J : ℕ) :=
  {y | let a := bearing p q y
       ∃ i, y ∈ paid s a (X a i) (r a i) J}

theorem price (ok : Good p q (dir a)) (X : Plane → Fin k → Space) (r : Plane → Fin k → ℝ)
    (J : ℕ) :
    number (bought s X r J) (bearing p q) a ≤ ↑(k*(J+3)) := by
  let U := fun i => paid s a (X a i) (r a i) J
  have sub : bought s X r J ∩ bearing p q ⁻¹' {a} ⊆ ⋃ i, U i := by
    rintro y ⟨h,ang⟩
    change bearing p q y = a at ang
    simp only [bought,mem_setOf_eq,ang] at h
    exact mem_iUnion.mpr h
  have cap : (bought s X r J ∩ bearing p q ⁻¹' {a}).encard ≤ ↑(k*(J+3)) :=
    ((encard_mono sub).trans (encard_iUnion_le_of_fintype U)).trans
      ((Finset.sum_le_sum fun i _ => one s ok (X a i) (r a i) J).trans_eq (by simp [mul_add]))
  simpa only [number,ENat.toENNReal_coe] using ENat.toENNReal_mono cap

/-- An uncovered endpoint with a covered start is local and forces
strict rapid growth in every admissible lift at that radius. -/
theorem unpaid {X : Plane → Fin k → Space} {r : Plane → Fin k → ℝ} {y : Space}
    (miss : y ∉ bought s X r J) (ang : bearing p q y = a) (i : Fin k)
    (start : y ∈ row s a (X a i) (r a i)) (chart : Chart p q a (X a i) (r a i)) :
    dist y (X a i) ≤ 8*r a i ∧ ¬ Fits p q a (X a i) (r a i) J := by
  have no : ¬ (8*r a i < dist y (X a i) ∨ Fits p q a (X a i) (r a i) J) := by
    intro h
    apply miss
    simp only [bought,mem_setOf_eq,ang]
    exact ⟨i,start,chart,h⟩
  exact ⟨le_of_not_gt (fun e => no (.inl e)),fun e => no (.inr e)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateMenu
