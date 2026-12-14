import Mhd.Hall.Layer.FluxFactor
import Mhd.Hall.Layer.WeakEnergy

/-! Exact conservation of the extended dual form by time reversal. -/

namespace Mhd.HallLayer.CellLift

open FluxFactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : H →L[ℂ] H}

omit [CompleteSpace H] in
private theorem dualEnergy_eq_of_iff {x y : H}
    (h : ∀ e : ℝ, 0 ≤ e → (CellFilter.HasEnergy K x e ↔ CellFilter.HasEnergy K y e)) :
    dualEnergy K x = dualEnergy K y := by
  unfold dualEnergy
  apply iInf_congr
  intro e
  rw [and_congr_right (h e)]

theorem WeakFlow.dualEnergy_eq {u : ℝ → H} {g : ℝ} (hu : WeakFlow K g u)
    (hK : K.toLinearMap.IsPositive) (hinj : Function.Injective K) (t : ℝ) :
    dualEnergy K (u t) = dualEnergy K (u 0) := by
  have shift : WeakFlow K g (fun s ↦ u (t + s)) := by
    intro s
    simpa [Function.comp_def] using (hu (t + s)).scomp s ((hasDerivAt_id' s).const_add t)
  refine dualEnergy_eq_of_iff fun e he ↦ ⟨fun h ↦ ?_, fun h ↦ hu.hasEnergy hK hinj he h t⟩
  simpa using shift.hasEnergy hK hinj he (by simpa using h) (-t)

/-- Reverse just the requested prefix. This also preserves infinite energy. -/
theorem WeakSchedule.dualEnergy_eq {u : ℕ → H} {d : ℕ → ℝ} (hu : WeakSchedule K d u)
    (hK : K.toLinearMap.IsPositive) (hinj : Function.Injective K) (n : ℕ) :
    dualEnergy K (u n) = dualEnergy K (u 0) := by
  let v := fun j ↦ u (n - j)
  have back : WeakSchedule K (fun j ↦ if j < n then -d (n - (j + 1)) else 0) v := by
    intro j
    dsimp [v]
    split
    · rename_i hj
      have h := hu (n - (j + 1))
      rw [show n - (j + 1) + 1 = n - j by omega] at h
      rw [← neg_sub, h, Complex.ofReal_neg, mul_neg, neg_smul, add_comm (u (n - j))]
    · rename_i hj
      simp [Nat.sub_eq_zero_of_le (le_of_not_gt hj), show n - (j + 1) = 0 by omega]
  refine dualEnergy_eq_of_iff fun e he ↦ ⟨fun h ↦ ?_, fun h ↦ hu.hasEnergy hK hinj he h n⟩
  simpa [v] using back.hasEnergy hK hinj he (by simpa [v] using h) n

end Mhd.HallLayer.CellLift
