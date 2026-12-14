import Navier.Semantics.RadauHistoryContraction

/-! The physical stage values of the three solves with one frozen history. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

def coarseForcing (A : Port L P) (B : Port R P) (Y : CoupledHistory L R P)
    (i : Fin 2) : L := A.input (coarseWave B.output Y i)

def fineForcing (A : Port L P) (B : Port R P) (Y : CoupledHistory L R P)
    (i : Fin 4) : R := B.input (fineWave A.output Y i)

def coarseStages (A : Port L P) (B : Port R P) (h : ℝ) (Y : CoupledHistory L R P) :
    Fin 2 → L :=
  let v := coarseForcing A B Y
  ![firstStage h Y.state.1 (v 0) (v 1), localEndpoint h Y.state.1 (v 0) (v 1)]

def fineStages (A : Port L P) (B : Port R P) (h : ℝ) (Y : CoupledHistory L R P) :
    Fin 4 → R :=
  let s := h / 2
  let v := fineForcing A B Y
  let midpoint := localEndpoint s Y.state.2 (v 0) (v 1)
  ![firstStage s Y.state.2 (v 0) (v 1), midpoint,
    firstStage s midpoint (v 2) (v 3), localEndpoint s midpoint (v 2) (v 3)]

theorem coarse_stages_solve (A : Port L P) (B : Port R P) {h : ℝ} (hh : 0 ≤ h)
    (Y : CoupledHistory L R P) :
    ForcedStages h Y.state.1 (coarseForcing A B Y 0) (coarseForcing A B Y 1)
      (coarseStages A B h Y 0) (coarseStages A B h Y 1) :=
  (forcedStages_iff hh _ _ _ _ _).mpr ⟨rfl, rfl⟩

theorem fine_stages_solve (A : Port L P) (B : Port R P) {h : ℝ} (hh : 0 ≤ h)
    (Y : CoupledHistory L R P) :
    let s := h / 2
    let v := fineForcing A B Y
    let y := fineStages A B h Y
    ForcedStages s Y.state.2 (v 0) (v 1) (y 0) (y 1) ∧
      ForcedStages s (y 1) (v 2) (v 3) (y 2) (y 3) := by
  exact ⟨(forcedStages_iff (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2)) _ _ _ _ _).mpr ⟨rfl, rfl⟩,
    (forcedStages_iff (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2)) _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩

theorem stages_advance (A : Port L P) (B : Port R P) (h : ℝ)
    (Y : CoupledHistory L R P) :
    (macroStep A B h Y).state = (coarseStages A B h Y 1, fineStages A B h Y 3) := rfl

def numericalHistory (A : Port L P) (B : Port R P) (h : ℝ) (x : L × R) (n : ℕ) :
    CoupledHistory L R P := (macroStep A B h)^[n] (startupHistory A B h x)

theorem numericalHistory_succ (A : Port L P) (B : Port R P) (h : ℝ) (x : L × R) (n : ℕ) :
    numericalHistory A B h x (n + 1) = macroStep A B h (numericalHistory A B h x n) :=
  Function.iterate_succ_apply' _ _ _

omit [NormedSpace ℝ L] in
theorem coarse_wave_difference (B : Port R P) (Y Z : CoupledHistory L R P) (i : Fin 2) :
    coarseWave B.output Y i - coarseWave B.output Z i =
      coarseWave B.output (Y.difference Z) i := by
  change _ = B.output (Y.state.2 - Z.state.2) +
    alpha (coarseNode i) • (Y.recent.2 - Z.recent.2) -
    beta (coarseNode i) • (Y.older.2 - Z.older.2)
  simp only [coarseWave, frozen, map_sub, smul_sub]
  abel

omit [NormedSpace ℝ R] in
theorem fine_wave_difference (A : Port L P) (Y Z : CoupledHistory L R P) (j : Fin 4) :
    fineWave A.output Y j - fineWave A.output Z j =
      fineWave A.output (Y.difference Z) j := by
  change _ = A.output (Y.state.1 - Z.state.1) +
    alpha (fineNode j) • (Y.recent.1 - Z.recent.1) -
    beta (fineNode j) • (Y.older.1 - Z.older.1)
  simp only [fineWave, frozen, map_sub, smul_sub]
  abel

end

end Navier.Semantics.RadauHistoryContraction
