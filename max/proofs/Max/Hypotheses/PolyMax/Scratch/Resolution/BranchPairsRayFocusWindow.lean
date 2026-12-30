import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSelect

/-! # One nearest label on a quarter-square of directions

The half-space with larger angular coverage is fixed before both
physical parameters. It works on all actual regular truncations and
their closures, including the initial and singular positions. Neither
a switched nearest-site convention nor tie breaking is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusWindow

open Electrostatics BranchArcSystem BranchCircleInverse BranchPairsMoments BranchPairsGeneric
open BranchPairsData BranchPairsDirections BranchPairsRayJet BranchPairsChart
open BranchPairsRayBasin BranchPairsRayRoute BranchPairsRayFocusGap BranchPairsRayFocusSelect
open Diagonal RayTrace RaySurface RayAngle MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} (C : Model u L) {k : Fin 2}
  {a : Data (N m)} {z : Fin (2*m) → Space} {h B R δ : ℝ}

def window (k : Fin 2) := strip ∩ {d : Plane | 0 ≤ ⟪tip u k,C.B (dir d)⟫}

theorem measurable (k : Fin 2) : MeasurableSet (window C k) := by
  have ct : Continuous dir := by
    rw [show dir = fun d => dir 0 + RayAngle.lift d by
      funext d; ext j; fin_cases j <;> simp [dir,RayAngle.lift]]
    fun_prop
  exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
    ((isClosed_le continuous_const (by fun_prop)).measurableSet)

theorem choose : ∃ k : Fin 2, (1:ℝ≥0∞)/4 ≤ volume (window C k) := by
  have sub : strip ⊆ window C 0 ∪ window C 1 := by
    intro d hd
    rcases le_total 0 ⟪u (Fin.last m),C.B (dir d)⟫ with h|h
    · exact .inl ⟨hd,h⟩
    exact .inr ⟨hd,by simpa [tip] using h⟩
  have cmp := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
  rw [BranchPairsRayArea.mass] at cmp
  by_contra! none
  have lt := ENNReal.add_lt_add (none 0) (none 1)
  have bad := ENNReal.toReal_lt_toReal (by finiteness) (by finiteness) |>.mpr (cmp.trans_lt lt)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at bad
  norm_num at bad

theorem unique (b : Basin a z B R h δ) (g : Generic a) (one : One C k a h δ)
    (j : Fin (2*m)) (c : Space) (cp : 0 < c 0) (view : angle c ∈ window C k)
    {v : unitInterval} {y : Space} (hit : (v,y) ∈ closure (route a.1 a.2 (z j) c)) :
    Closest a (mark m k) y := by
  have eq := (JointWeakPath.values g.1.inj g.1.active hit).2
  apply one y (b.lift j c cp view.1 v y hit)
  rw [evaluate,eq,RayAngle.recover cp.ne',map_smul,map_smul,real_inner_smul_right,
    real_inner_smul_right]
  exact mul_nonneg (unitInterval.nonneg _) (mul_nonneg cp.le view.2)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusWindow
