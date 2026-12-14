import Navier.Stokes3Analytic.DefectAll
import Navier.Stokes3Analytic.DefectFastSound

/-! `checkAll` gives the per-cell defect specification on every cell.

`checkAll_spec : buildFrame R = some F -> checkAll F = true -> ∀ c < R.cells, R.DefectSpec c` is
the form of the premise `h_defect`. `checkAll_iff` reads `checkAll` as the per-cell verdicts the
executable prints, `cellVerdict F.record c (cellAcc F c)` for every `c < C`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

theorem checkAll_iff (F : Frame) :
    checkAll F = true ↔ ∀ c < F.record.cells, cellVerdict F.record c (cellAcc F c) = true := by
  unfold checkAll
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun c => imp_congr_right fun hc => ?_
  simp [checkCellFast, hc]

theorem checkAll_spec {R : BRecord} {F : Frame} (hF : buildFrame R = some F)
    (h : checkAll F = true) : ∀ c < R.cells, R.DefectSpec c := by
  obtain ⟨lk, H⟩ := frame_facts hF
  intro c hc
  unfold checkAll at h
  rw [List.all_eq_true] at h
  exact checkCellFast_spec hF (h c (List.mem_range.2 (H.record ▸ hc)))

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkAll_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkAll_iff

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkAll_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkAll_spec
