import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRecord
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinRegular

/-! # A true physical fold at each scalar peak

The speed and acceleration are evaluated on the axis. A common radial
direction is already visible at the starting points. No agreement of
absolute distances or derivative scales is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinTurn

open Electrostatics TwinSites TwinRows TwinLayout TwinAway TwinField TwinRecord
open TwinSpectrum TwinRegular TwinWindow TwinChoice TwinHill ReplaySites Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {g : Fin m} {j : Fin k} {δ ε u r τ : ℝ}

def clock (g : Fin m) (j : Fin k) (δ ε u : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (graph g j δ ε u)

theorem value (a : 0 ≤ graph g j δ ε u) (b : graph g j δ ε u < 1/2) :
    (clock g j δ ε u : ℝ) = graph g j δ ε u := by
  have c : graph g j δ ε u ∈ Icc (0:ℝ) 1 := ⟨a,by linarith⟩
  rw [clock,projIcc_of_mem zero_le_one c]

theorem zero (e : graph g j δ ε u = 0) : clock g j δ ε u = 0 := by
  apply Subtype.ext
  rw [value e.ge (by rw [e]; norm_num),e]
  rfl

theorem ray (a : Room g δ u) (j : Fin k) :
    FoldResponse.direction (sites m k δ) (key m j) (along g δ u) = -axis := by
  have p := far a.near j
  rw [FoldResponse.direction,EventModel.r2,Polar.ray,mark,along,TwinBlock.distance,
    abs_sub_comm,abs_of_pos p]
  ext i
  fin_cases i <;> norm_num [point,axis,Matrix.cons_val_two]
  field_simp
  ring

theorem negative (a : Room g δ u) (j : Fin k) :
    FoldHeight.radial (sites m k δ) (key m j) (along g δ u) axis < 0 := by
  have p := far a.near j
  rw [FoldHeight.radial,ReplayKernel.inner,Polar.ray,mark,along,TwinBlock.distance,
    abs_sub_comm,abs_of_pos p,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,first,first]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (sub_pos.mp p))

theorem record (w : Ready m k τ r ε δ) (p : Peak (graph g j δ ε) r u) :
    Record (sites m k δ) (charges m k δ ε) (key m j) (clock g j δ ε u) (along g δ u) := by
  have h := high w p
  have e := value h.1.le h.2.1
  have a := room w g j p.mem
  have b := safe w g j p.mem
  exact ⟨unit j m δ ε,by rw [e]; exact ⟨h.1,h.2.1⟩,ray a j,negative a j,
    normalized a b e p.flat,(at_peak a b e p.flat).2,root a e⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinTurn
