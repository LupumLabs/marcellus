import Max.Circuit.Eddy
import Max.Generated.EddyLoopSource
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The example's captured update over rationals and its two-link winding. -/

namespace Max.Circuit.Eddy.Loop

open Aeneas Aeneas.Std Result

set_option autoImplicit false

private def copy : core.marker.Copy ℚ := ⟨{ clone := ok }⟩
private def plus : MaxEddyLoopSource.core.ops.arith.Add ℚ ℚ ℚ := ⟨fun a b => ok (a+b)⟩
private def minus : MaxEddyLoopSource.core.ops.arith.Sub ℚ ℚ ℚ := ⟨fun a b => ok (a-b)⟩
private def times : MaxEddyLoopSource.core.ops.arith.Mul ℚ ℚ ℚ := ⟨fun a b => ok (a*b)⟩
private def ratio : MaxEddyLoopSource.core.ops.arith.Div ℚ ℚ ℚ := ⟨fun a b => ok (a/b)⟩

def advance := MaxEddyLoopSource.advance copy plus minus times ratio

/-- Series resistance, inductance and time step are positive. The two
driving voltages are signed along the same orientation. -/
theorem update (old source motion : ℚ) {R L dt : ℚ} (hr : 0 < R) (hl : 0 < L) (hd : 0 < dt) :
    ∃ i next induced, advance old source motion R L dt = ok (i, next, induced) ∧
      i = (old + next)/2 ∧ R*i = source + induced + motion ∧
      L*(next - old) = -dt * induced := by
  simp only [advance, MaxEddyLoopSource.advance, plus, minus, times, ratio, bind_tc_ok]
  set s := (L + L)/dt with hs
  set i := (source + motion + s*old)/(R + s) with hi
  have load : 0 < R + s := by rw [hs]; positivity
  have law : i * (R+s) = source + motion + s*old := by
    rw [hi, div_mul_cancel₀ _ load.ne']
  have storage : s*dt = L+L := by rw [hs, div_mul_cancel₀ _ hd.ne']
  exact ⟨_, _, _, rfl, by ring, by linarith only [law],
    by linear_combination (old-i) * storage⟩

/-- With fixed drive the error from steady current is multiplied by
(2L - R dt)/(2L + R dt), including a possible sign reversal. -/
theorem transfer {old source motion R L dt i next induced : ℚ} (hr : 0 < R)
    (hl : 0 < L) (hd : 0 < dt)
    (run : advance old source motion R L dt = ok (i, next, induced)) :
    (2*L + R*dt) * (R*next - (source + motion)) =
      (2*L - R*dt) * (R*old - (source + motion)) := by
  obtain ⟨j, y, u, other, mid, ohm, law⟩ := update old source motion hr hl hd
  have eq := Result.ok.inj (run.symm.trans other)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  rw [mid] at ohm
  linear_combination 2*R * law + 2*R*dt * ohm

/-- With constant drive, every positive step strictly reduces the
distance from equilibrium unless the current is already steady. -/
theorem decay {old source motion R L dt i next induced : ℚ} (hr : 0 < R)
    (hl : 0 < L) (hd : 0 < dt) (moving : R*old ≠ source + motion)
    (run : advance old source motion R L dt = ok (i, next, induced)) :
    |R*next - (source + motion)| < |R*old - (source + motion)| := by
  have gain : |2*L - R*dt| < 2*L + R*dt := by
    rw [abs_lt]
    constructor <;> linarith only [hl, mul_pos hr hd]
  have pos : 0 < 2*L + R*dt := by positivity
  have eq := congrArg abs (transfer hr hl hd run)
  rw [abs_mul, abs_of_pos pos, abs_mul] at eq
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [eq]
  exact mul_lt_mul_of_pos_right gain (abs_pos.mpr (sub_ne_zero.mpr moving))

def circuit (source motion induced dt : ℚ) (hd : 0 < dt) : Interval 2 2 where
  dt := dt
  duration := hd
  tail e := e
  head e := if e = 0 then 1 else 0
  distinct := by decide +kernel
  conductance e := if e = 0 then 2 else 1
  positive := by decide +kernel
  source e := if e = 0 then source else 0
  induced e := if e = 0 then induced else 0
  motion e := if e = 0 then 0 else motion

def winding : Magnetics 2 1 where
  winding _ _ := 1
  inductance _ _ := 1/4
  reciprocal _ _ := rfl
  passive := by
    intro x
    simp only [Fin.sum_univ_one]
    have h := sq_nonneg (x 0)
    linarith

/-- The gauge is zero at the first cell. Motion acts only on the seam. -/
def potential (i motion : ℚ) (v : Fin 2) := if v = 0 then 0 else i - motion

/-- The returned voltages and endpoints pass the same publication check as
the shared fixture. Each cell receives half of each physical link's heat. -/
theorem checked (old source motion dt : ℚ) (hd : 0 < dt) :
    ∃ i next induced out, advance old source motion (3/2) (1/4) dt = ok (i, next, induced) ∧
      publish (circuit source motion induced dt hd) winding (potential i motion)
        (fun _ => old) (fun _ => next) = some out ∧
      (∀ e, out.current e = i) ∧
      (∀ v, out.cellHeat v = (out.linkHeat 0 + out.linkHeat 1) / 2) := by
  obtain ⟨i, next, induced, run, mid, ohm, faraday⟩ :=
    update old source motion (show (0:ℚ) < 3/2 by norm_num) (show (0:ℚ) < 1/4 by norm_num) hd
  let b := circuit source motion induced dt hd
  have current (e : Fin 2) : b.current (potential i motion) e = i := by
    rw [Interval.law]
    fin_cases e <;> norm_num [b, circuit, potential]
    linarith only [ohm]
  refine ⟨i, next, induced, receipt b winding (potential i motion) (fun _ => old)
    (fun _ => next), run, (accepted ..).mpr ⟨?_, ?_, ?_, rfl⟩, current, ?_⟩
  · rw [← Magnetics.checkClosed_iff]
    change winding.checkClosed (circuit 0 0 0 1 (by norm_num)) = true
    decide +kernel
  · funext e
    rw [current]
    simpa [Magnetics.linksAtMidpoint, Magnetics.midpoint, winding] using mid
  · intro a
    simp only [Magnetics.flux, Fin.sum_univ_one, Fin.sum_univ_two, circuit, winding]
    norm_num
    linarith only [faraday]
  · intro v
    simp only [receipt, Interval.cellHeat, Fin.sum_univ_two]
    fin_cases v <;> norm_num [b, circuit] <;> ring

end Max.Circuit.Eddy.Loop

/-- info: 'Max.Circuit.Eddy.Loop.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.Loop.update

/-- info: 'Max.Circuit.Eddy.Loop.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.Loop.transfer

/-- info: 'Max.Circuit.Eddy.Loop.decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.Loop.decay

/-- info: 'Max.Circuit.Eddy.Loop.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Circuit.Eddy.Loop.checked
