import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDial

/-! # Four scalar measurements chosen from one fixed finite list

Each nearest label, largest coordinate, sign and intrinsic length
determines four fixed affine ratios. Three detect all changes
transverse to the radius. The fourth scales the missing radial
coefficient. None of the choices require a local branch.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCompass

open RayCoordinate RayLog RayRatio
set_option autoImplicit false
noncomputable section

abbrev Choice (n : ℕ) := Fin n × Fin 3 × Bool × RayLengths.Index n
abbrev Axis := Option (Fin 3)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  (C : Frame p q x) (i : Fin n) (u : RayLengths.Index n)

def readings (p : Fin n → Space) (q : Fin n → ℝ) (a : Choice n) : Axis → Frac
  | none => RayDial.measure (p a.1) a.2.1 a.2.2.1 (RayLengths.lengths p q a.1 a.2.2.2)
  | some h => table p q ((a.1,h),(a.1,a.2.1))

def choose : Choice n := (i,C.k i,RayDial.slot (coord p x C.k i),u)

def power := RayDial.gain |coord p x C.k i| (RayLengths.lengths p q i u)

theorem nonneg : 0 ≤ power C i u :=
  RayDial.nonneg (abs_nonneg _) (RayLengths.nonneg ..)

theorem high : RayCrossover.tail (dist x (p i)) (RayLengths.lengths p q i u) ≤
    8 * power C i u := by
  apply RayDial.bound (abs_pos.mpr (C.nz i)) (RayLengths.nonneg ..) (upper C i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  linarith only [lower C i,sq_nonneg (coord p x C.k i)]

theorem signed :
    0 < RayDial.sign (RayDial.slot (coord p x C.k i)) * (x-p i) (C.k i) := by
  exact (abs_pos.mpr (C.nz i)).trans_eq (RayDial.signed _).symm

theorem valid (live : q i ≠ 0) (l : Axis) :
    Valid (readings p q (choose C i u) l) x := by
  cases l with
  | none => exact RayDial.legal (signed C i) (RayLengths.nonneg ..)
  | some h => exact side_ok C i live h

theorem derivative (v : Space) :
    fderiv ℝ (read (readings p q (choose C i u) none)) x v = power C i u * rate C i v := by
  have h := RayDial.derivative (signed C i) (RayLengths.nonneg p q i u) v
  change _ = RayDial.gain (RayDial.sign _ * coord p x C.k i) _ * rate C i v at h
  rw [RayDial.signed] at h
  exact h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCompass
