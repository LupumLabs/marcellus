import Max.Hypotheses.Electrostatics.EllipsoidSubdivision

/-! # A central control and a tilted ellipsoid

The tilt mixes the first coordinate with the height. Bounding the
entire vertical edge as one interval loses the strict margin. One
split raises the lower bounds on the two edges from 81/400 and
225/256 to 81/64 and 145161/102400 respectively.
-/

namespace Max.Hypotheses.Electrostatics.Balanced.Ellipsoid

set_option autoImplicit false

def disk : Rect := ⟨⟨-3/25, 3/25⟩, ⟨-3/25, 3/25⟩, 0, 0⟩
def central : Form := ⟨0, 0, 1/2, 0, 0, 0, 100, 100, 100⟩
def tilted : Form := ⟨0, 0, 1/2, 0, 1/2, 0, 225, 225, 225⟩

theorem central_check : central.checkAll 0 0 (99/100) (101/100) [disk] := by decide +kernel

example : central.checkAll 0 0 (99/100) (101/100) [disk, disk] = false := by decide +kernel

example : tilted.checkAll 3 1 (99/100) (101/100) [disk] = false := by decide +kernel

theorem tilted_unresolved :
    tilted.checkAll 4 0 (99/100) (101/100) [disk] = false := by decide +kernel

theorem tilted_check : tilted.checkAll 4 1 (99/100) (101/100) [disk] := by decide +kernel

end Max.Hypotheses.Electrostatics.Balanced.Ellipsoid
