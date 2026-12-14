import Navier.HangingFaceFluxSource.RT0Repair.Generated

/-! Exact integer meanings of the captured RT₀ mismatch and dual numerators. The specifications
of the captured functions are in `RT0Repair.Arithmetic`. -/

namespace Navier.HangingFaceFluxSource.RT0Repair

open NavierRt0RepairSource

/-- The two coordinate contributions to the squared mismatch on one cell. -/
def faceForm (west east south north : ℤ) : ℤ :=
  (west * west + west * east + east * east) +
    (south * south + south * north + north * north)

def cellNumerator (q c : leaf.Rt0Faces) : ℤ :=
  faceForm (q.west.val - c.west.val) (q.east.val - c.east.val)
    (q.south.val - c.south.val) (q.north.val - c.north.val)

/-- The coarse cell has four times the area of a fine cell. -/
def mismatchNumerator (q c : leaf.Rt0Patch) : ℤ :=
  4 * cellNumerator q.coarse c.coarse + cellNumerator q.lower_left c.lower_left +
    cellNumerator q.lower_right c.lower_right + cellNumerator q.upper_right c.upper_right +
    cellNumerator q.upper_left c.upper_left

/-- The signed pairing with the fixed horizontal witness on the common scale. -/
def pairingNumerator (q c : leaf.Rt0Patch) : ℤ :=
  4 * ((q.coarse.west.val - c.coarse.west.val) + 2 * (q.coarse.east.val - c.coarse.east.val)) +
    3 * ((q.lower_left.west.val - c.lower_left.west.val) +
      (q.lower_left.east.val - c.lower_left.east.val)) +
    (2 * (q.lower_right.west.val - c.lower_right.west.val) +
      (q.lower_right.east.val - c.lower_right.east.val)) +
    (2 * (q.upper_right.west.val - c.upper_right.west.val) +
      (q.upper_right.east.val - c.upper_right.east.val)) +
    3 * ((q.upper_left.west.val - c.upper_left.west.val) +
      (q.upper_left.east.val - c.upper_left.east.val))

def dualNumerator (q c : leaf.Rt0Patch) (a : ℤ) : ℤ :=
  a * pairingNumerator q c - 12 * a * a

end Navier.HangingFaceFluxSource.RT0Repair
