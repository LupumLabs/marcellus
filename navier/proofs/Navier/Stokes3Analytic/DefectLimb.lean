import Navier.Stokes3Analytic.DefectRecord

/-! Radix-`2^24` limb arithmetic on `UInt64` for the fast defect checker, without Mathlib.

An integer is held as limbs `x = l0 + 2^24 l1 + 2^48 l2 (+ 2^72 l3)`, each limb a word read signed
(`sval`), the low limbs in `[0, 2^24)` and the top one signed. Limb products have absolute value
at most `2^48`, so a column of `UInt64` words adds them with wrapping modulo `2^64` and no carry;
the signed reading of the column is the exact sum while it stays below `2^63` in absolute value
(`DefectLimbSound.lean`). `split3` decomposes an `Int` (by `Int` division), `dot4` forms
`n . y` of a small wave `n` and three limb triples and renormalises it to four limbs with the
arithmetic shift `sar24`, all on words. `rdI64` reads a little-endian `i64` from bytes. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

/-- The signed reading of a word. -/
@[inline] def sval (w : UInt64) : Int :=
  if w < 9223372036854775808 then (w.toNat : Int) else (w.toNat : Int) - 18446744073709551616

/-- An integer modulo `2^64`, as a word. -/
def wrap (x : Int) : UInt64 := UInt64.ofNat (x % 18446744073709551616).toNat

/-- `2^24 - 1`. -/
def mask24 : UInt64 := 16777215

/-- `floor (sval w / 2^24)`, through the offset `2^63`. -/
@[inline] def sar24 (w : UInt64) : UInt64 :=
  ((w + 9223372036854775808) >>> 24) - 549755813888

/-- Three limbs. -/
structure L3 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  deriving Inhabited

/-- Four limbs. -/
structure D4 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  deriving Inhabited

/-- A wave, three words read signed. -/
structure W3 where
  n0 : UInt64
  n1 : UInt64
  n2 : UInt64
  deriving Inhabited

/-- The value of three limbs. -/
def L3.val (y : L3) : Int := sval y.l0 + 16777216 * sval y.l1 + 281474976710656 * sval y.l2

/-- The value of four limbs. -/
def D4.val (d : D4) : Int :=
  sval d.l0 + 16777216 * sval d.l1 + 281474976710656 * sval d.l2 +
    4722366482869645213696 * sval d.l3

/-- The three limbs of an integer: two in `[0, 2^24)`, the top one `floor (x/2^48)`. -/
def split3 (x : Int) : L3 :=
  ⟨wrap (x % 16777216), wrap (x / 16777216 % 16777216), wrap (x / 281474976710656)⟩

/-- `n . (y0, y1, y2)` in four limbs. -/
def dot4 (n : W3) (y0 y1 y2 : L3) : D4 :=
  let u0 := n.n0 * y0.l0 + n.n1 * y1.l0 + n.n2 * y2.l0
  let u1 := n.n0 * y0.l1 + n.n1 * y1.l1 + n.n2 * y2.l1
  let u2 := n.n0 * y0.l2 + n.n1 * y1.l2 + n.n2 * y2.l2
  let v1 := u1 + sar24 u0
  let v2 := u2 + sar24 v1
  ⟨u0 &&& mask24, v1 &&& mask24, v2 &&& mask24, sar24 v2⟩

/-- Byte `o` as a word. -/
@[inline] def byte64 (B : ByteArray) (o : Nat) : UInt64 := (B.get! o).toUInt64

/-- The little-endian `i64` at `o`, as a word. -/
def rdI64 (B : ByteArray) (o : Nat) : UInt64 :=
  byte64 B o + 256 * (byte64 B (o + 1) + 256 * (byte64 B (o + 2) + 256 * (byte64 B (o + 3) +
    256 * (byte64 B (o + 4) + 256 * (byte64 B (o + 5) + 256 * (byte64 B (o + 6) +
      256 * byte64 B (o + 7)))))))

end Navier.Stokes3Analytic.BernsteinDefect
