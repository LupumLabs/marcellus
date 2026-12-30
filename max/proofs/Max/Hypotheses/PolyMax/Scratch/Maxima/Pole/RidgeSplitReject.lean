import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitBallCheck
import Mathlib.Data.Nat.Sqrt

/-! # Rejecting a spurious one-near triple

A numerical search using monopoles, dipoles and distant sources suggested
three maxima above a line with just one positive site above it. Cancellation
of two contributions of order 10¹¹ near the left mark spoiled the linear solve.
After correcting all six gradient components to high precision the first two
Hessians have a positive direction. The third maximum survives.

These are exact tests on a finite rational realization. Two entire small disks
are excluded despite the small residuals at their centres. This rejects the
particular candidate and leaves the one-near bound open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitReject

open Challenge Offplane.Split Chart Derivatives RidgeSplitBallError RidgeSplitBallCheck
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

variable {n : ℕ} {p : Fin n → Point} {q : Fin n → ℚ} {a : Data n} {u : Point}

/-- A direction of positive curvature, even after all errors in the disk. -/
def rejects (p : Fin n → Point) (q : Fin n → ℚ) (a : Data n) (u : Point) : Prop :=
  0 < a.r ∧ distances p a ∧ u ≠ (0,0) ∧
  hessianSlack q a * (u.1^2 + u.2^2) <
    xx p q a.x a.d * u.1^2 + xy p q a.x a.d * (2*u.1*u.2) + yy p q a.x a.d * u.2^2

/-- There cannot be a regular maximum anywhere in the closed disk. -/
theorem excludes (h : rejects p q a u) {Y : Space} (near : dist Y (embed a.x) ≤ a.r) :
    ¬Peak.Maximum (sites p) (charges q) normal 0 Y := by
  rintro mx
  obtain ⟨hr,hd,nz,bound⟩ := h
  have f := fit hr hd
  have zero : embed (0,0) = 0 := by ext i; fin_cases i <;> simp [embed]
  have ne : embed u ≠ 0 := fun e => nz (Chart.injective (e.trans zero.symm))
  have neg := mx.down (embed u) (flat _) ne
  have le := (abs_le.mp (form_bound (charges q) f near (embed u))).1
  have eq : formError (charges q) (charges a.d) (charges a.t) a.r =
      (hessianSlack q a : ℝ) := by
    simp only [formError,charges,hessianSlack]
    push_cast
    rfl
  rw [form_eq _ f (flat _),eq] at le
  have gap : ((hessianSlack q a : ℝ) * ‖embed u‖ ^ 2) <
      (xx p q a.x a.d : ℝ) * embed u 0 ^ 2 +
      (xy p q a.x a.d : ℝ) * (2 * embed u 0 * embed u 1) +
      (yy p q a.x a.d : ℝ) * embed u 1 ^ 2 := by
    rw [norm_sq]
    simpa [embed] using (Rat.cast_lt (K := ℝ)).mpr bound
  linarith only [gap,neg,le]

def site : Fin 7 → Point :=
  ![(-1,0),(1,0),
    (-99999956501634237466248583913150930426743578340756298083213/10^59,-1421901262207848/10^27),
    (100000000000000000177545502679182361950698078004465752361881/10^59,2969884226320733/10^31),
    (-10002/10^4,0),(1048792902364846/10^15,0),(10^14,0)]

def strength : Fin 7 → ℚ :=
  ![-100217574349827933477332010553926432420609533863318263924965/10^45,
    -100000000000000888429029948915314871615923298937873487480221/10^45,
    10^14,10^14,217574361380033225547275649399135358397768900033810547837/10^45,
    1944060493301204/10^16,389508780635100075805837097828098602255426784409/10^17]

def centre : Fin 3 → Point :=
  ![(1054080852025664/10^15,1094857001416169/10^16),
    (1053159100052632/10^15,1108292345955400/10^16),
    (1028258028589532/10^15,1368991585020884/10^16)]

def certificate (j : Fin 3) : Data 7 where
  x := centre j
  r := 1/10^25
  m := 1/10^3
  d i :=
    let d := squared (centre j) (site i)
    let k : ℕ := 10^54
    (Nat.sqrt (d.num.natAbs*k^2/d.den) : ℚ)/k
  t _ := 1/10^54

theorem incidence : (∀ i j, site i = site j → i = j) ∧ strength 0 < 0 ∧ strength 1 < 0 ∧
    (∀ i, i ≠ 0 → i ≠ 1 → 0 < strength i) ∧
    (∀ i, 0 < (site i).2 ↔ i = 3) ∧ (∀ i, 1/10^25 < (centre i).2) := by
  decide +kernel

/-- The field part of the test passes at all three points. -/
theorem residual : ∀ i,
    let a := certificate i
    |gx site strength a.x a.d| + |gy site strength a.x a.d| + fieldSlack strength a <
      a.m * a.r := by
  decide +kernel

theorem checks : rejects site strength (certificate 0) (4,-5) ∧
    rejects site strength (certificate 1) (7,-10) ∧ valid site strength (certificate 2) := by
  unfold rejects valid distances
  decide +kernel

/-- Only the third of these three disks can contain a maximum. -/
theorem result :
    (∀ i : Fin 3, i ≠ 2 → ∀ Y, dist Y (embed (centre i)) ≤ (1:ℝ)/10^25 →
      ¬Peak.Maximum (sites site) (charges strength) normal 0 Y) ∧
    ∃ Y, dist Y (embed (centre 2)) < (1:ℝ)/10^25 ∧
      Peak.Maximum (sites site) (charges strength) normal 0 Y := by
  obtain ⟨x,z,y⟩ := checks
  constructor
  · intro i hi Y hy
    have le : dist Y (embed (certificate i).x) ≤ (certificate i).r := by
      simpa [certificate] using hy
    fin_cases i
    · exact excludes x le
    · exact excludes z le
    exact (hi rfl).elim
  simpa [certificate] using (sound y).1

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitReject
