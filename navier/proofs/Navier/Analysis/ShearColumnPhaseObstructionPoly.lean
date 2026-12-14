import Navier.Analysis.ShearColumnBall
import Navier.Analysis.ShearColumnInterferenceExist

/-!
# Polynomial defect on the infinite two-harmonic ladder

Put x = 4 exp(t-T) - 3. Both heat factors are polynomials and
x' = x+3. The trial coefficients are integer multiples of 10⁻¹².
The sum of the absolute defect coefficients bounds every point of
the time slab, including the two guard rows on each side.
-/

namespace Navier.Shear.Nonlinear.Column.PhaseObstruction

open Real Set Galerkin.Band.TwoRoll.Replay

set_option autoImplicit false

namespace Poly

abbrev P := List ℤ

def data : ℤ → Bool → P
  | -6, false =>
    [8316560, 9171220, 158650, 384050, 489730, 422050, 217800, 50680, -3550, -8020, -1660, -240, -170,
      200, 0, -290, 620]
  | -6, true =>
    [9143190, 11456060, 4153680, 5386970, 4434160, 2427570, 811540, 174520, -11320, 3980, -9570, 3930,
      -2240, 530, 480, -1050, 1300]
  | -5, false =>
    [-13286040, -27543170, -37773120, -40419670, -24459860, -9553940, -1560990, -639920, 332600,
      -263150, 207460, -135970, 85290, -46000, 19470, -3170, -5660]
  | -5, true =>
    [12816380, 25778930, 33473400, 35956710, 24092660, 10933300, 2034740, 476020, -527760, 298530,
      -260410, 185410, -124140, 76760, -42910, 20660, -7300]
  | -4, false =>
    [-68272580, -244772010, -401499080, -310264000, -126196610, -25889450, 8674950, -3466870, 5342950,
      -4190630, 3472910, -2687010, 1990780, -1417560, 972190, -644660, 27440]
  | -4, true =>
    [1527850, -47656400, -80802610, -64177400, -15463420, 4899820, -4121870, 3732030, -4948240,
      4481490, -3784530, 3045430, -2306510, 1666770, -1155450, 772040, -499140]
  | -3, false =>
    [-424145660, -1246766020, -1248270220, -622660970, -198713670, 54292810, 26822870, -5104110,
      4943670, -3972850, 2564670, -1613370, 962840, -558920, 316850, -151500, 56590]
  | -3, true =>
    [-688232100, -2385487950, -2940017870, -1485415340, -293428090, -11517140, 24951180, -9247510,
      8384210, -4553240, 2763390, -1515650, 780260, -380700, 173050, -71990, 26010]
  | -2, false =>
    [567669060, 4064350660, 5035023470, 152829320, -746516430, 419083540, -166041850, 60099610,
      -32283620, 13880710, -5831990, 2434240, -982170, 389270, -150040, 56250, -21010]
  | -2, true =>
    [-7069376550, -16597893710, -11097535120, -1493154880, 376692990, 319439850, -21805420, 19821080,
      -8683150, 3481810, -1554450, 573540, -219880, 80220, -28110, 9600, -3220]
  | -1, false =>
    [38974344190, 84561510900, 31944073870, -13283005790, 1669364720, -521427220, 66550790, -42850260,
      13385250, -2831320, 923440, -232490, 58960, -13290, 2300, -200, -40]
  | -1, true =>
    [-20651594230, -23036087410, 3155873710, 4726921430, 900318890, -137887930, -57897740, -4835490,
      -1080260, 148490, -85090, 59940, -14590, 6280, -2080, 650, -280]
  | 0, false =>
    [296753363730, 240403683010, -95046351170, 536629680, 524739270, -34555590, 19675740, -6864120,
      13049750, -4931860, 1897460, -760560, 276060, -99220, 34320, -11550, 3770]
  | 0, true =>
    [7377391050, 16230738930, 8042858190, -2157931990, -1547420510, -260394620, 18745400, 11711330,
      1138280, 614530, -73900, 66970, -31980, 12520, -5690, 2360, -980]
  | 1, false =>
    [608956816770, -388223813720, 42665613540, -1406973100, 3414340770, -213797000, -190258160,
      170164530, -96313370, 43764470, -19224490, 7861600, -3075830, 1161050, -422250, 147980, -39230]
  | 1, true =>
    [-2521167610, -8548664180, -10059809970, -4510306400, -382542370, 188485170, 81772530, -5302950,
      4702060, -2782340, 1372750, -715470, 338300, -159980, 73410, -32790, 7260]
  | 2, false =>
    [-149725593230, -30006114100, 82547124320, -36902880840, 20977924020, -11572554290, 5547214690,
      -2596725410, 1152045640, -493214820, 204204220, -81666260, 31600400, -11788350, 4215170,
      -1427970, 447580]
  | 2, true =>
    [-5503638710, -12412671350, -7850231590, -856964060, 523154740, 287290730, -95651990, 49563830,
      -37693210, 22143110, -12580510, 6816320, -3548260, 1784210, -867160, 408390, -113800]
  | 3, false =>
    [21834917590, 19588551840, -8937931720, -705835380, 179543850, -1204719630, 1246790110, -986902750,
      700672770, -454448290, 277487070, -161282750, 90011580, -48541960, 25408910, -12955270, 6452220]
  | 3, true =>
    [-8839456740, -6546356120, 1773642670, 732139640, 1042305670, -833328340, 525932640, -396343130,
      260018390, -160452620, 94316230, -52847100, 28387430, -14645150, 7264410, -646270, 172460]
  | 4, false =>
    [-2185619640, -3542542850, -624970410, 297824030, -76146580, 180022040, -116212370, 73476130,
      -41015380, 19201720, -6955120, 728330, 1826460, -2466600, 2252300, -1756690, 1250680]
  | 4, true =>
    [1770448460, 2713044540, 540060540, -338312300, -278789820, -37776730, 37896700, -48624130,
      61146590, -59882290, 53094910, -43444220, 33366890, -24326900, 16965030, -11382530, 7307850]
  | 5, false =>
    [105814120, 263769510, 141322180, -5905950, 3169110, -11510350, 3688460, -2770560, 687690, -90580,
      -221510, 294060, -251140, 178080, -108310, 55210, -9890]
  | 5, true =>
    [-212535200, -492649530, -314924550, -39987570, 34249530, 26036030, -1605660, 6096730, -5906500,
      4773070, -3776160, 2728040, -1832040, 1133560, -634320, 305330, -99380]
  | 6, false =>
    [-10176150, -15418870, -4179690, 296910, -1269930, -1265310, -593100, -218420, 118150, -76250,
      69460, -45550, 28600, -16430, 8360, -3490, 800]
  | 6, true =>
    [10520480, 50269510, 58158810, 25613610, 3839950, -3884710, 1404740, -603750, 222090, -162680,
      114650, -55390, 12570, -4080, 2280, -2360, 290]
  | _, _ => []

def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def times (a : ℤ) (p : P) := p.map (a * ·)
def sub (p q : P) := add p (times (-1) q)
def shift (p : P) := add (times 3 p) (0::p)
def fourth (p : P) := shift (shift (shift (shift p)))

def diff : P → P
  | [] => []
  | _::p => add p (0::diff p)

def size : P → ℕ
  | [] => 0
  | a::p => a.natAbs + size p

def tick (a : ℤ) : Ball := ⟨a.toNat, (-a).toNat, 0⟩

def enclose (x : Ball) : P → Ball
  | [] => Ball.point 0
  | a::p => tick a + x * enclose x p

def start : Ball := ⟨0,908253447160,1⟩

def residual (j : ℤ) (d : Bool) : P :=
  let p := data j d
  let a := times 10560 (shift (sub (data (j+1) d) (data (j-1) d)))
  let b := times (-38) (sub (data (j+2) d) (data (j-2) d))
  let c := times (if d then -56 else 56) (add (data (j+2) (!d)) (data (j-2) (!d)))
  sub (times 25600 (add (shift (diff p)) (times (j*j) p))) (add a (fourth (add b c)))

def check (j : ℤ) (d : Bool) : Prop :=
  let v := enclose start (data j d) - (if j = 1 ∧ d = false then Ball.whole 1 else Ball.point 0)
  v.mag + v.rad ≤ 20000000 ∧ size (residual j d) ≤ 5120000000 * (82 + 100*j.natAbs^2)

instance (j : ℤ) (d : Bool) : Decidable (check j d) := by unfold check; infer_instance

set_option maxHeartbeats 2000000 in
private theorem inside : ∀ i : Fin 17, ∀ d : Bool, check (i.val - 8 : ℤ) d := by
  decide +kernel

theorem data_bound (j : ℤ) (d : Bool) : size (data j d) ≤ 1500000000000 := by
  unfold data
  split <;> decide +kernel

private theorem zero (j : ℤ) (d : Bool) (h : j < -6 ∨ 6 < j) : data j d = [] := by
  unfold data
  split <;> first | rfl | omega

theorem all (j : ℤ) (d : Bool) : check j d := by
  by_cases h : -8 ≤ j ∧ j ≤ 8
  · convert inside ⟨(j+8).toNat,by omega⟩ d using 2
    dsimp
    omega
  have off : j ≠ 1 := by omega
  simp only [check, residual, off, false_and, if_false, zero j d (by omega),
    zero (j+1) d (by omega), zero (j-1) d (by omega), zero (j+2) d (by omega),
    zero (j-2) d (by omega), zero (j+2) (!d) (by omega), zero (j-2) (!d) (by omega)]
  exact ⟨by decide, Nat.zero_le _⟩

noncomputable section

def val : P → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x * val p x

theorem val_add (p q : P) (x : ℝ) : val (add p q) x = val p x + val q x := by
  induction p generalizing q with
  | nil => simp [add, val]
  | cons a p ih =>
    cases q with
    | nil => simp [add, val]
    | cons b q => simp only [add, val, Int.cast_add, ih]; ring

theorem val_times (a : ℤ) (p : P) (x : ℝ) : val (times a p) x = a * val p x := by
  induction p with
  | nil => simp [times, val]
  | cons b p ih =>
    change val ((a*b)::times a p) x = _
    rw [val, ih, Int.cast_mul, val]
    ring

theorem val_sub (p q : P) (x : ℝ) : val (sub p q) x = val p x - val q x := by
  simp [sub, val_add, val_times, sub_eq_add_neg]

theorem val_shift (p : P) (x : ℝ) : val (shift p) x = (x+3) * val p x := by
  simp only [shift, val_add, val_times, val, Int.cast_zero, Int.cast_ofNat]
  ring

theorem val_fourth (p : P) (x : ℝ) : val (fourth p) x = (x+3)^4 * val p x := by
  simp only [fourth, val_shift]
  ring

theorem val_d (p : P) (x : ℝ) : HasDerivAt (val p) (val (diff p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x 0
  | cons a p ih =>
    refine (((hasDerivAt_id' x).mul ih).const_add (a:ℝ)).congr_deriv ?_
    simp [diff, val_add, val]

theorem cap (p : P) {x : ℝ} (h : |x| ≤ 1) : |val p x| ≤ (size p : ℝ) := by
  induction p with
  | nil => simp [size, val]
  | cons a p ih =>
    rw [size, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, val]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans ih

theorem holds (p : P) {b : Ball} {x : ℝ} (h : b.Holds x) :
    (enclose b p).Holds (val p x / 10^12) := by
  induction p with
  | nil => norm_num [enclose, Ball.Holds, Ball.point, val]
  | cons a p ih =>
    have t : (tick a).Holds ((a:ℝ) / 10^12) := by
      have e : (a.toNat:ℝ) - ((-a).toNat:ℝ) = a := by
        exact_mod_cast (show (a.toNat:ℤ) - ((-a).toNat:ℤ) = a by omega)
      rw [tick, Ball.Holds, e]
      norm_num [scale]
      ring
    rw [enclose, val, add_div, mul_div_assoc]
    exact t.add (h.mul ih)

def clock (T t : ℝ) := 4 * exp (t-T) - 3

theorem clock_cap {T t : ℝ} (peak : LinearPeak T) (ht : t ∈ Icc 0 T) : |clock T t| ≤ 1 := by
  unfold clock
  rw [abs_le]
  constructor
  · linarith only [peak.coordinate.1, exp_le_exp.mpr (show -T ≤ t-T by linarith [ht.1])]
  linarith only [exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)]

theorem clock_start {T : ℝ} (peak : LinearPeak T) : start.Holds (clock T 0) := by
  norm_num [clock, start, Ball.Holds, scale, abs_le]
  constructor <;> linarith only [peak.coordinate.1, peak.coordinate.2]

def trial (T : ℝ) (j : ℤ) (d : Bool) (t : ℝ) := val (data j d) (clock T t) / 10^12
def speed (T : ℝ) (j : ℤ) (d : Bool) (t : ℝ) :=
  val (shift (diff (data j d))) (clock T t) / 10^12

theorem trial_d (T : ℝ) (j : ℤ) (d : Bool) (t : ℝ) :
    HasDerivAt (trial T j d) (speed T j d t) t := by
  have dc : HasDerivAt (clock T) (clock T t + 3) t := by
    refine ((((hasDerivAt_id' t).sub_const T).exp.const_mul 4).sub_const 3).congr_deriv ?_
    simp [clock]
  refine (((val_d _ _).comp t dc).div_const (10^12)).congr_deriv ?_
  rw [speed, val_shift, mul_comm]

end
end Poly

open Poly
noncomputable section

def seed (j : ℤ) (d : Bool) : ℝ := if j = 1 ∧ d = false then 1 else 0

def drive (T t : ℝ) (q : ℤ → Bool → ℝ) (j : ℤ) (d : Bool) :=
  1.65 * exp (t-T) * (q (j+1) d - q (j-1) d) + exp (t-T)^4 *
    (-0.38 * (q (j+2) d - q (j-2) d) +
     (if d then -0.56 else 0.56) * (q (j+2) (!d) + q (j-2) (!d)))

def defect (T : ℝ) (j : ℤ) (d : Bool) (t : ℝ) :=
  speed T j d t + (j:ℝ)^2 * trial T j d t - drive T t (fun i e => trial T i e t) j d

private theorem small {b : Ball} {x : ℝ} (h : b.Holds x) (hc : b.mag + b.rad ≤ 20000000) :
    |x| ≤ 0.00002 := by
  have mag : |(b.pos : ℝ) - b.neg| ≤ (b.mag:ℝ) := by
    rw [Ball.mag, Nat.cast_add]
    rcases le_total b.neg b.pos with h|h
    · rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  have c : (b.mag:ℝ) + b.rad ≤ 20000000 := by exact_mod_cast hc
  rw [Ball.Holds, scale] at h
  push_cast at h
  rw [abs_le] at mag h ⊢
  constructor <;> linarith only [mag,h,c]

theorem initial {T : ℝ} (peak : LinearPeak T) (j : ℤ) (d : Bool) :
    |trial T j d 0 - seed j d| ≤ 0.00002 := by
  refine small ((holds (data j d) (clock_start peak)).sub ?_) (Poly.all j d).1
  unfold seed
  split
  · simpa using Ball.holds_whole 1
  simp [Ball.Holds, Ball.point]

theorem defect_cap {T t : ℝ} (peak : LinearPeak T) (h : t ∈ Icc 0 T) (j : ℤ) (d : Bool) :
    |defect T j d t| ≤ 0.00002 * (0.82 + (j:ℝ)^2) := by
  have eq : val (residual j d) (Poly.clock T t) = 25600 * 10^12 * defect T j d t := by
    simp only [Poly.residual, val_sub, val_times, val_add, val_fourth, val_shift, defect, speed,
      trial, drive, Poly.clock]
    cases d <;> norm_num <;> ring
  have a := cap (residual j d) (clock_cap peak h)
  rw [eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25600 * 10^12)] at a
  have b := (Nat.cast_le (α := ℝ)).mpr (Poly.all j d).2
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs,
    sq_abs] at b
  push_cast at b
  linarith only [a,b]

end
end Navier.Shear.Nonlinear.Column.PhaseObstruction

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.defect_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.defect_cap
