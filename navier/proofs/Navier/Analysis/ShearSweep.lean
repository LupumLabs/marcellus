import Navier.Analysis.ShearResponse

/-!
# A fixed-point enclosure of the physical-time shear maximum

Use the monotone part of the stationary equation to enclose the winning
decay coordinate. Each product rounded down costs at most one unit in
the last place. Split the two sign tests and the gain into positive
and negative terms so the arithmetic predicate uses only naturals.
-/

namespace Navier.Shear.Sweep

open Real Set Design

set_option autoImplicit false

def unit : ℕ := 2^63

def scale : ℕ := 10^12

def power (k : ℕ) : ℕ → ℕ
  | 0 => unit
  | j + 1 => power k j * k / unit

/-- A safe upper enclosure, not necessarily the least integer upper bound. -/
def ceilPower (k j : ℕ) : ℕ := power k j + j

noncomputable def coord (k : ℕ) : ℝ := k / (unit : ℝ)

private theorem unit_pos : 0 < (unit : ℝ) := by norm_num [unit]

private theorem powers {k : ℕ} (hk : k ≤ unit) (j : ℕ) :
    power k j ≤ (unit : ℝ) * coord k ^ j ∧ (unit : ℝ) * coord k ^ j ≤ ceilPower k j := by
  have hu := unit_pos
  have hx : 0 ≤ coord k := by unfold coord; positivity
  have h1 : coord k ≤ 1 := (div_le_one hu).mpr (by exact_mod_cast hk)
  induction j with
  | zero => simp [ceilPower, power]
  | succ j ih =>
    have eu : (power k (j+1) : ℝ) ≤ (power k j : ℝ) * coord k := by
      rw [coord, ← mul_div_assoc, le_div_iff₀ hu]
      exact_mod_cast Nat.div_mul_le_self (power k j * k) unit
    have el : (power k j : ℝ) * coord k ≤ power k (j+1) + (1 : ℝ) := by
      rw [coord, ← mul_div_assoc, div_le_iff₀ hu]
      have lt := Nat.lt_div_mul_add (a := power k j * k) (show 0 < unit by decide)
      rw [add_mul, one_mul]
      exact_mod_cast lt.le
    rw [pow_succ, ← mul_assoc]
    refine ⟨eu.trans (mul_le_mul_of_nonneg_right ih.1 hx), ?_⟩
    have up := mul_le_mul_of_nonneg_right ih.2 hx
    unfold ceilPower at *
    push_cast at *
    linarith only [el, up, mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h1]

def left (a : ℕ) (p : ℕ → ℕ) := a^2 * (135 * p 1 + 7 * p 5)
def right (a : ℕ) (p : ℕ → ℕ) := a^2 * (45 * unit + 92 * p 2 + 5 * p 8) + 360 * p 2
def positive (a : ℕ) (p : ℕ → ℕ) :=
  180 * p 4 + a^2 * (45 * p 2 + 46 * p 4 + p 10)
def negative (a : ℕ) (p : ℕ → ℕ) := a^2 * (90 * p 3 + 2 * p 7)

structure Row where
  amplitude : ℕ
  lo : ℕ
  hi : ℕ
  floor : ℕ

def check (r : Row) : Bool :=
  let a := r.amplitude
  let l := r.lo
  let h := r.hi
  decide (8 ≤ a ∧ 0 < l ∧ l ≤ h ∧ 1000 * h ≤ 555 * unit ∧
    left a (ceilPower l) < right a (power l) ∧
    right a (ceilPower h) < left a (power h) ∧
    180 * unit * r.floor + scale * negative a (ceilPower h) < scale * positive a (power l) ∧
    scale * positive a (ceilPower h) < 180 * unit * (r.floor + 1) + scale * negative a (power l))

private theorem compare {a k : ℕ} (ha : 8 ≤ a) (hk : 0 < k) (hk' : k ≤ unit) :
    (left a (ceilPower k) < right a (power k) → Design.slope (coord k) < 360 / (a:ℝ)^2) ∧
    (right a (ceilPower k) < left a (power k) → 360 / (a:ℝ)^2 < Design.slope (coord k)) := by
  have hu := unit_pos
  have hp : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hx : 0 < coord k := by unfold coord; positivity
  have mid : (unit:ℝ) * (coord k)^2 * (a:ℝ)^2 * (Design.slope (coord k) - 360 / (a:ℝ)^2) =
      (a:ℝ)^2 * (135 * (unit * coord k) + 7 * (unit * coord k^5)) -
      ((a:ℝ)^2 * (45 * unit + 92 * (unit * coord k^2) + 5 * (unit * coord k^8)) +
        360 * (unit * coord k^2)) := by
    unfold Design.slope
    field_simp
    ring
  have nz : 0 < (unit:ℝ) * (coord k)^2 * (a:ℝ)^2 := by positivity
  have bd := powers hk'
  have hp2 := sq_nonneg (a:ℝ)
  have b1 := bd 1
  rw [pow_one] at b1
  constructor
  · intro e
    have c : (left a (ceilPower k):ℝ) < right a (power k) := by exact_mod_cast e
    unfold left right at c
    push_cast at c
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ nz.le
    rw [mid]
    linarith only [c, mul_le_mul_of_nonneg_left b1.2 hp2, mul_le_mul_of_nonneg_left (bd 5).2 hp2,
      mul_le_mul_of_nonneg_left (bd 2).1 hp2, mul_le_mul_of_nonneg_left (bd 8).1 hp2, (bd 2).1]
  · intro e
    have c : (right a (ceilPower k):ℝ) < left a (power k) := by exact_mod_cast e
    unfold left right at c
    push_cast at c
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ nz.le
    rw [mid]
    linarith only [c, mul_le_mul_of_nonneg_left b1.1 hp2, mul_le_mul_of_nonneg_left (bd 5).1 hp2,
      mul_le_mul_of_nonneg_left (bd 2).2 hp2, mul_le_mul_of_nonneg_left (bd 8).2 hp2, (bd 2).2]

private theorem height {a l h n : ℕ} {x : ℝ} (hh : h ≤ unit) (hl : l ≤ h)
    (hx : x ∈ Icc (coord l) (coord h))
    (lower : 180 * unit * n + scale * negative a (ceilPower h) < scale * positive a (power l))
    (upper : scale * positive a (ceilPower h) < 180 * unit * (n + 1) + scale * negative a (power l)) :
    gain a x ∈ Ioo ((n:ℝ)/scale) (((n:ℝ)+1)/scale) := by
  have hu := unit_pos
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have lc : 0 ≤ coord l := by unfold coord; positivity
  have xl := hx.1
  have xh := hx.2
  have lb (i : ℕ) : (power l i : ℝ) ≤ unit * x^i :=
    (powers (hl.trans hh) i).1.trans (by gcongr)
  have ub (i : ℕ) : (unit:ℝ) * x^i ≤ ceilPower h i :=
    le_trans (by gcongr; exact lc.trans xl) (powers hh i).2
  have lo : 180 * (unit:ℝ) * n + scale * negative a (ceilPower h) < scale * (positive a (power l):ℝ) :=
    by exact_mod_cast lower
  have hi : (scale:ℝ) * positive a (ceilPower h) <
      180 * (unit:ℝ) * ((n:ℝ)+1) + scale * (negative a (power l):ℝ) := by exact_mod_cast upper
  unfold positive negative at lo hi
  push_cast at lo hi
  have L (i : ℕ) := mul_le_mul_of_nonneg_left (lb i)
    (show 0 ≤ (scale:ℝ)*(a:ℝ)^2 by positivity)
  have U (i : ℕ) := mul_le_mul_of_nonneg_left (ub i)
    (show 0 ≤ (scale:ℝ)*(a:ℝ)^2 by positivity)
  unfold gain
  constructor
  · apply (div_lt_iff₀ hs).mpr
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [lo, L 2, L 4, L 10, U 3, U 7, mul_le_mul_of_nonneg_left (lb 4) hs.le]
  · apply (lt_div_iff₀ hs).mpr
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [hi, U 2, U 4, U 10, L 3, L 7, mul_le_mul_of_nonneg_left (ub 4) hs.le]

/-- The checker pins both the winning coordinate and the physical energy. -/
def Encloses (r : Row) : Prop :=
  ∃ t q, Admissible r.amplitude q t ∧ exp (-t) ∈ Ioo (coord r.lo) (coord r.hi) ∧
    observed q t ∈ Ioo ((r.floor:ℝ)/scale) (((r.floor:ℝ)+1)/scale) ∧
    (∀ s f, Admissible r.amplitude f s → observed f s ≤ observed q t) ∧
    ∀ s f, Admissible r.amplitude f s → observed f s = observed q t → s = t

theorem sound (r : Row) (accepted : check r) : Encloses r := by
  simp only [check, decide_eq_true_eq] at accepted
  obtain ⟨ha,hl,lh,hh,lo,hi,gl,gu⟩ := accepted
  have hu := unit_pos
  have h₁ : 0 < coord r.lo := by unfold coord; positivity
  have h₂ : coord r.lo ≤ coord r.hi := by unfold coord; gcongr
  have h₃ : coord r.hi ≤ onset := by
    refine le_trans ?_ onset_spec.1.1
    unfold coord
    rw [div_le_iff₀ hu]
    have b : 1000 * (r.hi:ℝ) ≤ 555 * (unit:ℝ) := by exact_mod_cast hh
    linarith only [b, hu]
  have small : r.hi ≤ unit := by omega
  have sup : Design.critical < |(r.amplitude:ℝ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have b : (8:ℝ) ≤ r.amplitude := by exact_mod_cast ha
    linarith only [b, critical_bounds.2]
  obtain ⟨x,hx,_,win⟩ := winner sup
  have xp := hx.1
  have xu := hx.2.trans onset_mem.2
  have best : IsMaxOn (gain r.amplitude) (Icc 0 1) x := by
    intro y hy
    by_cases eq : y = x
    · exact (congrArg (gain r.amplitude) eq).le
    exact (win y hy eq).le
  have stat := stationarity ⟨xp,xu⟩ best (critical_pos.trans sup)
  have xm : x ∈ Ioc 0 onset := ⟨xp,hx.2.le⟩
  have xl := (slope_strictMono.lt_iff_lt ⟨h₁,h₂.trans h₃⟩ xm).mp
    (((compare ha hl (lh.trans small)).1 lo).trans_eq stat.symm)
  have xh := (slope_strictMono.lt_iff_lt xm ⟨h₁.trans_le h₂,h₃⟩).mp
    (stat.trans_lt ((compare ha (hl.trans_le lh) small).2 hi))
  have ht := neg_pos.mpr (log_neg xp xu)
  obtain ⟨q,hq,eq⟩ := (sharp r.amplitude ht.le).1
  rw [neg_neg, exp_log xp] at eq
  refine ⟨_,q,hq,?_,?_,?_,?_⟩
  · rw [neg_neg, exp_log xp]
    exact ⟨xl,xh⟩
  · rw [eq]
    exact height small lh ⟨xl.le,xh.le⟩ gl gu
  · intro s f hf
    rw [eq]
    exact hf.bound.trans (best ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hf.nonneg)⟩)
  · intro s f hf e
    by_contra ne
    have ne' : exp (-s) ≠ x := by
      intro he
      rw [← he, log_exp, neg_neg] at ne
      exact ne rfl
    have lt := win _ ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hf.nonneg)⟩ ne'
    exact (hf.bound.trans_lt lt).ne (e.trans eq)

/-- Each row encloses one maximum. The enumeration checks the entire
integer amplitude range and fixes the order for external replay. -/
def rows : List Row :=
  [⟨8, 5064064312532869432, 5064064312532869456, 1094221586955⟩,
   ⟨9, 4963505157026598187, 4963505157026598211, 1361697572297⟩,
   ⟨10, 4899303806737259530, 4899303806737259554, 1661945101120⟩,
   ⟨11, 4855155797268665464, 4855155797268665488, 1994536588895⟩,
   ⟨12, 4823239165913370741, 4823239165913370765, 2359260612923⟩,
   ⟨13, 4799301471414107282, 4799301471414107306, 2756000410744⟩,
   ⟨14, 4780829905640000786, 4780829905640000810, 3184686359806⟩,
   ⟨15, 4766246898517929272, 4766246898517929296, 3645274506502⟩,
   ⟨16, 4754514862539137563, 4754514862539137587, 4137735837774⟩,
   ⟨17, 4744925545021667996, 4744925545021668020, 4662050501408⟩,
   ⟨18, 4736980530438846841, 4736980530438846865, 5218204503349⟩,
   ⟨19, 4730319985250556168, 4730319985250556192, 5806187728371⟩,
   ⟨20, 4724678394063961230, 4724678394063961254, 6425992706061⟩,
   ⟨21, 4719856102501458482, 4719856102501458506, 7077613815369⟩,
   ⟨22, 4715700478353622878, 4715700478353622902, 7761046756978⟩,
   ⟨23, 4712093120001421134, 4712093120001421158, 8476288194505⟩,
   ⟨24, 4708940976107741448, 4708940976107741472, 9223335505123⟩,
   ⟨25, 4706170058556540373, 4706170058556540397, 10002186602856⟩,
   ⟨26, 4703720912876731169, 4703720912876731193, 10812839811165⟩,
   ⟨27, 4701545303253316706, 4701545303253316730, 11655293769663⟩,
   ⟨28, 4699603751799158195, 4699603751799158219, 12529547364826⟩,
   ⟨29, 4697863688266918449, 4697863688266918473, 13435599677878⟩,
   ⟨30, 4696298042307353649, 4696298042307353673, 14373449945127⟩,
   ⟨31, 4694884160811021003, 4694884160811021027, 15343097527454⟩,
   ⟨32, 4693602966951283768, 4693602966951283792, 16344541886611⟩]

theorem verified :
    rows.map Row.amplitude = List.range' 8 25 ∧ ∀ r ∈ rows, Encloses r := by
  have ok : rows.all check = true := by decide +kernel
  exact ⟨by decide, fun r hr => sound r (List.all_eq_true.mp ok r hr)⟩

end Navier.Shear.Sweep

/-- info: 'Navier.Shear.Sweep.sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Sweep.sound

/-- info: 'Navier.Shear.Sweep.verified' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Sweep.verified
