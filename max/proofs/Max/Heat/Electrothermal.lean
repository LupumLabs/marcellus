import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equilibria of two current-biased parallel thermistors

Each branch has conductance equal to its squared temperature, unit heat capacity,
and unit cooling to a positive ambient temperature. The branches exchange heat
with coupling `k ≥ 0` and share a signed source current. The sum and difference
of their balances reduce the unequal equilibria to a cubic in the temperature sum.
The strict onset test has a polynomial form executable on rational parameters.
-/

namespace Max.Electrothermal

set_option autoImplicit false

/-- Temperature rate in the branch at `x`, given common voltage `v` and neighbor `y`. -/
def rate (a k v x y : ℝ) : ℝ := a - x - k * (x - y) + v ^ 2 * x ^ 2

noncomputable def voltage (I x y : ℝ) : ℝ := I / (x ^ 2 + y ^ 2)

/-- Positive temperatures satisfying both thermal balances and the signed current law. -/
def Steady (a k I x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ ∃ v : ℝ, I = v * (x ^ 2 + y ^ 2) ∧
    rate a k v x y = 0 ∧ rate a k v y x = 0

theorem steady_iff_voltage {a k I x y : ℝ} :
    Steady a k I x y ↔ 0 < x ∧ 0 < y ∧
      rate a k (voltage I x y) x y = 0 ∧ rate a k (voltage I x y) y x = 0 := by
  constructor
  · rintro ⟨hx, hy, v, hI, hr₁, hr₂⟩
    have hq : x ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hv : voltage I x y = v := (div_eq_iff hq).mpr hI
    exact ⟨hx, hy, hv ▸ hr₁, hv ▸ hr₂⟩
  · rintro ⟨hx, hy, hr₁, hr₂⟩
    exact ⟨hx, hy, voltage I x y, (div_mul_cancel₀ I (ne_of_gt (by positivity))).symm,
      hr₁, hr₂⟩

/-- At equal temperatures the common rate is independent of the thermal coupling. -/
theorem symmetric_rate (a k I t : ℝ) :
    rate a k (voltage I t t) t t = a - t + (voltage I t t) ^ 2 * t ^ 2 := by
  simp [rate]

/-- The temperature difference multiplies a single transverse rate coefficient. -/
theorem difference_rate (a k v x y : ℝ) :
    rate a k v x y - rate a k v y x =
      (x - y) * (v ^ 2 * (x + y) - (1 + 2 * k)) := by
  unfold rate
  ring

/-- Difference of the two thermal rates after solving the common signed current law. -/
noncomputable def differenceRate (a k I x y : ℝ) : ℝ :=
  rate a k (voltage I x y) x y - rate a k (voltage I x y) y x

theorem swap_steady {a k I x y : ℝ} (h : Steady a k I x y) : Steady a k I y x := by
  obtain ⟨hx, hy, v, hI, hr₁, hr₂⟩ := h
  exact ⟨hy, hx, v, by rwa [add_comm], hr₂, hr₁⟩

/-- Reduced cubic evaluated at a candidate temperature sum. -/
def drive (a s : ℝ) : ℝ := s * (s - 2 * a) ^ 2

/-- Temperature sum at which the reconstructed squared difference vanishes, for `k < 1/2`. -/
noncomputable def onset (a k : ℝ) : ℝ := 4 * a / (1 - 2 * k)

/-- The two scalar equations are also sufficient. The common voltage reconstructed
as `I / (x² + y²)` has the sign required by the source current. -/
theorem unequal_balance_iff {a k I x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 ≤ k)
    (hd : x ≠ y) :
    Steady a k I x y ↔
      (1 + 2 * k) * (x - y) ^ 2 = (1 - 2 * k) * (x + y) ^ 2 - 4 * a * (x + y) ∧
      (1 + 2 * k) * I ^ 2 = drive a (x + y) := by
  have hc : 0 < 1 + 2 * k := by linarith
  have hs : 0 < x + y := add_pos hx hy
  constructor
  · rintro ⟨_, _, v, hI, hr₁, hr₂⟩
    have hz : (x - y) * (v ^ 2 * (x + y) - (1 + 2 * k)) = 0 := by
      rw [← difference_rate a k v x y, hr₁, hr₂, sub_self]
    have hv := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hd))
    unfold rate at hr₁ hr₂
    have hsum : v ^ 2 * (x ^ 2 + y ^ 2) = x + y - 2 * a := by
      linear_combination hr₁ + hr₂
    have hcq : (1 + 2 * k) * (x ^ 2 + y ^ 2) = (x + y) * (x + y - 2 * a) := by
      linear_combination (x + y) * hsum - (x ^ 2 + y ^ 2) * hv
    constructor
    · linear_combination 2 * hcq
    · rw [hI, drive]
      linear_combination (x + y) * (v ^ 2 * (x ^ 2 + y ^ 2) + (x + y - 2 * a)) * hsum -
        v ^ 2 * (x ^ 2 + y ^ 2) ^ 2 * hv
  · rintro ⟨hdiff, hI⟩
    let q := x ^ 2 + y ^ 2
    let v := I / q
    have hq : q ≠ 0 := ne_of_gt (show 0 < x ^ 2 + y ^ 2 by positivity)
    have hcq : (1 + 2 * k) * q = (x + y) * (x + y - 2 * a) := by
      dsimp [q]
      linear_combination hdiff / 2
    unfold drive at hI
    have hv : v ^ 2 * (x + y) = 1 + 2 * k := by
      have hz : (1 + 2 * k) * (I ^ 2 * (x + y) - (1 + 2 * k) * q ^ 2) = 0 := by
        linear_combination (x + y) * hI - ((1 + 2 * k) * q + (x + y) * (x + y - 2 * a)) * hcq
      have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc.ne')
      dsimp [v]
      field_simp [hq]
      linear_combination he
    have hsum : v ^ 2 * (x ^ 2 + y ^ 2) = x + y - 2 * a := by
      apply mul_left_cancel₀ hs.ne'
      change (x + y) * (v ^ 2 * q) = _
      linear_combination q * hv + hcq
    apply steady_iff_voltage.mpr
    change 0 < x ∧ 0 < y ∧ rate a k v x y = 0 ∧ rate a k v y x = 0
    refine ⟨hx, hy, ?_, ?_⟩ <;> unfold rate
    · linear_combination hsum / 2 + (x - y) * hv / 2
    · linear_combination hsum / 2 - (x - y) * hv / 2

private theorem drive_strict {a x y : ℝ} (hx : 0 ≤ x) (hax : 2 * a ≤ x) (hxy : x < y) :
    drive a x < drive a y := by
  have h₁ : (x - 2 * a) ^ 2 ≤ (y - 2 * a) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h₂ : 0 < (y - 2 * a) ^ 2 := sq_pos_of_pos (by linarith)
  exact (mul_le_mul_of_nonneg_left h₁ hx).trans_lt (mul_lt_mul_of_pos_right hxy h₂)

private theorem onset_gt {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (ht : 0 < 1 - 2 * k) :
    2 * a < onset a k := (lt_div_iff₀ ht).mpr (by nlinarith [mul_nonneg ha.le hk])

private theorem sum_above_onset {a k x y : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hs : 0 < x + y)
    (hd : x ≠ y) (he : (1 + 2 * k) * (x - y) ^ 2 = (1 - 2 * k) * (x + y) ^ 2 - 4 * a * (x + y)) :
    0 < 1 - 2 * k ∧ onset a k < x + y := by
  have hpos : 0 < (1 + 2 * k) * (x - y) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))
  have hprod : 0 < (x + y) * ((1 - 2 * k) * (x + y) - 4 * a) := by nlinarith only [he, hpos]
  have hv : 0 < (1 - 2 * k) * (x + y) - 4 * a := pos_of_mul_pos_right hprod hs.le
  have ht : 0 < 1 - 2 * k := pos_of_mul_pos_left (by linarith : 0 < (1 - 2 * k) * (x + y)) hs.le
  exact ⟨ht, (div_lt_iff₀ ht).mpr (by linarith [mul_comm (x + y) (1 - 2 * k)])⟩

private theorem drive_reaches {a t target : ℝ} (ha : 0 < a) (ht : 2 * a < t)
    (hgt : drive a t < target) : ∃ s, t < s ∧ drive a s = target := by
  have htar : 0 < target := lt_trans (mul_pos (by linarith) (sq_pos_of_pos
    (by linarith)) : 0 < drive a t) hgt
  let b := t + target + 1
  have hb : t ≤ b := by dsimp [b]; linarith
  have hs : 1 ≤ b - 2 * a := by dsimp [b]; linarith
  have hf : target ≤ drive a b := by
    calc
      target ≤ b := by dsimp [b]; linarith
      _ = b * 1 := (mul_one _).symm
      _ ≤ b * (b - 2 * a) ^ 2 := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (b - 2 * a - 1)]) (by dsimp [b]; linarith)
  have hc : Continuous (drive a) := by unfold drive; fun_prop
  obtain ⟨s, hinterval, hsval⟩ := intermediate_value_Icc hb hc.continuousOn ⟨hgt.le, hf⟩
  refine ⟨s, lt_of_le_of_ne hinterval.1 ?_, hsval⟩
  rintro rfl
  exact hgt.ne hsval

/-- Unequal positive equilibria exist precisely above the strict threshold. The
result applies to both signs of the current and includes the coupling boundary. -/
theorem bifurcation {a k I : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    (∃ x y, Steady a k I x y ∧ x ≠ y) ↔
      0 < 1 - 2 * k ∧ drive a (onset a k) < (1 + 2 * k) * I ^ 2 := by
  constructor
  · rintro ⟨x, y, hst, hd⟩
    obtain ⟨he, hj⟩ := (unequal_balance_iff hst.1 hst.2.1 hk hd).mp hst
    obtain ⟨ht, hs⟩ := sum_above_onset ha hk (add_pos hst.1 hst.2.1) hd he
    have hm := onset_gt ha hk ht
    exact ⟨ht, hj ▸ drive_strict (by linarith) hm.le hs⟩
  · rintro ⟨ht, hj⟩
    have hm := onset_gt ha hk ht
    obtain ⟨s, hs, hI⟩ := drive_reaches ha hm hj
    have hs0 : 0 < s := by linarith
    have hc : 0 < 1 + 2 * k := by linarith
    have hs' := (div_lt_iff₀ ht).mp hs
    let w := ((1 - 2 * k) * s ^ 2 - 4 * a * s) / (1 + 2 * k)
    have hw : 0 < w := by
      apply div_pos _ hc
      nlinarith only [mul_pos hs0 (sub_pos.mpr hs')]
    have hw' : w < s ^ 2 := by
      apply (div_lt_iff₀ hc).mpr
      nlinarith only [mul_pos ha hs0, mul_nonneg hk (sq_nonneg s)]
    let d := Real.sqrt w
    have hdpos : 0 < d := Real.sqrt_pos.mpr hw
    have hds : d < s := (Real.sqrt_lt' hs0).mpr hw'
    let x := (s + d) / 2
    let y := (s - d) / 2
    have hx : 0 < x := by dsimp [x]; linarith
    have hy : 0 < y := by dsimp [y]; linarith
    have hsum : x + y = s := by dsimp [x, y]; ring
    have hdiff : x - y = d := by dsimp [x, y]; ring
    have hd : x ≠ y := by intro he; rw [he, sub_self] at hdiff; linarith
    refine ⟨x, y, (unequal_balance_iff hx hy hk hd).mpr ⟨?_, ?_⟩, hd⟩
    · rw [hsum, hdiff, show d ^ 2 = w from Real.sq_sqrt hw.le]
      dsimp [w]
      field_simp
    · rw [hsum, hI]

/-- The cubic fixes the total temperature above onset. The squared difference
then fixes the individual temperatures once the hotter branch is labeled. -/
theorem ordered_unique {a k I x y z w : ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (h : Steady a k I x y) (h' : Steady a k I z w) (hxy : y < x) (hzw : w < z) :
    x = z ∧ y = w := by
  obtain ⟨hd, hj⟩ := (unequal_balance_iff h.1 h.2.1 hk hxy.ne').mp h
  obtain ⟨hd', hj'⟩ := (unequal_balance_iff h'.1 h'.2.1 hk hzw.ne').mp h'
  have he := sum_above_onset ha hk (add_pos h.1 h.2.1) hxy.ne' hd
  have he' := sum_above_onset ha hk (add_pos h'.1 h'.2.1) hzw.ne' hd'
  have hm := onset_gt ha hk he.1
  have hs : x + y = z + w := by
    rcases lt_trichotomy (x + y) (z + w) with hl | hl | hl
    · exact False.elim ((drive_strict (add_pos h.1 h.2.1).le (hm.trans he.2).le hl).ne
        (hj.symm.trans hj'))
    · exact hl
    · exact False.elim ((drive_strict (add_pos h'.1 h'.2.1).le (hm.trans he'.2).le hl).ne
        (hj'.symm.trans hj))
  rw [hs] at hd
  have hsq : (x - y) ^ 2 = (z - w) ^ 2 :=
    mul_left_cancel₀ (by linarith : 1 + 2 * k ≠ 0) (hd.trans hd'.symm)
  have hdiff := (sq_eq_sq₀ (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hzw.le)).mp hsq
  exact ⟨by linarith, by linarith⟩

/-- Given one ordered unequal equilibrium, this describes all unequal equilibria. -/
theorem unequal_iff_eq_or_swap {a k I x y z w : ℝ} (ha : 0 < a) (hk : 0 ≤ k)
    (h : Steady a k I x y) (hxy : y < x) :
    (Steady a k I z w ∧ z ≠ w) ↔ (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
  constructor
  · rintro ⟨h', hd⟩
    rcases lt_or_gt_of_ne hd with hl | hg
    · obtain ⟨hw, hz⟩ := ordered_unique ha hk (swap_steady h') h hl hxy
      exact Or.inr ⟨hz, hw⟩
    · exact Or.inl (ordered_unique ha hk h' h hg hxy)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h, hxy.ne'⟩
    · exact ⟨swap_steady h, hxy.ne⟩

/-- Above onset there are exactly two labeled unequal equilibria, interchanged by swapping lanes. -/
theorem exactly_two_unequal_iff {a k I : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    (∃ x y : ℝ, y < x ∧ ∀ z w : ℝ,
      (Steady a k I z w ∧ z ≠ w) ↔ (z = x ∧ w = y) ∨ (z = y ∧ w = x)) ↔
      0 < 1 - 2 * k ∧ drive a (onset a k) < (1 + 2 * k) * I ^ 2 := by
  rw [← bifurcation ha hk]
  constructor
  · rintro ⟨x, y, _, hpairs⟩
    exact ⟨x, y, (hpairs x y).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨x, y, h, hd⟩
    rcases lt_or_gt_of_ne hd with hl | hg
    · exact ⟨y, x, hl, fun _ _ => unequal_iff_eq_or_swap ha hk (swap_steady h) hl⟩
    · exact ⟨x, y, hg, fun _ _ => unequal_iff_eq_or_swap ha hk h hg⟩

private theorem polynomial_threshold {a k I : ℝ} (hk : 0 ≤ k) (ht : 0 < 1 - 2 * k) :
    drive a (onset a k) < (1 + 2 * k) * I ^ 2 ↔
      16 * a ^ 3 * (1 + 2 * k) < I ^ 2 * (1 - 2 * k) ^ 3 := by
  have hc : 0 < 1 + 2 * k := by linarith
  have value : drive a (onset a k) =
      (1 + 2 * k) * (16 * a ^ 3 * (1 + 2 * k) / (1 - 2 * k) ^ 3) := by
    unfold drive onset
    field_simp [ht.ne']
    ring
  rw [value, mul_lt_mul_iff_right₀ hc, div_lt_iff₀ (pow_pos ht 3)]

/-- Two rational comparisons for a positive ambient and a nonnegative coupling. -/
def checkUnequal (a k I : ℚ) (_ : 0 < a) (_ : 0 ≤ k) : Bool :=
  decide (0 < 1 - 2 * k ∧ 16 * a ^ 3 * (1 + 2 * k) < I ^ 2 * (1 - 2 * k) ^ 3)

/-- The rational decision tests existence of unequal positive *real* temperatures.
It requires no field division, cubic root search, or rational temperature witness. -/
theorem checkUnequal_spec {a k I : ℚ} (ha : 0 < a) (hk : 0 ≤ k) :
    checkUnequal a k I ha hk = true ↔ ∃ x y : ℝ, Steady a k I x y ∧ x ≠ y := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  rw [bifurcation ha' hk']
  simp only [checkUnequal, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, hI⟩
    have ht' : 0 < 1 - 2 * (k : ℝ) := by exact_mod_cast ht
    exact ⟨ht', (polynomial_threshold hk' ht').mpr (by exact_mod_cast hI)⟩
  · rintro ⟨ht, hI⟩
    exact ⟨by exact_mod_cast ht, by exact_mod_cast (polynomial_threshold hk' ht).mp hI⟩

end Max.Electrothermal

/-- info: 'Max.Electrothermal.unequal_balance_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Electrothermal.unequal_balance_iff

/-- info: 'Max.Electrothermal.exactly_two_unequal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Electrothermal.exactly_two_unequal_iff

/-- info: 'Max.Electrothermal.checkUnequal_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Electrothermal.checkUnequal_spec
