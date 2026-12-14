import Navier.Stokes3NormalHeatDecayCapture.Fixed
import Mathlib.Analysis.Complex.Exponential

open Aeneas Aeneas.Std Result WP
open NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3NormalHeatDecayCapture

/-- Real value of a Q48 word. -/
noncomputable def value (word : Int) : ℝ := (word : ℝ) / (scale : ℝ)

private theorem scale_pos : (0 : ℝ) < (scale : ℝ) := by
  exact_mod_cast (show (0 : Int) < scale by decide)

private theorem value_nonneg {word : Int} (nonneg : 0 ≤ word) : 0 ≤ value word :=
  div_nonneg (by exact_mod_cast nonneg) scale_pos.le

private theorem value_le_value {x y : Int} (h : x ≤ y) : value x ≤ value y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

private theorem ediv_floor {a d : Int} (hd : 0 < d) : ((a / d : Int) : ℝ) ≤ (a : ℝ) / d := by
  refine (le_div_iff₀ (by exact_mod_cast hd)).2 ?_
  have rem := Int.emod_nonneg a hd.ne'
  have split := Int.emod_add_ediv_mul a d
  exact_mod_cast (show a / d * d ≤ a by omega)

private theorem scaled_term_le (x t : Int) (k : Nat) :
    value ((t * x / scale) / ((k : Int) + 1)) ≤ value t * value x / ((k : ℝ) + 1) := by
  have hk : 0 < (k : Int) + 1 := by omega
  have hkr : 0 < (k : ℝ) + 1 := by positivity
  have hFloor := ediv_floor (a := t * x / scale) hk
  have hMul := ediv_floor (a := t * x) (d := scale) (by decide)
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at hFloor
  unfold value
  calc
    _ ≤ (((t * x / scale : Int) : ℝ) / ((k : ℝ) + 1)) / (scale : ℝ) :=
      div_le_div_of_nonneg_right hFloor scale_pos.le
    _ ≤ ((((t * x : Int) : ℝ) / (scale : ℝ)) / ((k : ℝ) + 1)) / (scale : ℝ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hMul hkr.le) scale_pos.le
    _ = _ := by
      push_cast
      field_simp [scale_pos.ne', hkr.ne']

private theorem taylor_succ (y : ℝ) (n : Nat) :
    y ^ n / (n.factorial : ℝ) * y / ((n : ℝ) + 1) =
      y ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hnext : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hn.ne', hnext.ne']

private theorem series_le_taylor (x : Int) (nonneg : 0 ≤ x) (n : Nat) :
    value (series x n).1 ≤ (value x)^n / (n.factorial : ℝ) ∧
    value (series x n).2 ≤ ∑ i ∈ Finset.range (n + 1), (value x)^i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [series, value]
  | succ n ih =>
    let term := (series x n).1
    let next := (term * x / scale) / ((n : Int) + 1)
    have hNext : value next ≤ (value x)^(n + 1) / ((n + 1).factorial : ℝ) := by
      calc
        _ ≤ value term * value x / ((n : ℝ) + 1) := scaled_term_le x term n
        _ ≤ (value x)^n / (n.factorial : ℝ) * value x / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ih.1 (value_nonneg nonneg)) (by positivity)
        _ = _ := taylor_succ (value x) n
    refine ⟨hNext, ?_⟩
    change value ((series x n).2 + next) ≤
      ∑ i ∈ Finset.range ((n + 1) + 1), (value x)^i / (i.factorial : ℝ)
    rw [Finset.sum_range_succ]
    have sum_eq : value ((series x n).2 + next) = value (series x n).2 + value next := by
      simp only [value, Int.cast_add, add_div]
    rw [sum_eq]
    exact add_le_add ih.2 hNext

/-- The downward integer recurrence bounds the real Taylor polynomial and
hence the exponential from below. -/
theorem series_le_exp (x : Int) (nonneg : 0 ≤ x) (n : Nat) :
    value (series x n).2 ≤ Real.exp (value x) :=
  (series_le_taylor x nonneg n).2.trans
    (Real.sum_le_exp_of_nonneg (value_nonneg nonneg) (n + 1))

private theorem reciprocal_le_word {d : Int} (hd : scale ≤ d) :
    (value d)⁻¹ ≤ value (ceilQuotient (scale * scale) d) := by
  have hdInt : 0 < d := lt_of_lt_of_le (by decide) hd
  have hdReal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdInt
  have hProd : (scale : ℝ) * scale ≤
      (ceilQuotient (scale * scale) d : ℝ) * d := by
    exact_mod_cast le_ceilQuotient_mul (scale * scale) d hdInt
  have h := (div_le_iff₀ hdReal).2 hProd
  have h' := div_le_div_of_nonneg_right h scale_pos.le
  calc
    _ = ((scale : ℝ) * scale / (d : ℝ)) / (scale : ℝ) := by
      unfold value
      field_simp [scale_pos.ne', hdReal.ne']
    _ ≤ _ := h'

/-- The upward reciprocal of the downward Taylor sum bounds the
negative exponential at its nonnegative Q48 argument. -/
theorem series_reciprocal_bounds_exp (x : Int) (nonneg : 0 ≤ x) :
    Real.exp (-value x) ≤ value (ceilQuotient (scale * scale) (series x 24).2) := by
  let d := (series x 24).2
  have d_ge : scale ≤ d := series_sum_ge_scale nonneg 24
  have d_pos : 0 < value d := div_pos
    (by exact_mod_cast (lt_of_lt_of_le (show (0 : Int) < scale by decide) d_ge)) scale_pos
  rw [Real.exp_neg]
  exact ((inv_le_inv₀ (Real.exp_pos _) d_pos).2 (series_le_exp x nonneg 24)).trans
    (reciprocal_le_word d_ge)

private theorem square_le_word (x : Int) : (value x)^2 ≤ value (ceilSquare x) := by
  have hProd : (x : ℝ) * x ≤ (ceilSquare x : ℝ) * scale := by
    exact_mod_cast square_le_ceilSquare_mul x
  have h := (div_le_iff₀ scale_pos).2 hProd
  have h' := div_le_div_of_nonneg_right h scale_pos.le
  calc
    _ = ((x : ℝ) * x / (scale : ℝ)) / (scale : ℝ) := by
      unfold value
      ring
    _ ≤ _ := h'

private theorem pow_four_le_word (x : Int) :
    (value x)^4 ≤ value (ceilSquare (ceilSquare x)) := by
  have square := square_le_word x
  have nonneg : 0 ≤ (value x)^2 := sq_nonneg _
  have squared := pow_le_pow_left₀ nonneg square 2
  rw [← pow_mul] at squared
  exact squared.trans (square_le_word (ceilSquare x))

private theorem quarter_le_argument (a : Int) (bin : Nat) :
    4 * value (quarterWord a bin) ≤ value a * (4 * (bin : ℝ))^2 := by
  have lower := value_le_value (min_le_left (4 * a * (bin : Int)^2) (8 * scale))
  unfold quarterWord
  refine (mul_le_mul_of_nonneg_left lower (by norm_num)).trans ?_
  apply le_of_eq
  unfold value
  push_cast
  ring

private theorem decayWord_bounds_exp (a : Int) (bin : Nat) (ha : 0 ≤ a) :
    Real.exp (-(value a * (4 * (bin : ℝ))^2)) ≤ value (decayWord a bin) := by
  let x := quarterWord a bin
  let d := (series x 24).2
  let r := ceilQuotient (scale * scale) d
  have x_nonneg : 0 ≤ x := le_min (by positivity) (by decide)
  have reciprocal : Real.exp (-value x) ≤ value r := series_reciprocal_bounds_exp x x_nonneg
  have first := pow_le_pow_left₀ (Real.exp_pos _).le reciprocal 4
  have exp_four : (Real.exp (-value x))^4 = Real.exp (-(4 * value x)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [exp_four] at first
  change _ ≤ value (ceilSquare (ceilSquare r))
  exact (Real.exp_le_exp.mpr (neg_le_neg (quarter_le_argument a bin))).trans
    (first.trans (pow_four_le_word r))

/-- The exact emitted kernel terminates with a Q48 upper of the physical
heat decay for any lower lag word and lower bin radius. -/
theorem bin_decay_encloses (a : I128) (bin : Usize) {nu lag q : ℝ}
    (ha : 0 ≤ a.val) (ha_cap : a.val ≤ 2 * scale) (hb : bin.val < 64)
    (lag_word : value a.val ≤ nu * lag) (bin_floor : 4 * (bin.val : ℝ) ≤ q) :
    kernel.bin_decay a bin ⦃ out => Real.exp (-(nu * lag * q^2)) ≤ value out.val ∧
      0 ≤ out.val ∧ out.val ≤ scale ⦄ := by
  apply spec_mono (bin_decay_exact a bin ha ha_cap hb)
  intro out h
  obtain ⟨eq, nonneg, capped⟩ := h
  refine ⟨?_, nonneg, capped⟩
  rw [eq]
  apply le_trans ?_ (decayWord_bounds_exp a.val bin.val ha)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have q_lo_nonneg : 0 ≤ 4 * (bin.val : ℝ) := by positivity
  exact mul_le_mul lag_word (pow_le_pow_left₀ q_lo_nonneg bin_floor 2)
    (sq_nonneg _) ((value_nonneg ha).trans lag_word)

end NavierStokes3NormalHeatDecayCapture

/-- info: 'NavierStokes3NormalHeatDecayCapture.bin_decay_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.bin_decay_encloses

/-- info: 'NavierStokes3NormalHeatDecayCapture.series_reciprocal_bounds_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.series_reciprocal_bounds_exp
