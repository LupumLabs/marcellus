import Mhd.Hall.Reversal.CollisionRoots
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp

/-!
# Two-mode collision and the signed rate count

We certify coarse analytic enclosures sufficient for the strict comparisons.
The definitions use the normalized squared interface fluxes and the limiting
mass law of H1 at g = 1, ℓ = 1 / √3 and τ = 1 / 1000. Their numerical
consequences are proved from the sharp root equations. Applying them to
finite-period solutions additionally requires convergence to that law.
-/

namespace Mhd.HallReversal.Collision

open Real Set Filter Topology

noncomputable section

/-- Squared flux at either interface, with k = 4x and unit mass. -/
def evenFluxSq (x : ℝ) := 2 * (4 * x) ^ 2 * tanh x ^ 2

def oddFluxSq (x : ℝ) := 2 * (4 * x) ^ 2 / tanh x ^ 2

/-- Two equal interface powers with coefficient πℓ/2 each. -/
def rateFromFlux (jSq : ℝ) := π / √3 * jSq

def evenRate (x : ℝ) := rateFromFlux (evenFluxSq x)
def oddRate (x : ℝ) := rateFromFlux (oddFluxSq x)

/-- H1 predicts squared mass, hence twice the amplitude decay exponent. -/
def survival (γ : ℝ) := exp (-2 * γ * (1 / 1000))

theorem tanh_formula (x : ℝ) :
    tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1) := by
  rw [tanh_eq, two_mul, exp_add, exp_neg]
  have hp := exp_pos x
  field_simp

private theorem tanh_bound {x b : ℝ} (hb : exp (2 * x) < b) :
    tanh x < (b - 1) / (b + 1) := by
  have hp := exp_pos (2 * x)
  rw [tanh_formula, div_lt_div_iff₀ (by positivity) (by linarith)]
  linarith

private theorem even_tanh : tanh firstEven < 113 / 115 := by
  have he : exp (2 * firstEven) < 114 := by
    calc
      _ < exp (4 * 1 + 0.731) := exp_lt_exp.mpr (by linarith [firstEven_bounds.2])
      _ = exp 1 ^ 4 * exp 0.731 := by rw [exp_add, ← exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 4 * 2.08 := by
        gcongr
        · exact exp_one_lt_d9
        · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)) ?_
          norm_num [Finset.sum_range_succ, Nat.factorial]
      _ < _ := by norm_num
  convert tanh_bound he using 1
  norm_num

private theorem odd_tanh : tanh firstOdd < 2999 / 3001 := by
  have he : exp (2 * firstOdd) < 3000 := by
    calc
      _ < exp (8 * 1) := exp_lt_exp.mpr (by linarith [firstOdd_bounds.2])
      _ = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 8 := by gcongr; exact exp_one_lt_d9
      _ < _ := by norm_num
  convert tanh_bound he using 1
  norm_num

private theorem sqrt_lower : (1.73205 : ℝ) < √3 :=
  (lt_sqrt (by norm_num)).mpr (by norm_num)

private theorem sqrt_upper : √3 < (1.732051 : ℝ) :=
  (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem even_rate_upper : evenRate firstEven < 313.5 := by
  have hx : 0 < firstEven := firstEven_least.1.1
  have ht := tanh_pos hx
  unfold evenRate rateFromFlux evenFluxSq
  calc
    _ < (3.1416 : ℝ) / 1.73205 * (2 * (4 * 2.3652) ^ 2 * (113 / 115) ^ 2) := by
      gcongr
      · exact pi_lt_d4
      · exact sqrt_lower.le
      · exact firstEven_bounds.2
      · exact even_tanh
    _ < _ := by norm_num

theorem odd_rate_lower : 896 < oddRate firstOdd := by
  have hx : 0 < firstOdd := firstOdd_least.1.1
  have ht := tanh_pos hx
  unfold oddRate rateFromFlux oddFluxSq
  calc
    _ < (3.14159 : ℝ) / 1.732051 * (2 * (4 * 3.92648) ^ 2 / (2999 / 3001) ^ 2) := by norm_num
    _ < _ := by
      gcongr
      · linarith [pi_gt_d6]
      · exact sqrt_upper.le
      · exact firstOdd_bounds.1
      · exact odd_tanh.le

theorem survival_strictAnti : StrictAnti survival := by
  intro x y h
  exact exp_lt_exp.mpr (by linarith)

theorem even_mass_lower : 0.53418 < survival (evenRate firstEven) := by
  refine lt_trans ?_ (survival_strictAnti even_rate_upper)
  have he : exp 0.627 < 1.872 := by
    refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [survival, show (-2 * 313.5 * (1 / 1000) : ℝ) = -0.627 by norm_num,
    exp_neg, ← one_div, lt_div_iff₀ (exp_pos _)]
  linarith

private theorem survival_896 : survival 896 < 0.16664 := by
  rw [survival, show (-2 * 896 * (1 / 1000) : ℝ) = 2 * (-1) + 0.208 by norm_num,
    exp_add, show exp (2 * (-1)) = exp (-1) ^ 2 by rw [← exp_nat_mul]; norm_num]
  calc
    _ < (0.3678794412 : ℝ) ^ 2 * 1.2313 := by
      gcongr
      · exact exp_neg_one_lt_d9
      · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)) ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
    _ < _ := by norm_num

theorem odd_mass_upper : survival (oddRate firstOdd) < 0.16664 :=
  (survival_strictAnti odd_rate_lower).trans survival_896

theorem mass_gap :
    0.36754 < survival (evenRate firstEven) - survival (oddRate firstOdd) := by
  linarith [even_mass_lower, odd_mass_upper]

theorem half_gap :
    0.18377 < (survival (evenRate firstEven) - survival (oddRate firstOdd)) / 2 := by
  linarith [mass_gap]

private theorem common_prediction (a b p : ℝ) :
    (a - b) / 2 ≤ max |(1 - a) - p| |(1 - b) - p| := by
  have ha := (neg_le_abs ((1 - a) - p)).trans (le_max_left _ |(1 - b) - p|)
  have hb := (le_abs_self ((1 - b) - p)).trans (le_max_right |(1 - a) - p| _)
  linarith

/-- A single loss prediction on the common unit-mass record incurs this worst-case error. -/
theorem limiting_loss_risk (p : ℝ) :
    0.18377 < max |(1 - survival (evenRate firstEven)) - p|
      |(1 - survival (oddRate firstOdd)) - p| :=
  half_gap.trans_le (common_prediction _ _ p)

/-- Under H1 for the two fixed preparations the strict bounds transfer to
finite resolutions. The predictor may change with resolution and need not
be continuous in the recorded data. -/
theorem eventually_collision {ι D : Type*} {l : Filter ι}
    {me mo : ι → ℝ} (he : Tendsto me l (𝓝 (survival (evenRate firstEven))))
    (ho : Tendsto mo l (𝓝 (survival (oddRate firstOdd))))
    (de do' : ι → D) (hd : ∀ i, de i = do' i) :
    ∀ᶠ i in l, 0.36754 < me i - mo i ∧
      ∀ p : D → ℝ, 0.18377 < max |(1 - me i) - p (de i)| |(1 - mo i) - p (do' i)| := by
  filter_upwards [(he.sub ho).eventually_const_lt mass_gap] with i hi
  change 0.36754 < me i - mo i at hi
  refine ⟨hi, fun p ↦ ?_⟩
  rw [hd i]
  exact lt_of_lt_of_le (by linarith) (common_prediction (me i) (mo i) (p (do' i)))

private theorem later_rate_lower {x : ℝ} (hx : 3 * π / 2 ≤ x) :
    896 < evenRate x ∧ 896 < oddRate x := by
  have hx' : 4.71 < x := by linarith [pi_gt_d2]
  have hpos : 0 < x := by linarith
  have ht : 0.9 < tanh x := by
    have he : 19 < exp (2 * x) := by
      calc
        _ < (2.7182818283 : ℝ) ^ 3 := by norm_num
        _ < exp 1 ^ 3 := by gcongr; exact exp_one_gt_d9
        _ = exp (3 * 1) := by rw [← exp_nat_mul]; norm_num
        _ < _ := exp_lt_exp.mpr (by linarith)
    rw [tanh_formula, lt_div_iff₀ (by positivity)]
    linarith
  have ht' := tanh_pos hpos
  have heven : 896 < evenRate x := by
    unfold evenRate rateFromFlux evenFluxSq
    calc
      _ < (3.14 : ℝ) / 1.732051 * (2 * (4 * 4.71) ^ 2 * 0.9 ^ 2) := by norm_num
      _ < _ := by
        gcongr
        · exact pi_gt_d2
        · exact sqrt_upper.le
  refine ⟨heven, heven.trans_le ?_⟩
  unfold evenRate oddRate rateFromFlux evenFluxSq oddFluxSq
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have ht2 : tanh x ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ht'.le (tanh_lt_one x).le 2
  exact (mul_le_of_le_one_right (by positivity) ht2).trans
    (mul_le_of_le_one_right (by positivity) ht2)

/-- The parity test is used only at positive sharp roots. -/
def rate (x : ℝ) : ℝ := if tan x = -tanh x then evenRate x else oddRate x

theorem EvenRoot.rate_eq {x : ℝ} (h : EvenRoot x) : rate x = evenRate x :=
  if_pos h.2

theorem OddRoot.rate_eq {x : ℝ} (h : OddRoot x) : rate x = oddRate x :=
  if_neg (by linarith [h.2, tanh_pos h.1])

/-- Every other positive root obeys the same strict upper estimate as the first odd root. -/
theorem other_mass_upper {x : ℝ} (hx : 0 < x) (ht : cos (2 * x) * cosh (2 * x) = 1)
    (hne : x ≠ firstEven) : survival (rate x) < 0.16664 := by
  by_cases hsmall : x ≤ 3 * π / 2
  · rcases (trace_iff hx).mp ht with he | ho
    · exact (hne (he.unique_below firstEven_least.1 hsmall
        (by linarith [firstEven_bounds.2, pi_gt_three]))).elim
    · have heq := ho.unique_below firstOdd_least.1 (by linarith [pi_pos])
        (by linarith [firstOdd_bounds.2, pi_gt_three])
      rw [ho.rate_eq, heq]
      exact odd_mass_upper
  · have hr := later_rate_lower (not_le.mp hsmall).le
    have hlarge : 896 < rate x := by
      unfold rate
      split
      · exact hr.1
      · exact hr.2
    exact (survival_strictAnti hlarge).trans survival_896

/-- No unexamined higher characteristic root can meet the strict threshold. -/
theorem slow_iff {x : ℝ} (hx : 0 < x) (ht : cos (2 * x) * cosh (2 * x) = 1) :
    0.1 < survival (rate x) / 2 ↔ x = firstEven := by
  constructor
  · intro h
    by_contra hne
    linarith [other_mass_upper hx ht hne]
  · rintro rfl
    rw [EvenRoot.rate_eq firstEven_least.1]
    linarith [even_mass_lower]

/-- Signed sharp eigenvalues selected by the limiting half-survival test. -/
def slowModes : Set ℝ :=
  {μ | ∃ x : ℝ, 0 < x ∧ cos (2 * x) * cosh (2 * x) = 1 ∧
    |μ| = 16 * x ^ 2 ∧ 0.1 < survival (rate x) / 2}

theorem slowModes_eq :
    slowModes = {16 * firstEven ^ 2, -(16 * firstEven ^ 2)} := by
  have hev : EvenRoot firstEven := firstEven_least.1
  have ht := (trace_iff hev.1).mpr (Or.inl hev)
  ext μ
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, ht', heq, hslow⟩
    rw [(slow_iff hx ht').mp hslow] at heq
    rcases le_total 0 μ with h | h
    · exact Or.inl ((abs_of_nonneg h).symm.trans heq)
    · rw [abs_of_nonpos h] at heq
      exact Or.inr (neg_eq_iff_eq_neg.mp heq)
  · intro h
    refine ⟨firstEven, hev.1, ht, ?_, (slow_iff hev.1 ht).mpr rfl⟩
    rcases h with rfl | rfl
    · exact abs_of_nonneg (by positivity)
    · rw [abs_neg, abs_of_nonneg (by positivity)]

/-- Both signs of the first even eigenvalue count at tolerance 0.1. -/
theorem slowModes_ncard : slowModes.ncard = 2 := by
  rw [slowModes_eq]
  have hx : 0 < firstEven := firstEven_least.1.1
  exact ncard_pair (by nlinarith)

end

end Mhd.HallReversal.Collision
