import Mhd.Hall.Reversal.Collision
import Mhd.Hall.Reversal.Delayed

/-!
# From signed sharp roots to the two-reading threshold

For any complete listing of the signed roots ordered by rate, the limiting
diagonal loss admits error 0.1 precisely from two bounded complex-linear readings
onward. The proof derives divergence of the rates and locates the threshold
in the ordered list. It does not require an asymptotic counting formula.
-/

namespace Mhd.HallReversal.Collision

open Real Filter Set

noncomputable section

/-- The indexing convention for the diagonal model. Each index represents a
distinct signed eigenvalue, and the two signs use the same positive x. -/
structure OrderedSpectrum where
  x : ℕ → ℝ
  eigenvalue : ℕ → ℝ
  positive : ∀ j, 0 < x j
  trace : ∀ j, cos (2 * x j) * cosh (2 * x j) = 1
  magnitude : ∀ j, |eigenvalue j| = 16 * x j ^ 2
  distinct : Function.Injective eigenvalue
  complete : ∀ y : ℝ, 0 < y → cos (2 * y) * cosh (2 * y) = 1 →
    ∀ μ : ℝ, |μ| = 16 * y ^ 2 → ∃ i, eigenvalue i = μ
  sorted : Monotone (fun i ↦ rate (x i))

theorem unbounded_roots (b : ℝ) :
    ∃ y : ℝ, b < y ∧ 1 < y ∧ cos (2 * y) * cosh (2 * y) = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max b 1)
  have hn' : 1 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hnπ : (n : ℝ) < n * π := by nlinarith [pi_gt_three]
  let f : ℝ → ℝ := fun y ↦ cos (2 * y) * cosh (2 * y)
  have hf : Continuous f := by unfold f; fun_prop
  have ha : 1 < f (n * π) := by
    unfold f
    rw [show 2 * (n * π) = (n : ℝ) * (2 * π) by ring,
      cos_nat_mul_two_pi, one_mul, one_lt_cosh]
    positivity
  have hb : f (n * π + π / 2) < 1 := by
    unfold f
    rw [show 2 * (n * π + π / 2) = (n : ℝ) * (2 * π) + π by ring,
      cos_add_pi, cos_nat_mul_two_pi]
    linarith [cosh_pos ((n : ℝ) * (2 * π) + π)]
  obtain ⟨y, hy, heq⟩ := intermediate_value_Ioo'
    (show (n : ℝ) * π ≤ n * π + π / 2 by linarith [pi_pos])
    hf.continuousOn (show 1 ∈ Ioo _ _ from ⟨hb, ha⟩)
  exact ⟨y, (le_max_left _ _).trans_lt (hn.trans (hnπ.trans hy.1)),
    hn'.trans (hnπ.trans hy.1), heq⟩

theorem rate_ge_sq {y : ℝ} (hy : 1 < y) : y ^ 2 ≤ rate y := by
  have hp : 0 < y := by linarith
  have ht : 1 / 2 < tanh y := by
    have he : 3 < exp (2 * y) := by linarith [add_one_le_exp (2 * y)]
    rw [tanh_formula, lt_div_iff₀ (by positivity)]
    linarith
  have ht' := tanh_pos hp
  have hπ : 1 ≤ π / √3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [pi_gt_three, (sqrt_lt (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)]
  unfold rate
  split
  · unfold evenRate rateFromFlux evenFluxSq
    calc
      _ ≤ 1 * (2 * (4 * y) ^ 2 * (1 / 2) ^ 2) := by nlinarith [sq_nonneg y]
      _ ≤ _ := by gcongr
  · unfold oddRate rateFromFlux oddFluxSq
    calc
      _ ≤ 1 * (2 * (4 * y) ^ 2 / (1 : ℝ) ^ 2) := by nlinarith [sq_nonneg y]
      _ ≤ _ := by gcongr; exact (tanh_lt_one y).le

namespace OrderedSpectrum

variable (s : OrderedSpectrum)

def γ (j : ℕ) : ℝ := rate (s.x j)

theorem root_eq {y μ : ℝ} (hy : 0 < y) (hμ : |μ| = 16 * y ^ 2)
    {i : ℕ} (hi : s.eigenvalue i = μ) : s.x i = y := by
  have h := s.magnitude i
  rw [hi, hμ] at h
  exact (sq_eq_sq₀ (s.positive i).le hy.le).mp (by linarith)

theorem nonneg (j : ℕ) : 0 ≤ s.γ j := by
  have hy : 1 < s.x j := by
    rcases (trace_iff (s.positive j)).mp (s.trace j) with h | h
    · linarith [h.lower, pi_gt_three]
    · linarith [h.lower, pi_gt_three]
  exact (sq_nonneg _).trans (rate_ge_sq hy)

theorem tendsto_rates : Tendsto s.γ atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨y, hb, hy, ht⟩ := unbounded_roots b
  have hp : 0 < y := by linarith
  have habs : |16 * y ^ 2| = 16 * y ^ 2 := abs_of_nonneg (by positivity)
  obtain ⟨i, hi⟩ := s.complete y hp ht _ habs
  have h : b ≤ s.γ i := by
    rw [γ, s.root_eq hp habs hi]
    exact le_trans (by nlinarith) (rate_ge_sq hy)
  filter_upwards [eventually_ge_atTop i] with j hj
  exact h.trans (s.sorted hj)

theorem threshold_iff (n : ℕ) : 0.1 < survival (s.γ n) / 2 ↔ n < 2 := by
  let S := {j : ℕ | 0.1 < survival (s.γ j) / 2}
  have heq : s.eigenvalue '' S = slowModes := by
    ext μ
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨s.x j, s.positive j, s.trace j, s.magnitude j, hj⟩
    · rintro ⟨y, hy, ht, hμ, hslow⟩
      obtain ⟨i, hi⟩ := s.complete y hy ht _ hμ
      refine ⟨i, ?_, hi⟩
      change 0.1 < survival (rate (s.x i)) / 2
      rwa [s.root_eq hy hμ hi]
  have hc : S.ncard = 2 :=
    (s.distinct.injOn.ncard_image (s := S)).symm.trans (heq ▸ slowModes_ncard)
  have hd : ∀ i j : ℕ, i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    exact lt_of_lt_of_le hj (div_le_div_of_nonneg_right
      (survival_strictAnti.antitone (s.sorted hij)) (by norm_num))
  change n ∈ S ↔ n < 2
  constructor
  · intro hn
    have hsub : Iic n ⊆ S := fun i hi ↦ hd i n hi hn
    have h := ncard_le_ncard hsub (finite_of_ncard_pos (by omega))
    rw [hc, ncard_eq_toFinset_card _ (finite_Iic n)] at h
    simpa using h
  · intro hn
    by_contra h
    have hsub : S ⊆ Iio n := fun i hi ↦ lt_of_not_ge fun hni ↦ h (hd n i hni hi)
    have hc' := ncard_le_ncard hsub (finite_Iio n)
    rw [hc, ncard_eq_toFinset_card _ (finite_Iio n)] at hc'
    simp at hc'
    omega

theorem threshold_margin (n : ℕ) :
    (n < 2 → 0.26709 < survival (s.γ n) / 2) ∧
    (2 ≤ n → survival (s.γ n) / 2 < 0.08332) := by
  have h : s.x n = firstEven ↔ n < 2 :=
    (slow_iff (s.positive n) (s.trace n)).symm.trans (s.threshold_iff n)
  constructor
  · intro hn
    rw [γ, h.mpr hn, EvenRoot.rate_eq firstEven_least.1]
    linarith [even_mass_lower]
  · intro hn
    have he := other_mass_upper (s.positive n) (s.trace n) (h.not.mpr (not_lt.mpr hn))
    rw [γ]
    linarith

theorem delayed_weights {T : Type*} (time : T → ℝ) (u : T) (delay : 1 / 1000 ≤ time u) :
    (∀ j, 0 ≤ Delayed.weights time s.γ u j) ∧ Antitone (Delayed.weights time s.γ u) ∧
    ∀ n, 2 ≤ n → Delayed.weights time s.γ u n < 0.16664 := by
  refine ⟨fun _ => (Real.exp_pos _).le, fun _ _ hij =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (s.sorted hij) (by linarith)), ?_⟩
  intro n hn
  have le : Delayed.weights time s.γ u n ≤ survival (s.γ n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right delay (s.nonneg n)]
  linarith [(s.threshold_margin n).2 hn]

variable {T V : Type*} [NormedAddCommGroup V] (v : T → V → ℝ)
  (n : ℕ) {time : T → ℝ} {b : T}
  (hb : time b = 1 / 1000) (hmin : ∀ t, time b ≤ time t)

include hb hmin in
theorem optimum :
    IsLeast (Delayed.budgets n (Delayed.loss v (Delayed.weights time s.γ)))
      (survival (s.γ n) / 2) := by
  have ha := Delayed.exponential_budget v n s.nonneg s.sorted s.tendsto_rates
    (show 0 < time b by rw [hb]; norm_num) hmin
  rwa [hb, mul_right_comm (-2 : ℝ)] at ha

include hb hmin in
theorem risk_iff :
    Delayed.risk n (Delayed.loss v (Delayed.weights time s.γ)) ≤ 0.1 ↔ 2 ≤ n := by
  rw [Delayed.risk, (s.optimum v n hb hmin).csInf_eq, ← not_lt, s.threshold_iff, not_lt]

include hb hmin in
/-- A uniform error of at most 0.01668 in the scalar loss preserves the exact
two-reading threshold, including attainability on the upper side. -/
theorem budget_iff_of_uniform_error {F : T → V → Delayed.Hidden → ℝ}
    (herr : ∀ t z x, Delayed.mass z x ≤ 1 →
      |F t z x - Delayed.loss v (Delayed.weights time s.γ) t z x| ≤ 0.01668) :
    0.1 ∈ Delayed.budgets n F ↔ 2 ≤ n := by
  have hr := s.optimum v n hb hmin
  constructor
  · intro h
    by_contra! hn
    have hlo := hr.2 (Delayed.budget_transfer (fun t z x hm ↦ by
      rw [abs_sub_comm]
      exact herr t z x hm) h)
    linarith [(s.threshold_margin n).1 hn]
  · intro hn
    obtain ⟨A, P, hp⟩ := Delayed.budget_transfer herr hr.1
    refine ⟨A, P, fun t z x hm ↦ (hp t z x hm).trans ?_⟩
    linarith [(s.threshold_margin n).2 hn]

include hb hmin in
theorem budget_iff :
    0.1 ∈ Delayed.budgets n (Delayed.loss v (Delayed.weights time s.γ)) ↔ 2 ≤ n :=
  s.budget_iff_of_uniform_error v n hb hmin (by intros; simp; norm_num)

end OrderedSpectrum

end

end Mhd.HallReversal.Collision
