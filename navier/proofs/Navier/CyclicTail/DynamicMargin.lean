import Navier.CyclicTail.StrongInverse
import Navier.CyclicTail.WeightedTest
import Mathlib.Analysis.Normed.Operator.Banach

/-! One-step amplification for the bounded relaxation x' = -H₂₀ x.
This is preconditioned time. The physical generator has a different mass matrix. -/

namespace Navier.CyclicTail.Lattice.DynamicMargin

open scoped InnerProductSpace
open ContinuousLinearMap StrongTest

set_option autoImplicit false
noncomputable section

variable {S : Lattice →L[ℝ] Lattice} {p q t : ℝ}

local notation "A" => atAmplitude 20

/-- For a step of length p + q, p is the implicit weight and q the explicit weight. -/
def pencil (p : ℝ) : Lattice →L[ℝ] Lattice := ContinuousLinearMap.id ℝ Lattice + p • A

def step (p q : ℝ) : Lattice →L[ℝ] Lattice := pencil (-q) * Ring.inverse (pencil p)

theorem pencil_unit (h : Record S) (hp : 0 ≤ p) : IsUnit (pencil p) := by
  have hp' : 0 < 1 + p := by positivity
  obtain ⟨U, hu, _⟩ := h.inverse (a := 20 * p / (1 + p))
    ⟨by positivity, (div_le_iff₀ hp').mpr (by linarith)⟩
  have eq : pencil p = (1 + p) • U.toContinuousLinearMap := by
    rw [hu]
    ext x : 1
    simp only [pencil, atAmplitude, add_apply, id_apply, smul_apply,
      smul_add, smul_smul]
    rw [show (1 + p) * (20 * p / (1 + p) / 6) = p * (20 / 6) by field_simp]
    module
  rw [eq, isUnit_iff_bijective]
  exact (LinearEquiv.smulOfNeZero ℝ Lattice (1 + p) hp'.ne').bijective.comp U.bijective

theorem step_apply (h : Record S) (hp : 0 ≤ p) (q : ℝ) (x : Lattice) :
    step p q (pencil p x) = pencil (-q) x := by
  change (pencil (-q) * (Ring.inverse (pencil p) * pencil p)) x = _
  rw [Ring.inverse_mul_cancel _ (pencil_unit h hp), mul_one]

/-- Exact balance in the stage variable x. -/
theorem balance (p q : ℝ) (x : Lattice) :
    ‖pencil p x‖ ^ 2 - ‖pencil (-q) x‖ ^ 2 =
      (p + q) * (2 * ⟪A x, x⟫_ℝ + (p - q) * ‖A x‖ ^ 2) := by
  simp only [pencil, add_apply, id_apply, smul_apply, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, real_inner_comm x (A x)]
  ring

/-- Twice the adverse numerical abscissa of the inverse, parametrized by y = H₂₀ x. -/
def threshold : ℝ := sSup (Set.range fun x : Lattice => -2 * ⟪A x, x⟫_ℝ / ‖A x‖ ^ 2)

private theorem adverse (x : Lattice) :
    -2 * ⟪A x, x⟫_ℝ ≤ 7698 / 100000 * ‖x‖ ^ 2 := by
  have b := five_perturbed_floor 1 20 0 x
  rw [norm_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 20), perturbed, one_smul,
    add_zero] at b
  unfold atAmplitude
  linarith only [b]

private theorem bounded (h : Record S) :
    BddAbove (Set.range fun x : Lattice => -2 * ⟪A x, x⟫_ℝ / ‖A x‖ ^ 2) := by
  refine ⟨3, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : ‖A x‖ = 0
  · simp [hx]
  rw [div_le_iff₀ (sq_pos_of_ne_zero hx)]
  linarith only [adverse x, pow_le_pow_left₀ (by positivity) (h.endpoint x) 2,
    sq_nonneg ‖x‖]

theorem threshold_pos (h : Record S) : 0 < threshold := by
  have hw : A Rayleigh.witness ≠ 0 := fun e => by
    have n := negative_energy_twenty
    rw [e, inner_zero_left] at n
    exact lt_irrefl _ n
  refine lt_csSup_of_lt (bounded h) (Set.mem_range_self Rayleigh.witness) ?_
  exact div_pos (mul_pos_of_neg_of_neg (by norm_num) negative_energy_twenty)
    (pow_pos (norm_pos_iff.mpr hw) _)

theorem threshold_le_iff (h : Record S) :
    threshold ≤ t ↔ ∀ x : Lattice, -2 * ⟪A x, x⟫_ℝ ≤ t * ‖A x‖ ^ 2 := by
  unfold threshold
  rw [csSup_le_iff (bounded h) (Set.range_nonempty _), Set.forall_mem_range]
  constructor
  · intro b x
    by_cases hx : ‖A x‖ = 0
    · rw [norm_eq_zero.mp hx, inner_zero_left, norm_zero]
      norm_num
    exact (div_le_iff₀ (sq_pos_of_ne_zero hx)).mp (b x)
  · intro b x
    by_cases hx : ‖A x‖ = 0
    · have ht : 0 < t := by
        have := b Rayleigh.witness
        by_contra! ht
        linarith only [this, negative_energy_twenty,
          mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg ‖A Rayleigh.witness‖)]
      simpa [hx] using ht.le
    exact (div_le_iff₀ (sq_pos_of_ne_zero hx)).mpr (b x)

/-- The best inverse energy floor is exactly minus half the transition. -/
theorem inverse_floor_iff (h : Record S) {U : Lattice ≃L[ℝ] Lattice}
    (hu : U.toContinuousLinearMap = A) :
    (∀ y, t * ‖y‖ ^ 2 ≤ ⟪U.symm y, y⟫_ℝ) ↔ t ≤ -threshold / 2 := by
  rw [show t ≤ -threshold / 2 ↔ threshold ≤ -2 * t by constructor <;> intro e <;> linarith,
    threshold_le_iff h, ← hu]
  constructor
  · intro b x
    have e := b (U x)
    rw [U.symm_apply_apply, real_inner_comm] at e
    change -2 * ⟪U x, x⟫_ℝ ≤ -2 * t * ‖U x‖ ^ 2
    linarith only [e]
  · intro b y
    obtain ⟨x, rfl⟩ := U.surjective y
    rw [U.symm_apply_apply, real_inner_comm]
    have e : -2 * ⟪U x, x⟫_ℝ ≤ -2 * t * ‖U x‖ ^ 2 := b x
    linarith only [e]

theorem threshold_upper (h : Record S) :
    threshold ≤ 1280385 / 1000000 := by
  apply (threshold_le_iff h).mpr
  intro x
  linarith only [adverse x, pow_le_pow_left₀ (by positivity) (h.weighted_endpoint x) 2, sq_nonneg ‖x‖]

theorem step_nonexpansive_iff (h : Record S) (hp : 0 ≤ p) (ht : 0 < p + q) :
    ‖step p q‖ ≤ 1 ↔ threshold ≤ p - q := by
  rw [threshold_le_iff h, opNorm_le_iff zero_le_one]
  constructor
  · intro b x
    have c := b (pencil p x)
    rw [step_apply h hp, one_mul] at c
    have n := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) c 2)
    rw [balance] at n
    linarith only [nonneg_of_mul_nonneg_right n ht]
  · intro b y
    obtain ⟨x, rfl⟩ := (isUnit_iff_bijective.mp (pencil_unit h hp)).surjective y
    rw [step_apply h hp, one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← sub_nonneg, balance]
    exact mul_nonneg ht.le (by linarith only [b x])

private theorem stage (h : Record S) (hp : 0 ≤ p) (x : Lattice) :
    ‖pencil p x‖ ≤ (6 + p) * ‖A x‖ := by
  change ‖x + p • A x‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hp]
  linarith only [h.endpoint x, norm_nonneg x]

theorem step_strict_iff (h : Record S) (hp : 0 ≤ p) (ht : 0 < p + q) :
    ‖step p q‖ < 1 ↔ threshold < p - q := by
  constructor
  · intro b
    have hc : Continuous fun r => ‖step p r‖ := by unfold step pencil; fun_prop
    obtain ⟨ε, he, hε⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) q b
    have b' : ‖step p (q + ε / 2)‖ < 1 := hε (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith only [he])
    linarith only [he, (step_nonexpansive_iff h hp (q := q + ε / 2)
      (by linarith only [ht, he])).mp b'.le]
  · intro b
    have d : 0 < (p + q) * (p - q - threshold) := mul_pos ht (sub_pos.mpr b)
    have u : 0 < (6 + p) ^ 2 := by positivity
    refine lt_of_le_of_lt (b := Real.sqrt (1 - (p + q) * (p - q - threshold) / (6 + p) ^ 2))
      (opNorm_le_of_unit_norm (by positivity) ?_) ((Real.sqrt_lt' zero_lt_one).mpr
        (by rw [one_pow]; exact sub_lt_self _ (div_pos d u)))
    intro y hy
    obtain ⟨x, rfl⟩ := (isUnit_iff_bijective.mp (pencil_unit h hp)).surjective y
    rw [step_apply h hp]
    have s := pow_le_pow_left₀ (norm_nonneg _) (stage h hp x) 2
    rw [hy, one_pow, mul_pow] at s
    have m : (p + q) * (p - q - threshold) / (6 + p) ^ 2 ≤
        (p + q) * (p - q - threshold) * ‖A x‖ ^ 2 := by
      rw [div_le_iff₀ u]
      linarith only [mul_le_mul_of_nonneg_left s d.le]
    apply Real.le_sqrt_of_sq_le
    have e := balance p q x
    rw [hy, one_pow] at e
    linarith only [e, m, mul_le_mul_of_nonneg_left ((threshold_le_iff h).mp le_rfl x) ht.le]

theorem step_border_iff (h : Record S) (hp : 0 ≤ p) (ht : 0 < p + q) :
    ‖step p q‖ = 1 ↔ threshold = p - q := by
  rw [le_antisymm_iff, le_antisymm_iff (a := threshold), ← not_lt (a := ‖step p q‖),
    ← not_lt (a := threshold), step_nonexpansive_iff h hp ht, step_strict_iff h hp ht]

/-- Every positive midpoint step amplifies some input even though its solve is unique. -/
theorem midpoint_gain (h : Record S) (ht : 0 < t) : 1 < ‖step t t‖ := by
  rw [← not_le, step_nonexpansive_iff h ht.le (by positivity), sub_self]
  exact not_le.mpr (threshold_pos h)

/-- No approach to a maximizing singular vector is needed. -/
theorem midpoint_witness (h : Record S) (ht : 0 < t) :
    ‖pencil t Rayleigh.witness‖ < ‖step t t (pencil t Rayleigh.witness)‖ := by
  rw [step_apply h ht.le]
  have b := balance t t Rayleigh.witness
  rw [sub_self, zero_mul, add_zero] at b
  by_contra! bad
  linarith only [b, pow_le_pow_left₀ (norm_nonneg _) bad 2,
    mul_neg_of_pos_of_neg ht negative_energy_twenty]

/-- The tail starts at radius three. Keep the input denominator on both terms. -/
theorem block_cap (k : Wave) (j : Fin 3) (s : Bool) (v : Vec) :
    ‖block k j s v‖ ≤ 4 / 3 * ‖v‖ := by
  let l := neighbor k j s
  dsimp only [block]
  split
  · rename_i h
    have h₉ : (9 : ℝ) ≤ weight l := by exact_mod_cast tail_weight h.2
    have hw : 0 < (weight l : ℝ) := by linarith only [h₉]
    have h₁ : |(k (j + 1) : ℝ)| ^ 2 ≤ (weight l : ℝ) := by
      have e : l (j + 1) = k (j + 1) :=
        if_neg ((by decide : ∀ i : Fin 3, i + 1 ≠ i) j)
      rw [sq_abs, ← e]
      exact_mod_cast component_le_weight l (j + 1)
    have hb : 3 * (|(k (j + 1) : ℝ)| + 1) ≤ 4 / 3 * (weight l : ℝ) := by
      linarith only [h₉, h₁, sq_nonneg (|(k (j + 1) : ℝ)| - 3)]
    have hs : |(sign s : ℝ)| = 1 := by cases s <;> simp [sign]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 3 / weight l by positivity)]
    calc
      _ ≤ 3 / (weight l : ℝ) * ((|(k (j + 1) : ℝ)| + 1) * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left
          ((norm_project_le _ _).trans ((norm_add_le _ _).trans ?_)) (by positivity)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
          PiLp.norm_single, norm_one, mul_one, add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_project_le _ _) (abs_nonneg _))
          ((PiLp.norm_apply_le _ _).trans (norm_project_le _ _))
      _ ≤ _ := by
        rw [← mul_assoc, div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mpr hb) (norm_nonneg _)
  · rw [norm_zero]
    positivity

theorem drift_cap : ‖drift‖ ≤ 8 := by
  rw [drift, operator, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (8 / 3 : ℝ)) ?_) (by norm_num)
  intro j _
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (4 / 3 : ℝ)) ?_) (by norm_num)
  intro s _
  refine opNorm_le_bound _ (by norm_num) fun x => ?_
  have mass : HasSum (fun k => ‖x (neighbor k j s)‖ ^ 2) (‖x‖ ^ 2) := by
    let e : Wave ≃ Wave :=
      { toFun := fun k => neighbor k j s
        invFun := fun k => neighbor k j (!s)
        left_inv := fun k => neighbor_reverse k j s
        right_inv := fun k => by simpa using neighbor_reverse k j (!s) }
    exact e.hasSum_iff.mpr (realization.parseval x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le ?_ (realization.parseval _) (mass.mul_left ((4 / 3 : ℝ) ^ 2))
  intro k
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (block_cap k j s _) 2

theorem threshold_lower (h : Record S) : 1 / 10000 < threshold := by
  have cap (x : Lattice) : ‖A x‖ ≤ 83 / 3 * ‖x‖ := by
    change ‖x + (20 / 6 : ℝ) • drift x‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 20 / 6)]
    linarith only [drift.le_opNorm x, mul_le_mul_of_nonneg_right drift_cap (norm_nonneg x)]
  by_contra! ht
  have e := (threshold_le_iff h).mp ht Rayleigh.witness
  have n := pow_le_pow_left₀ (norm_nonneg _) (cap Rayleigh.witness) 2
  rw [mul_pow, Rayleigh.mass] at n
  have a : ⟪A Rayleigh.witness, Rayleigh.witness⟫_ℝ = -104239963674 := by
    simp only [atAmplitude, drift, add_apply, id_apply, smul_apply, sub_apply,
      inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      Rayleigh.mass, Rayleigh.pairing]
    norm_num
  linarith only [e, n, a]

/-- The transition includes equality, without assuming the norm is attained. -/
theorem theta_transition (h : Record S) (ht : 0 < t) {θ : ℝ} (hθ : 0 ≤ θ) :
    let G := step (θ * t) ((1 - θ) * t)
    let d := (2 * θ - 1) * t
    (1 < ‖G‖ ↔ d < threshold) ∧
    (‖G‖ = 1 ↔ d = threshold) ∧
    (‖G‖ < 1 ↔ threshold < d) := by
  have hp := mul_nonneg hθ ht.le
  have hs : 0 < θ * t + (1 - θ) * t := by linarith only [ht]
  dsimp only
  rw [show (2 * θ - 1) * t = θ * t - (1 - θ) * t by ring, ← not_le,
    step_nonexpansive_iff h hp hs, not_le, step_border_iff h hp hs, step_strict_iff h hp hs]
  exact ⟨Iff.rfl, eq_comm, Iff.rfl⟩

/-- Backward Euler amplifies at small steps and damps at large ones. -/
theorem backward_euler (h : Record S) (ht : 0 < t) :
    (t ≤ 1 / 10000 → 1 < ‖step t 0‖) ∧
    (1280385 / 1000000 < t → ‖step t 0‖ < 1) := by
  have b := theta_transition h ht (θ := 1) zero_le_one
  norm_num at b
  exact ⟨fun a => b.1.mpr (a.trans_lt (threshold_lower h)),
    fun a => b.2.2.mpr ((threshold_upper h).trans_lt a)⟩

end
end Navier.CyclicTail.Lattice.DynamicMargin

/-- info: 'Navier.CyclicTail.Lattice.DynamicMargin.pencil_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DynamicMargin.pencil_unit

/-- info: 'Navier.CyclicTail.Lattice.DynamicMargin.inverse_floor_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DynamicMargin.inverse_floor_iff

/-- info: 'Navier.CyclicTail.Lattice.DynamicMargin.theta_transition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DynamicMargin.theta_transition

/-- info: 'Navier.CyclicTail.Lattice.DynamicMargin.midpoint_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DynamicMargin.midpoint_witness

/-- info: 'Navier.CyclicTail.Lattice.DynamicMargin.backward_euler' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DynamicMargin.backward_euler
