import Max.Remeshing.RemeshingCutoffInterpolation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary cutoff energy decay

An admissible nodal test recovers the harmonic gradient on the plateau.
Only transition cells can pay for that energy in the orthogonality equation.
The gradients are measured after applying the square root of the cell tensor.
-/

namespace Max.RemeshingBoundaryCutoff

open scoped BigOperators InnerProductSpace
open RemeshingCutoffInterpolation (triangleMeanSquare weighted_nodal_product_gradient_sq_le)

set_option autoImplicit false

variable {Cell E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The original cell energy of constant material-weighted gradients. -/
noncomputable def cellEnergy (cells : Finset Cell) (area : Cell → ℝ) (h : Cell → E) : ℝ :=
  ∑ c ∈ cells, area c * ‖h c‖ ^ 2

omit [InnerProductSpace ℝ E] in
private theorem cellEnergy_nonneg (cells : Finset Cell) {area : Cell → ℝ}
    (area_nonneg : ∀ c, 0 ≤ area c) (h : Cell → E) :
    0 ≤ cellEnergy cells area h :=
  Finset.sum_nonneg fun c _ => mul_nonneg (area_nonneg c) (sq_nonneg _)

/-- The squared pairing of two constant fields over a union of cells. -/
theorem cell_pairing_sq_le (cells : Finset Cell) {area : Cell → ℝ}
    (area_nonneg : ∀ c, 0 ≤ area c) (h test : Cell → E) :
    (∑ c ∈ cells, area c * ⟪h c, test c⟫_ℝ) ^ 2 ≤
      cellEnergy cells area h * cellEnergy cells area test := by
  have sqroot (c : Cell) : (√(area c)) ^ 2 = area c := Real.sq_sqrt (area_nonneg c)
  have bound := Finset.sum_mul_sq_le_sq_mul_sq cells
    (fun c => √(area c) * ‖h c‖) (fun c => √(area c) * ‖test c‖)
  simp only [mul_pow, sqroot] at bound
  apply le_trans _ bound
  rw [← sq_abs (∑ c ∈ cells, area c * ⟪h c, test c⟫_ℝ)]
  apply (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul, abs_of_nonneg (area_nonneg c), mul_mul_mul_comm,
    Real.mul_self_sqrt (area_nonneg c)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (area_nonneg c)

/-- The plateau energy is paid by the pairing on the transition cells. The inner
region may cut cells, provided the plateau covers it and the transition misses it. -/
theorem inner_energy_sq_le_of_cutoff [Fintype Cell] {plateau transition : Finset Cell}
    {area : Cell → ℝ} (area_nonneg : ∀ c, 0 ≤ area c) (h test : Cell → E)
    (disjoint : Disjoint plateau transition)
    (on_plateau : ∀ c ∈ plateau, test c = h c)
    (outside : ∀ c ∉ plateau, c ∉ transition → test c = 0)
    (orthogonal : (∑ c, area c * ⟪h c, test c⟫_ℝ) = 0)
    {inner outer cost : ℝ} (inner_nonneg : 0 ≤ inner)
    (inner_le_plateau : inner ≤ cellEnergy plateau area h)
    (transition_le_shell : cellEnergy transition area h ≤ outer - inner)
    (test_le_outer : cellEnergy transition area test ≤ cost * outer) :
    inner ^ 2 ≤ cost * ((outer - inner) * outer) := by
  classical
  have support : (∑ c ∈ plateau ∪ transition, area c * ⟪h c, test c⟫_ℝ) = 0 := by
    rw [← orthogonal]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c _ hc
    simp [outside c (fun hp => hc (Finset.mem_union_left _ hp))
      (fun ht => hc (Finset.mem_union_right _ ht))]
  rw [Finset.sum_union disjoint] at support
  have plateau_pairing :
      (∑ c ∈ plateau, area c * ⟪h c, test c⟫_ℝ) = cellEnergy plateau area h := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [on_plateau c hc, real_inner_self_eq_norm_sq]
  rw [plateau_pairing] at support
  have plateau_eq :
      cellEnergy plateau area h = -(∑ c ∈ transition, area c * ⟪h c, test c⟫_ℝ) :=
    eq_neg_of_add_eq_zero_left support
  calc
    inner ^ 2 ≤ (cellEnergy plateau area h) ^ 2 :=
      (sq_le_sq₀ inner_nonneg (cellEnergy_nonneg _ area_nonneg _)).mpr inner_le_plateau
    _ = (∑ c ∈ transition, area c * ⟪h c, test c⟫_ℝ) ^ 2 := by rw [plateau_eq, neg_sq]
    _ ≤ cellEnergy transition area h * cellEnergy transition area test :=
      cell_pairing_sq_le transition area_nonneg h test
    _ ≤ (outer - inner) * (cost * outer) :=
      mul_le_mul transition_le_shell test_le_outer (cellEnergy_nonneg _ area_nonneg _)
        ((cellEnergy_nonneg _ area_nonneg _).trans transition_le_shell)
    _ = cost * ((outer - inner) * outer) := by ring

/-- A rational bound for the contraction from the squared cutoff inequality. -/
noncomputable def contractionFactor (cost : ℝ) : ℝ := (cost + 1) / (cost + 2)

theorem contractionFactor_pos {cost : ℝ} (nonneg : 0 ≤ cost) :
    0 < contractionFactor cost := by
  unfold contractionFactor
  positivity

theorem contractionFactor_lt_one {cost : ℝ} (nonneg : 0 ≤ cost) :
    contractionFactor cost < 1 := by
  have denom : 0 < cost + 2 := by positivity
  exact (div_lt_one denom).mpr (by linarith)

/-- Squaring the annular estimate gives a strict geometric contraction. -/
theorem inner_energy_le_of_sq_le {inner outer cost : ℝ} (inner_nonneg : 0 ≤ inner)
    (nested : inner ≤ outer) (cost_nonneg : 0 ≤ cost)
    (bound : inner ^ 2 ≤ cost * ((outer - inner) * outer)) :
    inner ≤ contractionFactor cost * outer := by
  have outer_nonneg := inner_nonneg.trans nested
  rcases outer_nonneg.eq_or_lt with zero | pos
  · simpa [← zero] using nested
  have scaled : outer * ((cost + 2) * inner) ≤ outer * ((cost + 1) * outer) := by
    nlinarith only [bound, sq_nonneg (outer - inner)]
  have denom : 0 < cost + 2 := by positivity
  rw [contractionFactor, div_mul_eq_mul_div]
  exact (le_div_iff₀ denom).mpr (by
    rw [mul_comm inner]
    exact (mul_le_mul_iff_right₀ pos).mp scaled)

/-- The gradient of the affine interpolant of the nodal product. -/
noncomputable def cutoffGradient (g : Fin 3 → E) (u χ : Fin 3 → ℝ) : E :=
  ∑ i, (χ i * u i) • g i

/-- The patch Poincaré bound is taken over the outer region, with the transition
cells wholly inside that region. The radius factors cancel in the test energy. -/
theorem inner_energy_le_of_nodal_cutoff [Fintype Cell] {plateau transition : Finset Cell}
    {area : Cell → ℝ} (area_nonneg : ∀ c, 0 ≤ area c) (h : Cell → E)
    (g : Cell → Fin 3 → E) (u χ : Cell → Fin 3 → ℝ)
    (disjoint : Disjoint plateau transition)
    (potential : ∀ c, c ∈ plateau ∨ c ∈ transition → (∑ i, u c i • g c i) = h c)
    (on_plateau : ∀ c ∈ plateau, ∀ i, χ c i = 1)
    (outside : ∀ c ∉ plateau, c ∉ transition → ∀ i, χ c i = 0)
    (orthogonal : (∑ c, area c * ⟪h c, cutoffGradient (g c) (u c) (χ c)⟫_ℝ) = 0)
    {r osc poincare inner outer : ℝ} (radius_pos : 0 < r)
    (osc_nonneg : 0 ≤ osc) (poincare_nonneg : 0 ≤ poincare)
    (anchor : ∀ c ∈ transition, |χ c 0| ≤ 1)
    (oscillation : ∀ c ∈ transition, ∀ i, |χ c i - χ c 0| * ‖g c i‖ ≤ osc / r)
    (inner_nonneg : 0 ≤ inner) (inner_le_plateau : inner ≤ cellEnergy plateau area h)
    (transition_le_shell : cellEnergy transition area h ≤ outer - inner)
    (mean_square_le : (∑ c ∈ transition, area c * triangleMeanSquare (u c)) ≤
      poincare * r ^ 2 * outer) :
    inner ≤ contractionFactor (2 + 72 * osc ^ 2 * poincare) * outer := by
  classical
  let test (c : Cell) := cutoffGradient (g c) (u c) (χ c)
  have shell_nonneg := (cellEnergy_nonneg transition area_nonneg h).trans transition_le_shell
  have test_bound :
      cellEnergy transition area test ≤ 2 * cellEnergy transition area h +
        72 * (osc / r) ^ 2 * ∑ c ∈ transition, area c * triangleMeanSquare (u c) := by
    simp only [cellEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c hc
    dsimp only [test, cutoffGradient]
    rw [← potential c (Or.inr hc)]
    exact weighted_nodal_product_gradient_sq_le (g c) (u c) (χ c)
      (div_nonneg osc_nonneg radius_pos.le) (area_nonneg c) (anchor c hc) (oscillation c hc)
  have bound :
      cellEnergy transition area test ≤ (2 + 72 * osc ^ 2 * poincare) * outer := calc
    _ ≤ 2 * cellEnergy transition area h +
        72 * (osc / r) ^ 2 * ∑ c ∈ transition, area c * triangleMeanSquare (u c) := test_bound
    _ ≤ 2 * outer + 72 * (osc / r) ^ 2 * (poincare * r ^ 2 * outer) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (transition_le_shell.trans (sub_le_self _ inner_nonneg)) (by norm_num))
        (mul_le_mul_of_nonneg_left mean_square_le (by positivity))
    _ = _ := by field_simp [radius_pos.ne']
  have plateau_test (c : Cell) (hc : c ∈ plateau) : test c = h c := by
    simpa only [test, cutoffGradient, on_plateau c hc, one_mul] using
      potential c (Or.inl hc)
  have outside_test (c : Cell) (hp : c ∉ plateau) (ht : c ∉ transition) : test c = 0 := by
    simp [test, cutoffGradient, outside c hp ht]
  refine inner_energy_le_of_sq_le inner_nonneg (sub_nonneg.mp shell_nonneg) (by positivity) ?_
  exact inner_energy_sq_le_of_cutoff area_nonneg h test disjoint plateau_test outside_test
    orthogonal inner_nonneg inner_le_plateau transition_le_shell bound

/-- Iterate the contraction from the split scale. -/
theorem energy_le_geometric {energy : ℝ → ℝ} {size cap enlarge factor : ℝ}
    (size_pos : 0 < size) (enlarge_one : 1 ≤ enlarge) (factor_nonneg : 0 ≤ factor)
    (step : ∀ r, size ≤ r → enlarge * r ≤ cap → energy r ≤ factor * energy (enlarge * r))
    (n : ℕ) (within : enlarge ^ n * size ≤ cap) :
    energy size ≤ factor ^ n * energy (enlarge ^ n * size) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have size_le : size ≤ enlarge ^ n * size := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ enlarge_one (n := n)) size_pos.le
    have next : enlarge ^ (n + 1) * size = enlarge * (enlarge ^ n * size) := by
      rw [pow_succ', mul_assoc]
    have prev : enlarge ^ n * size ≤ enlarge ^ (n + 1) * size := by
      rw [next]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right enlarge_one
        (show 0 ≤ enlarge ^ n * size by positivity)
    calc
      energy size ≤ factor ^ n * energy (enlarge ^ n * size) := ih (prev.trans within)
      _ ≤ factor ^ n * (factor * energy (enlarge * (enlarge ^ n * size))) :=
        mul_le_mul_of_nonneg_left (step _ size_le (next ▸ within)) (pow_nonneg factor_nonneg _)
      _ = factor ^ (n + 1) * energy (enlarge ^ (n + 1) * size) := by
        rw [next, pow_succ, mul_assoc]

/-- The positive exponent associated with an enlargement and its contraction. -/
noncomputable def decayExponent (enlarge factor : ℝ) : ℝ :=
  -Real.log factor / Real.log enlarge

theorem decayExponent_pos {enlarge factor : ℝ} (enlarge_one : 1 < enlarge)
    (factor_pos : 0 < factor) (factor_one : factor < 1) : 0 < decayExponent enlarge factor :=
  div_pos (neg_pos.mpr (Real.log_neg factor_pos factor_one)) (Real.log_pos enlarge_one)

/-- The reciprocal contraction factor accounts for a chart radius between
two geometric scales. -/
theorem energy_le_power {energy : ℝ → ℝ} {size cap enlarge factor total : ℝ}
    (size_pos : 0 < size) (size_le_cap : size ≤ cap) (enlarge_one : 1 < enlarge)
    (factor_pos : 0 < factor) (factor_one : factor < 1) (total_nonneg : 0 ≤ total)
    (step : ∀ r, size ≤ r → enlarge * r ≤ cap → energy r ≤ factor * energy (enlarge * r))
    (upper : ∀ r, size ≤ r → r ≤ cap → energy r ≤ total) :
    energy size ≤ (total / factor) * (size / cap) ^ decayExponent enlarge factor := by
  have cap_pos := size_pos.trans_le size_le_cap
  have enlarge_pos := zero_lt_one.trans enlarge_one
  have exponent_pos := decayExponent_pos enlarge_one factor_pos factor_one
  obtain ⟨n, inside, next⟩ :=
    exists_nat_pow_near (x := cap / size) ((one_le_div size_pos).mpr size_le_cap) enlarge_one
  have within := (le_div_iff₀ size_pos).mp inside
  have size_le : size ≤ enlarge ^ n * size := by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ enlarge_one.le (n := n)) size_pos.le
  have inverse_bound : (enlarge ^ (n + 1))⁻¹ ≤ size / cap := by
    simpa only [inv_div] using inv_anti₀ (div_pos cap_pos size_pos) next.le
  have factor_eq : (enlarge⁻¹) ^ decayExponent enlarge factor = factor := by
    have log_eq : Real.log (enlarge⁻¹) * decayExponent enlarge factor = Real.log factor := by
      rw [Real.log_inv]
      unfold decayExponent
      field_simp [ne_of_gt (Real.log_pos enlarge_one)]
    rw [Real.rpow_def_of_pos (inv_pos.mpr enlarge_pos), log_eq, Real.exp_log factor_pos]
  have lower : factor ^ (n + 1) ≤ (size / cap) ^ decayExponent enlarge factor := calc
    _ = ((enlarge⁻¹) ^ decayExponent enlarge factor) ^ (n + 1) :=
      congrArg (· ^ (n + 1)) factor_eq.symm
    _ = ((enlarge ^ (n + 1))⁻¹) ^ decayExponent enlarge factor := by
      rw [Real.rpow_pow_comm (inv_nonneg.mpr enlarge_pos.le), inv_pow]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) inverse_bound exponent_pos.le
  calc
    energy size ≤ factor ^ n * energy (enlarge ^ n * size) :=
      energy_le_geometric size_pos enlarge_one.le factor_pos.le step n within
    _ ≤ factor ^ n * total :=
      mul_le_mul_of_nonneg_left (upper _ size_le within) (pow_nonneg factor_pos.le _)
    _ = (total / factor) * factor ^ (n + 1) := by
      rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ factor_pos.ne', mul_comm]
    _ ≤ (total / factor) * (size / cap) ^ decayExponent enlarge factor :=
      mul_le_mul_of_nonneg_left lower (div_nonneg total_nonneg factor_pos.le)

/-- The conormal formula for the midpoint moment costs at most the parent energy
times a shape and material constant. Both vectors include the tensor square root. -/
theorem midpoint_conormal_sq_le (h normal : E) {area length sine upper : ℝ}
    (sine_pos : 0 < sine) (edge_area : length ^ 2 * sine ^ 2 ≤ 2 * area)
    (normal_bound : ‖normal‖ ^ 2 ≤ upper) :
    (length / 2 * ⟪h, normal⟫_ℝ) ^ 2 ≤
      (upper / (2 * sine ^ 2)) * (area * ‖h‖ ^ 2) := by
  have upper_nonneg := (sq_nonneg ‖normal‖).trans normal_bound
  have pair_bound : ⟪h, normal⟫_ℝ ^ 2 ≤ ‖h‖ ^ 2 * upper := calc
    _ = |⟪h, normal⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖h‖ * ‖normal‖) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (abs_real_inner_le_norm _ _)
    _ = ‖h‖ ^ 2 * ‖normal‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left normal_bound (sq_nonneg _)
  have size_bound : (length / 2) ^ 2 ≤ area / (2 * sine ^ 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [edge_area]
  calc
    _ = (length / 2) ^ 2 * ⟪h, normal⟫_ℝ ^ 2 := mul_pow _ _ _
    _ ≤ (length / 2) ^ 2 * (‖h‖ ^ 2 * upper) :=
      mul_le_mul_of_nonneg_left pair_bound (sq_nonneg _)
    _ ≤ area / (2 * sine ^ 2) * (‖h‖ ^ 2 * upper) :=
      mul_le_mul_of_nonneg_right size_bound (mul_nonneg (sq_nonneg _) upper_nonneg)
    _ = _ := by ring

/-- A local squared moment divided by the total harmonic energy inherits the
same power. The energy normalization cancels even if it varies with the mesh. -/
theorem moment_sq_div_energy_le_power {energy : ℝ → ℝ} {size cap enlarge factor total : ℝ}
    (size_pos : 0 < size) (size_le_cap : size ≤ cap) (enlarge_one : 1 < enlarge)
    (factor_pos : 0 < factor) (factor_one : factor < 1) (total_pos : 0 < total)
    (step : ∀ r, size ≤ r → enlarge * r ≤ cap → energy r ≤ factor * energy (enlarge * r))
    (upper : ∀ r, size ≤ r → r ≤ cap → energy r ≤ total)
    {moment localBound : ℝ} (localBound_nonneg : 0 ≤ localBound)
    (moment_bound : moment ^ 2 ≤ localBound * energy size) :
    moment ^ 2 / total ≤ (localBound / factor) * (size / cap) ^ decayExponent enlarge factor := by
  apply (div_le_iff₀ total_pos).mpr
  calc
    moment ^ 2 ≤ localBound * energy size := moment_bound
    _ ≤ localBound * ((total / factor) * (size / cap) ^ decayExponent enlarge factor) :=
      mul_le_mul_of_nonneg_left
        (energy_le_power size_pos size_le_cap enlarge_one factor_pos factor_one total_pos.le
          step upper) localBound_nonneg
    _ = _ := by ring

end Max.RemeshingBoundaryCutoff

/-- info: 'Max.RemeshingBoundaryCutoff.inner_energy_le_of_nodal_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingBoundaryCutoff.inner_energy_le_of_nodal_cutoff

/-- info: 'Max.RemeshingBoundaryCutoff.midpoint_conormal_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingBoundaryCutoff.midpoint_conormal_sq_le

/-- info: 'Max.RemeshingBoundaryCutoff.moment_sq_div_energy_le_power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingBoundaryCutoff.moment_sq_div_energy_le_power
