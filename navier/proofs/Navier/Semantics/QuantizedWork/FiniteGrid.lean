import Navier.Semantics.QuantizedWork.ResidualWork
import Navier.Semantics.RadauNeutralLeaf
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Constructions

/-! Finite decoded alphabets under strict contraction, and the work of the original
quadratic predictor when past synchronized samples are allowed to vary independently
of the current equilibrium. All scalar stage and work calculations are rational. -/

namespace Navier.Semantics.QuantizedWork.FiniteGrid

set_option autoImplicit false

section Extinction

variable {E : Type*} [NormedAddCommGroup E]

/-- A finite decoded alphabet has a positive lower bound on every nonzero norm,
including when the alphabet contains only zero. -/
theorem finite_norm_gap (D : Finset E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, x ≠ 0 → δ ≤ ‖x‖ := by
  classical
  by_cases nonempty : (D.erase 0).Nonempty
  · obtain ⟨y, hy, least⟩ := (D.erase 0).exists_min_image (fun x => ‖x‖) nonempty
    exact ⟨‖y‖, norm_pos_iff.mpr (Finset.mem_erase.mp hy).1,
      fun x hx hne => least x (Finset.mem_erase.mpr ⟨hne, hx⟩)⟩
  · exact ⟨1, zero_lt_one, fun x hx hne =>
      (nonempty ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩⟩).elim⟩

/-- The last state of any finite prefix is exactly zero as soon as the geometric
upper bound falls strictly below the decoded norm gap. -/
theorem extinct_of_geometric_bound {D : Finset E} {Y : ℕ → E} {N : ℕ} {ρ B δ : ℝ}
    (gap : ∀ x ∈ D, x ≠ 0 → δ ≤ ‖x‖) (decoded : Y N ∈ D)
    (nonneg : 0 ≤ ρ) (initial : ‖Y 0‖ ≤ B)
    (step : ∀ n < N, ‖Y (n + 1)‖ ≤ ρ * ‖Y n‖) (small : ρ ^ N * B < δ) :
    Y N = 0 := by
  have geometric : ∀ n ≤ N, ‖Y n‖ ≤ ρ ^ n * B := by
    intro n
    induction n with
    | zero => simpa using initial
    | succ n ih =>
      intro hn
      calc
        ‖Y (n + 1)‖ ≤ ρ * ‖Y n‖ := step n (Nat.lt_of_succ_le hn)
        _ ≤ ρ * (ρ ^ n * B) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) nonneg
        _ = _ := by ring
  by_contra hne
  exact (not_lt_of_ge (gap _ decoded hne)) ((geometric N le_rfl).trans_lt small)

/-- One extinction time works for every decoded trajectory with the stated initial bound.
Only the finite prefix through that time is required. -/
theorem finite_alphabet_extinction_time (D : Finset E) {ρ B : ℝ} (nonneg : 0 ≤ ρ)
    (strict : ρ < 1) (bounded : 0 ≤ B) :
    ∃ N : ℕ, ∀ Y : ℕ → E, ‖Y 0‖ ≤ B → Y N ∈ D →
      (∀ n < N, ‖Y (n + 1)‖ ≤ ρ * ‖Y n‖) → Y N = 0 := by
  obtain ⟨δ, pos, gap⟩ := finite_norm_gap D
  have hB : 0 < B + 1 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos pos hB) strict
  have small : ρ ^ N * B < δ :=
    (mul_le_mul_of_nonneg_left (show B ≤ B + 1 by linarith) (pow_nonneg nonneg N)).trans_lt
      ((lt_div_iff₀ hB).mp hN)
  exact ⟨N, fun _ initial decoded step =>
    extinct_of_geometric_bound gap decoded nonneg initial step small⟩

theorem finite_alphabet_eventually_zero {D : Finset E} {Y : ℕ → E} {ρ : ℝ}
    (nonneg : 0 ≤ ρ) (strict : ρ < 1) (decoded : ∀ n, Y n ∈ D)
    (step : ∀ n, ‖Y (n + 1)‖ ≤ ρ * ‖Y n‖) :
    ∃ N : ℕ, ∀ n ≥ N, Y n = 0 := by
  obtain ⟨N, cut⟩ := finite_alphabet_extinction_time D nonneg strict (norm_nonneg (Y 0))
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact cut Y le_rfl (decoded N) (fun k _ => step k)
  | succ k _ ih =>
    have next := step k
    rw [ih, norm_zero, mul_zero] at next
    exact norm_eq_zero.mp (le_antisymm next (norm_nonneg _))

/-- At a transition from a nonzero point to zero, the additive defect must cancel
the exact output. The lower bound is required only at this point. -/
theorem last_step_defect {x output error : E} {a r : ℝ} (nonzero : x ≠ 0)
    (lower : a * ‖x‖ ≤ ‖output‖) (separated : r < a) (landed : output + error = 0) :
    r * ‖x‖ < ‖error‖ := by
  have cancelled : error = -output := by
    calc
      error = -output + (output + error) := by abel
      _ = -output := by rw [landed, add_zero]
  rw [cancelled, norm_neg]
  exact (mul_lt_mul_of_pos_right separated (norm_pos_iff.mpr nonzero)).trans_le lower

/-- A nonzero infinite trajectory in a finite alphabet cannot satisfy both contracts.
The lower bound is a separate hypothesis restricted to nonzero reachable states. -/
theorem no_nonzero_relative_orbit {D : Finset E} {Y e : ℕ → E} {T : E → E} {ρ a r : ℝ}
    (nonneg : 0 ≤ ρ) (strict : ρ < 1) (separated : r < a) (initial : Y 0 ≠ 0)
    (decoded : ∀ n, Y n ∈ D) (contract : ∀ n, ‖Y (n + 1)‖ ≤ ρ * ‖Y n‖)
    (update : ∀ n, Y (n + 1) = T (Y n) + e n) (relative : ∀ n, ‖e n‖ ≤ r * ‖Y n‖)
    (lower : ∀ n, Y n ≠ 0 → a * ‖Y n‖ ≤ ‖T (Y n)‖) : False := by
  obtain ⟨N, extinct⟩ := finite_alphabet_eventually_zero nonneg strict decoded contract
  have stays : ∀ n, Y n ≠ 0 := by
    intro n
    induction n with
    | zero => exact initial
    | succ k ih =>
      intro hit
      exact (not_lt_of_ge (relative k))
        (last_step_defect ih (lower k ih) separated ((update k).symm.trans hit))
  exact stays N (extinct N le_rfl)

end Extinction

/-- For the scalar multiplier `q = 1-c*h` and relative coefficient `r = η*h`,
`r < q` forbids the last transition and `q + r < 1` forces it. -/
theorem scalar_relative_forces_zero {D : Finset ℝ} {Y e : ℕ → ℝ} {q r : ℝ}
    (nonneg : 0 ≤ r) (separated : r < q) (strict : q + r < 1)
    (decoded : ∀ n, Y n ∈ D) (update : ∀ n, Y (n + 1) = q * Y n + e n)
    (relative : ∀ n, ‖e n‖ ≤ r * ‖Y n‖) : Y 0 = 0 := by
  have mulnorm (x : ℝ) : ‖q * x‖ = q * ‖x‖ := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nonneg.trans separated.le)]
  by_contra initial
  apply no_nonzero_relative_orbit (T := fun x => q * x)
    (add_nonneg (nonneg.trans separated.le) nonneg) strict separated initial decoded _
    update relative (fun n _ => (mulnorm (Y n)).ge)
  intro n
  calc
    ‖Y (n + 1)‖ ≤ ‖q * Y n‖ + ‖e n‖ := by rw [update n]; exact norm_add_le _ _
    _ ≤ q * ‖Y n‖ + r * ‖Y n‖ := by rw [mulnorm]; exact add_le_add le_rfl (relative n)
    _ = _ := by ring

/-- A two-coordinate history shift can be strictly contracting and have a kernel.
It discards the oldest coordinate and copies the current one with its new weight. -/
noncomputable def weightedShift (x : ℝ × ℝ) : ℝ × ℝ := (0, x.1 / 2)

theorem contracting_shift_has_kernel :
    (∀ x, ‖weightedShift x‖ ≤ (1 / 2 : ℝ) * ‖x‖) ∧
    weightedShift (1, 0) = (0, 1 / 2) ∧
    (0, (1 / 2 : ℝ)) ≠ 0 ∧ weightedShift (0, 1 / 2) = 0 := by
  refine ⟨?_, rfl, by norm_num, by ext <;> norm_num [weightedShift]⟩
  intro x
  simp only [weightedShift, Prod.norm_def, Real.norm_eq_abs, abs_zero,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [max_eq_right (div_nonneg (abs_nonneg x.1) (by norm_num : (0 : ℝ) ≤ 2))]
  linarith only [le_max_left |x.1| |x.2|]

section FrozenHistory

open RadauTank (History Plan StageWaves)
open RadauNeutralLeaf (State)

/-- The closed solution of the two tableau rows for the neutral scalar field
`z' = v-z`. Stiff accuracy makes the final stage the published endpoint. -/
def exactStep (s : ℚ) (positive : 0 < s) (z : ℚ) (v : StageWaves) : RecordedStep :=
  let den := 2 * (s ^ 2 + 4 * s + 6)
  let stages : StageWaves :=
    ![((12 + 4 * s) * z + s * (5 + 2 * s) * v 0 - s * v 1) / den,
      ((12 - 4 * s) * z + 9 * s * v 0 + s * (2 * s + 3) * v 1) / den]
  ⟨s, positive, z, v, stages, stages 1⟩

private theorem exactStep_rows (s : ℚ) (pos : 0 < s) (z : ℚ) (v : StageWaves) :
    let w := exactStep s pos z v
    w.stages 0 = z + s * (5 / 12 * (v 0 - w.stages 0) - 1 / 12 * (v 1 - w.stages 1)) ∧
    w.stages 1 = z + s * (3 / 4 * (v 0 - w.stages 0) + 1 / 4 * (v 1 - w.stages 1)) := by
  have den : 0 < s ^ 2 + 4 * s + 6 := by positivity
  dsimp [exactStep]
  constructor <;> field_simp [den.ne'] <;> ring

theorem exactStep_residuals (s : ℚ) (pos : 0 < s) (z : ℚ) (v : StageWaves) :
    let w := exactStep s pos z v
    (∀ i, w.stageResidual i = 0) ∧ w.endpointResidual = 0 := by
  obtain ⟨row₀, row₁⟩ := exactStep_rows s pos z v
  refine ⟨?_, sub_eq_zero.mpr row₁⟩
  intro i
  fin_cases i
  · exact sub_eq_zero.mpr row₀
  · exact sub_eq_zero.mpr row₁

private theorem exactStep_unique (s : ℚ) (pos : 0 < s) (z : ℚ) (v u : StageWaves)
    (first : u 0 = z + s * (5 / 12 * (v 0 - u 0) - 1 / 12 * (v 1 - u 1)))
    (last : u 1 = z + s * (3 / 4 * (v 0 - u 0) + 1 / 4 * (v 1 - u 1))) :
    (exactStep s pos z v).stages = u := by
  have den : 0 < 2 * (s ^ 2 + 4 * s + 6) := by positivity
  funext i
  fin_cases i
  · apply Eq.symm
    apply (eq_div_iff den.ne').mpr
    change u 0 * _ = _
    linear_combination (12 + 3 * s) * first + s * last
  · apply Eq.symm
    apply (eq_div_iff den.ne').mpr
    change u 1 * _ = _
    linear_combination (-9 * s) * first + (12 + 5 * s) * last

private theorem exactStep_finish (s : ℚ) (pos : 0 < s) (z : ℚ) (v : StageWaves) :
    (exactStep s pos z v).finish = RadauNeutralLeaf.localEndpoint s z (v 0) (v 1) := by
  obtain ⟨row₀, row₁⟩ := exactStep_rows s pos z v
  exact RadauNeutralLeaf.localEndpoint_of_stages
    (a := (exactStep s pos z v).stages 0) (b := (exactStep s pos z v).stages 1) pos.le
    (by simpa only [sub_eq_neg_add] using row₀)
    (by simpa only [sub_eq_neg_add] using row₁)

private theorem exactStep_balance (s : ℚ) (pos : 0 < s) (z : ℚ) (v : StageWaves) :
    let w := exactStep s pos z v
    w.finish ^ 2 - z ^ 2 + w.signedWork = -w.dissipation := by
  let w := exactStep s pos z v
  obtain ⟨stages, finish⟩ := exactStep_residuals s pos z v
  change ∀ i, w.stageResidual i = 0 at stages
  change w.endpointResidual = 0 at finish
  have zeroResidual : w.residualWork = 0 := by
    simp [RecordedStep.residualWork, stages, finish]
  have balance := w.storage_work_eq
  rw [zeroResidual, zero_sub] at balance
  exact balance

/-- Independent coarse solve and two fine half-steps using the common, immutable
plan. The second fine solve starts at the first fine endpoint. -/
structure FrozenWindow where
  coarse : RecordedStep
  firstFine : RecordedStep
  secondFine : RecordedStep

def frozenWindow (h : ℚ) (pos : 0 < h) (x : State) : FrozenWindow :=
  let p := Plan.predict h pos x.coarse x.fine
  let halfPos : 0 < h / 2 := by positivity
  let first := exactStep (h / 2) halfPos x.fine.current p.midpoint
  ⟨exactStep h pos x.coarse.current p.endpoint.coarse, first,
    exactStep (h / 2) halfPos first.finish p.endpoint.fine⟩

def FrozenWindow.signedWork (w : FrozenWindow) : ℚ :=
  w.firstFine.signedWork + (w.coarse.signedWork + w.secondFine.signedWork)

/-- The three actual batches realize the original unattenuated history recurrence. -/
theorem frozenWindow_endpoints (h : ℚ) (pos : 0 < h) (x : State) :
    let w := frozenWindow h pos x
    let next := RadauNeutralLeaf.advance h x
    w.coarse.finish = next.coarse.current ∧ w.secondFine.finish = next.fine.current := by
  obtain ⟨coarse, fine⟩ := RadauNeutralLeaf.advance_from_frozen_plan h pos x
  simpa only [frozenWindow, exactStep_finish] using And.intro coarse.symm fine.symm

private theorem exactStep_work_le (s : ℚ) (pos : 0 < s) (z : ℚ) (v : StageWaves) :
    let w := exactStep s pos z v
    w.signedWork ≤ z ^ 2 - w.finish ^ 2 := by
  linarith only [exactStep_balance s pos z v, (exactStep s pos z v).dissipation_nonneg]

/-- From zero storage a nonzero last input alone enforces a loss. The two terms
retained in the bound are final physical storage and last-node dissipation. -/
theorem exactStep_last_input_loss (s : ℚ) (pos : 0 < s) (v : StageWaves) :
    (exactStep s pos 0 v).signedWork ≤ -(s * (v 1) ^ 2 / (4 + s)) := by
  let w := exactStep s pos 0 v
  let b := w.finish
  have balance : b ^ 2 + w.signedWork = -w.dissipation := by
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using exactStep_balance s pos 0 v
  have contains : s / 4 * (v 1 - b) ^ 2 ≤ w.dissipation := by
    change _ ≤ s * (3 / 4 * w.slopes 0 ^ 2 + 1 / 4 * (v 1 - b) ^ 2) +
      s ^ 2 / 16 * (w.slopes 0 - w.slopes 1) ^ 2
    linarith only [mul_nonneg pos.le (sq_nonneg (w.slopes 0)),
      mul_nonneg (sq_nonneg s) (sq_nonneg (w.slopes 0 - w.slopes 1))]
  have floor : s * (v 1) ^ 2 / (4 + s) ≤ b ^ 2 + s / 4 * (v 1 - b) ^ 2 := by
    apply (div_le_iff₀ (show 0 < 4 + s by positivity)).mpr
    linarith only [sq_nonneg ((4 + s) * b - s * v 1)]
  linarith only [balance, contains, floor]

/-- All three common pairs have exact sum zero. The current pair is the equilibrium.
For amplitude one every stored word belongs to the fixed alphabet `{-2,-1,0,1,2}`. -/
def complementaryRamp (a : ℚ) : State := ⟨⟨0, a, 2 * a⟩, ⟨0, -a, -2 * a⟩⟩

theorem complementaryRamp_histories (a : ℚ) :
    let x := complementaryRamp a
    x.coarse.current = 0 ∧ x.fine.current = 0 ∧
    x.coarse.previous + x.fine.previous = 0 ∧ x.coarse.oldest + x.fine.oldest = 0 ∧
    (∀ θ : ℚ, x.coarse.predict θ = -a * θ ∧ x.fine.predict θ = a * θ) := by
  refine ⟨rfl, rfl, add_neg_cancel a, ?_, ?_⟩
  · change 2 * a + -2 * a = 0
    ring
  intro θ
  constructor <;> unfold complementaryRamp History.predict <;> dsimp <;> ring

/-- At this history the original predictor supplies the
amplitude at the coarse endpoint node. The two fine storage inequalities telescope
from zero. The result is uniform in the positive macro length. -/
theorem complementaryRamp_work (h : ℚ) (pos : 0 < h) (a : ℚ) :
    (frozenWindow h pos (complementaryRamp a)).signedWork ≤ -(h * a ^ 2 / (4 + h)) := by
  let x := complementaryRamp a
  let p := Plan.predict h pos x.coarse x.fine
  have half : 0 < h / 2 := by positivity
  let first := exactStep (h / 2) half 0 p.midpoint
  let last := exactStep (h / 2) half first.finish p.endpoint.fine
  have wave : p.endpoint.coarse 1 = a := by
    change (complementaryRamp a).fine.predict 1 = a
    simpa only [mul_one] using ((complementaryRamp_histories a).2.2.2.2 1).2
  have coarse := exactStep_last_input_loss h pos p.endpoint.coarse
  rw [wave] at coarse
  have fine₀ : first.signedWork ≤ 0 ^ 2 - first.finish ^ 2 :=
    exactStep_work_le (h / 2) half 0 p.midpoint
  have fine₁ : last.signedWork ≤ first.finish ^ 2 - last.finish ^ 2 :=
    exactStep_work_le (h / 2) half first.finish p.endpoint.fine
  change first.signedWork + ((exactStep h pos 0 p.endpoint.coarse).signedWork + last.signedWork) ≤ _
  linarith only [coarse, fine₀, fine₁, sq_nonneg last.finish]

/-- Equal physical sums at the stored samples can still give different values
of the weighted history invariant. -/
theorem complementaryRamp_weightedInvariant_at_one :
    RadauNeutralLeaf.invariant 1 ⟨(complementaryRamp 1).coarse, (complementaryRamp 1).fine⟩ =
      -4 / 1089 ∧
    RadauNeutralLeaf.invariant 1 (RadauNeutralLeaf.consensus 0) = 0 := by decide +kernel

theorem complementaryRamp_reservation (h : ℚ) (pos : 0 < h) (a : ℚ) :
    let x := complementaryRamp a
    (Plan.predict h pos x.coarse x.fine).due .midpoint = 2 / 3 * h * a ^ 2 := by
  let x := complementaryRamp a
  have waves := (complementaryRamp_histories a).2.2.2.2
  change (h / 2) * (3 / 4 * (x.coarse.predict (1 / 6)) ^ 2 + 1 / 4 * (x.coarse.predict (1 / 2)) ^ 2) +
    (h * (3 / 4 * (x.fine.predict (1 / 3)) ^ 2 + 1 / 4 * (x.fine.predict 1) ^ 2) +
      (h / 2) * (3 / 4 * (x.coarse.predict (2 / 3)) ^ 2 + 1 / 4 * (x.coarse.predict 1) ^ 2)) = _
  rw [(waves _).1, (waves _).1, (waves _).2, (waves _).2, (waves _).1, (waves _).1]
  ring

private theorem frozenWindow_work_ge_neg_reserve (h : ℚ) (pos : 0 < h) (x : State) :
    -(Plan.predict h pos x.coarse x.fine).due .midpoint ≤ (frozenWindow h pos x).signedWork := by
  let w := frozenWindow h pos x
  let p := Plan.predict h pos x.coarse x.fine
  have half : 0 ≤ h / 2 := by positivity
  change -(RadauTank.energy (h / 2) p.midpoint + (RadauTank.energy h p.endpoint.coarse +
    RadauTank.energy (h / 2) p.endpoint.fine)) ≤
    RadauTank.energy (h / 2) w.firstFine.stages - RadauTank.energy (h / 2) p.midpoint +
    ((RadauTank.energy h w.coarse.stages - RadauTank.energy h p.endpoint.coarse) +
      (RadauTank.energy (h / 2) w.secondFine.stages - RadauTank.energy (h / 2) p.endpoint.fine))
  linarith only [RadauTank.energy_nonneg half w.firstFine.stages,
    RadauTank.energy_nonneg pos.le w.coarse.stages, RadauTank.energy_nonneg half w.secondFine.stages]

/-- On the ramp family the adverse work is comparable to `h*a²`. A quartic
envelope requires `a² = O(h³)`, and that amplitude scale suffices on this family. -/
theorem complementaryRamp_work_bounds (h : ℚ) (pos : 0 < h) (a : ℚ) :
    let W := (frozenWindow h pos (complementaryRamp a)).signedWork
    (-(2 / 3 * h * a ^ 2) ≤ W) ∧ W ≤ -(h * a ^ 2 / (4 + h)) := by
  have lower := frozenWindow_work_ge_neg_reserve h pos (complementaryRamp a)
  rw [complementaryRamp_reservation] at lower
  exact ⟨lower, complementaryRamp_work h pos a⟩

theorem complementaryRamp_quartic_threshold (h : ℚ) (pos : 0 < h) (a K : ℚ) :
    let W := (frozenWindow h pos (complementaryRamp a)).signedWork
    (-(K * h ^ 4) ≤ W → a ^ 2 ≤ (4 + h) * K * h ^ 3) ∧
    (a ^ 2 ≤ K * h ^ 3 → -((2 / 3) * K * h ^ 4) ≤ W) := by
  obtain ⟨lower, upper⟩ := complementaryRamp_work_bounds h pos a
  constructor
  · intro bound
    have quotient : h * a ^ 2 / (4 + h) ≤ K * h ^ 4 := neg_le_neg_iff.mp (bound.trans upper)
    have cleared := (div_le_iff₀ (show 0 < 4 + h by positivity)).mp quotient
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [cleared]
  · intro bound
    linarith only [lower, mul_le_mul_of_nonneg_left bound pos.le]

/-- No uniform quartic adverse-work constant exists on either the single fixed
unit-amplitude history or the family with physical-time slope one and previous
deviations of only `h` and `2h`. -/
theorem complementaryRamp_violates_quartic (C radius : ℚ) (nonneg : 0 ≤ C)
    (radius_pos : 0 < radius) :
    ∃ (h : ℚ) (pos : 0 < h), h < radius ∧
      (frozenWindow h pos (complementaryRamp 1)).signedWork < -(C * h ^ 4) ∧
      (frozenWindow h pos (complementaryRamp h)).signedWork < -(C * h ^ 4) := by
  let h := min (radius / 2) ((1 / 8) / (C + 1))
  have hpos : 0 < h := lt_min (by positivity) (by positivity)
  have lifetime : h < radius := (min_le_left _ _).trans_lt (by linarith)
  have budget : h * (C + 1) ≤ 1 / 8 :=
    (le_div_iff₀ (show 0 < C + 1 by positivity)).mp (min_le_right _ _)
  have ch : 0 ≤ C * h := mul_nonneg nonneg hpos.le
  have hsmall : h ≤ 1 := by linarith only [budget, ch]
  have hsq : h ^ 2 ≤ 1 := pow_le_one₀ hpos.le hsmall
  have cubic : (C * h) * h ^ 2 < 1 / 5 := by
    linarith only [mul_le_of_le_one_right ch hsq, budget, hpos]
  have quartic : C * h ^ 4 < h / 5 := by
    linarith only [mul_lt_mul_of_pos_right cubic hpos]
  have floor : h / 5 ≤ h / (4 + h) := div_le_div_of_nonneg_left hpos.le
    (by positivity) (by linarith)
  have fixed := complementaryRamp_work h hpos 1
  rw [one_pow, mul_one] at fixed
  have stepSized : C * h ^ 4 < (h / 5) * h ^ 2 := by
    have lin : C * h < 1 / 5 := by linarith only [budget, hpos]
    linarith only [mul_lt_mul_of_pos_right lin (pow_pos hpos 3)]
  have scaledFloor : (h / 5) * h ^ 2 ≤ h * h ^ 2 / (4 + h) := by
    simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right floor (sq_nonneg h)
  exact ⟨h, hpos, lifetime, fixed.trans_lt (neg_lt_neg (quartic.trans_le floor)),
    (complementaryRamp_work h hpos h).trans_lt (neg_lt_neg (stepSized.trans_le scaledFloor))⟩

/-- A previous uncorrected exact coarse solve reaching the unit witness must
change one full unit in one macro step. A separate reachability proof can
therefore exclude it under a uniform bound on the physical derivative. -/
theorem complementaryRamp_unit_past_rate (h : ℚ) (pos : 0 < h) (v : StageWaves) (K : ℚ)
    (reached : (exactStep h pos (complementaryRamp 1).coarse.previous v).finish =
      (complementaryRamp 1).coarse.current)
    (bounded : ∀ i, |(exactStep h pos 1 v).slopes i| ≤ K) : 1 ≤ h * K := by
  let w := exactStep h pos 1 v
  have row : w.finish = 1 + h * (3 / 4 * w.slopes 0 + 1 / 4 * w.slopes 1) :=
    (exactStep_rows h pos 1 v).2
  change w.finish = 0 at reached
  change ∀ i, |w.slopes i| ≤ K at bounded
  rw [reached] at row
  have mean : -K ≤ 3 / 4 * w.slopes 0 + 1 / 4 * w.slopes 1 := by
    linarith only [(abs_le.mp (bounded 0)).1, (abs_le.mp (bounded 1)).1]
  linarith only [row, mul_le_mul_of_nonneg_left mean pos.le]

/-- A different history keeps the fine input constant and prescribes the two
coarse values through the original quadratic predictor. The two old fine words
can disagree with the synchronized invariant at those past times. -/
def oneSidedHistory (h s a : ℚ) : State :=
  ⟨⟨s, s, s⟩, ⟨s, s - (15 + 6 * h) * a, s - (48 + 18 * h) * a⟩⟩

theorem oneSidedHistory_bounds {h : ℚ} (nonneg : 0 ≤ h) (small : h ≤ 1) (s a : ℚ) :
    let x := oneSidedHistory h s a
    |x.fine.previous - s| ≤ 21 * |a| ∧ |x.fine.oldest - s| ≤ 66 * |a| := by
  have shift (b : ℚ) (pos : 0 ≤ b) : |s - b * a - s| = b * |a| := by
    rw [show s - b * a - s = -(b * a) by ring, abs_neg, abs_mul, abs_of_nonneg pos]
  change |s - (15 + 6 * h) * a - s| ≤ _ ∧ |s - (48 + 18 * h) * a - s| ≤ _
  rw [shift _ (by positivity), shift _ (by positivity)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a),
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a)⟩

private theorem oneSided_plan (h : ℚ) (pos : 0 < h) (s a : ℚ) :
    let x := oneSidedHistory h s a
    let p := Plan.predict h pos x.coarse x.fine
    p.midpoint = (fun _ => s) ∧ p.endpoint.fine = (fun _ => s) ∧
      p.endpoint.coarse = ![s + (1 + 2 * h / 3) * a, s - 3 * a] := by
  have constant (θ : ℚ) : ((oneSidedHistory h s a).coarse).predict θ = s := by
    unfold oneSidedHistory History.predict
    dsimp
    ring
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> exact constant _
  · funext i
    fin_cases i <;> exact constant _
  · funext i
    fin_cases i <;>
      norm_num [Plan.predict, MultirateWork.radauFullAtNodes, oneSidedHistory, History.predict] <;>
      ring

private theorem stationary_step_stages (h : ℚ) (pos : 0 < h) (s : ℚ) :
    (exactStep h pos s (fun _ => s)).stages = fun _ => s :=
  exactStep_unique h pos s _ _ (by simp) (by simp)

/-- Both physical states start at `s`, all three exact local endpoints return
to `s`, and the original frozen plan incurs this strictly adverse work for
nonzero amplitude. The claim concerns one window with freely chosen past words. -/
theorem oneSided_exact_publications (h : ℚ) (pos : 0 < h) (s a : ℚ) :
    let w := frozenWindow h pos (oneSidedHistory h s a)
    w.firstFine.finish = s ∧ w.coarse.finish = s ∧ w.secondFine.finish = s ∧
      w.signedWork = -(a ^ 2 * (3 * h + h ^ 2)) := by
  let x := oneSidedHistory h s a
  let p := Plan.predict h pos x.coarse x.fine
  let w := frozenWindow h pos x
  have half : 0 < h / 2 := by positivity
  obtain ⟨midInput, endInput, coarseInput⟩ := oneSided_plan h pos s a
  change p.midpoint = _ at midInput
  change p.endpoint.fine = _ at endInput
  change p.endpoint.coarse = _ at coarseInput
  have midStages : w.firstFine.stages = fun _ => s := by
    change (exactStep (h / 2) half s p.midpoint).stages = _
    rw [midInput]
    exact stationary_step_stages _ _ _
  have midEndpoint : w.firstFine.finish = s := congrFun midStages 1
  have endStages : w.secondFine.stages = fun _ => s := by
    change (exactStep (h / 2) half w.firstFine.finish p.endpoint.fine).stages = _
    rw [midEndpoint, endInput]
    exact stationary_step_stages _ _ _
  have coarseStages : w.coarse.stages = ![s + 2 * h * a / 3, s] := by
    change (exactStep h pos s p.endpoint.coarse).stages = _
    rw [coarseInput]
    apply exactStep_unique <;> dsimp <;> ring
  refine ⟨midEndpoint, congrFun coarseStages 1, congrFun endStages 1, ?_⟩
  have midWork : w.firstFine.signedWork = 0 := by
    change RadauTank.energy (h / 2) w.firstFine.stages - RadauTank.energy (h / 2) p.midpoint = 0
    rw [midStages, midInput, sub_self]
  have endWork : w.secondFine.signedWork = 0 := by
    change RadauTank.energy (h / 2) w.secondFine.stages -
      RadauTank.energy (h / 2) p.endpoint.fine = 0
    rw [endStages, endInput, sub_self]
  change w.firstFine.signedWork + (w.coarse.signedWork + w.secondFine.signedWork) = _
  rw [midWork, endWork, add_zero, zero_add]
  change RadauTank.energy h w.coarse.stages - RadauTank.energy h p.endpoint.coarse = _
  rw [coarseStages, coarseInput]
  change h * (3 / 4 * (s + 2 * h * a / 3) ^ 2 + 1 / 4 * s ^ 2) -
    h * (3 / 4 * (s + (1 + 2 * h / 3) * a) ^ 2 + 1 / 4 * (s - 3 * a) ^ 2) = _
  ring

private theorem return_input_relation (t : ℚ) (pos : 0 < t) (s : ℚ) (v : StageWaves)
    (returned : (exactStep t pos s v).finish = s) :
    9 * (v 0 - s) + (2 * t + 3) * (v 1 - s) = 0 := by
  have den : 0 < 2 * (t ^ 2 + 4 * t + 6) := by positivity
  change ((12 - 4 * t) * s + 9 * t * v 0 + t * (2 * t + 3) * v 1) /
    (2 * (t ^ 2 + 4 * t + 6)) = s at returned
  rw [div_eq_iff den.ne'] at returned
  have eq : t * (9 * (v 0 - s) + (2 * t + 3) * (v 1 - s)) = 0 := by
    linear_combination returned
  exact (mul_eq_zero.mp eq).resolve_left pos.ne'

private theorem history_eq_constant {u : History} {s : ℚ}
    (hc : u.current = s) (hp : u.previous = s) (ho : u.oldest = s) :
    u = ⟨s, s, s⟩ := by
  cases u
  simp_all

/-- The two exact fine returns determine the two nonconstant coefficients of the
same frozen quadratic. Their elimination uses the strictly positive determinant
factor `h² + 13h + 48`. -/
private theorem two_fine_returns_determine_history (u : History) (h s : ℚ) (pos : 0 < h)
    (current : u.current = s)
    (first : 9 * (u.predict (1 / 6) - s) + (h + 3) * (u.predict (1 / 2) - s) = 0)
    (last : 9 * (u.predict (2 / 3) - s) + (h + 3) * (u.predict 1 - s) = 0) :
    u.previous = s ∧ u.oldest = s := by
  let A := (u.oldest - 2 * u.previous + s) / 2
  let B := (u.oldest - 4 * u.previous + 3 * s) / 2
  have polynomial (θ : ℚ) : u.predict θ = s + A * θ ^ 2 + B * θ := by
    unfold History.predict A B
    rw [current]
    ring
  rw [polynomial, polynomial] at first last
  have row₀ : (h + 4) * A + 2 * (h + 6) * B = 0 := by linear_combination 4 * first
  have row₁ : (h + 7) * A + (h + 9) * B = 0 := by linear_combination last
  have eliminate : (h ^ 2 + 13 * h + 48) * A = 0 := by
    linear_combination 2 * (h + 6) * row₁ - (h + 9) * row₀
  have aZero := (mul_eq_zero.mp eliminate).resolve_left
    (show 0 < h ^ 2 + 13 * h + 48 by positivity).ne'
  rw [aZero, mul_zero, zero_add] at row₁
  have bZero := (mul_eq_zero.mp row₁).resolve_left (show 0 < h + 9 by positivity).ne'
  unfold A at aZero
  unfold B at bZero
  constructor <;> linarith only [aZero, bZero]

/-- With exact invariant-compatible past pairs and equilibrium start, returning
both fine publications to equilibrium already forces the entire frozen history
to be stationary. A different controller or an inconsistent past can evade this
conclusion. -/
theorem fine_returns_force_stationarity (h : ℚ) (pos : 0 < h) (x : State) (s : ℚ)
    (coarseStart : x.coarse.current = s) (fineStart : x.fine.current = s)
    (prevSum : x.coarse.previous + x.fine.previous = 2 * s)
    (oldestSum : x.coarse.oldest + x.fine.oldest = 2 * s)
    (midReturn : (frozenWindow h pos x).firstFine.finish = s)
    (endReturn : (frozenWindow h pos x).secondFine.finish = s) :
    x = RadauNeutralLeaf.consensus s ∧ (frozenWindow h pos x).signedWork = 0 := by
  let p := Plan.predict h pos x.coarse x.fine
  have half : 0 < h / 2 := by positivity
  have hm : (exactStep (h / 2) half s p.midpoint).finish = s := by
    change (exactStep (h / 2) half x.fine.current p.midpoint).finish = s at midReturn
    rwa [fineStart] at midReturn
  have he : (exactStep (h / 2) half s p.endpoint.fine).finish = s := by
    change (exactStep (h / 2) half (frozenWindow h pos x).firstFine.finish
      p.endpoint.fine).finish = s at endReturn
    rwa [midReturn] at endReturn
  have first := return_input_relation _ half s _ hm
  have last := return_input_relation _ half s _ he
  rw [show 2 * (h / 2) = h by ring] at first last
  obtain ⟨prev, oldest⟩ :=
    two_fine_returns_determine_history x.coarse h s pos coarseStart first last
  have same : x = RadauNeutralLeaf.consensus s :=
    congrArg₂ State.mk (history_eq_constant coarseStart prev oldest)
      (history_eq_constant fineStart (by linarith only [prevSum, prev])
        (by linarith only [oldestSum, oldest]))
  have stationary : oneSidedHistory h s 0 = RadauNeutralLeaf.consensus s := by
    simp [oneSidedHistory, RadauNeutralLeaf.consensus]
  refine ⟨same, ?_⟩
  rw [same, ← stationary]
  simpa using (oneSided_exact_publications h pos s 0).2.2.2

/-- At a small dyadic step all inputs, actual stages, and stored history words
fit the same fixed grid of spacing `1/256`. Among the stored boundary samples,
only the old fine words depart from one. All three new local endpoints equal one. -/
theorem oneSided_dyadic_window :
    let h : ℚ := 1 / 64
    let x := oneSidedHistory h 1 (3 / 8)
    let w := frozenWindow h (by decide +kernel) x
    x.fine.previous = -1193 / 256 ∧ x.fine.oldest = -4379 / 256 ∧
    w.coarse.inputs = ![353 / 256, -1 / 8] ∧ w.coarse.stages = ![257 / 256, 1] ∧
    w.firstFine.inputs = ![1, 1] ∧ w.firstFine.stages = ![1, 1] ∧
    w.secondFine.inputs = ![1, 1] ∧ w.secondFine.stages = ![1, 1] ∧
    w.firstFine.finish = 1 ∧ w.coarse.finish = 1 ∧ w.secondFine.finish = 1 ∧
    w.signedWork = -1737 / 262144 := by
  decide +kernel

end FrozenHistory

end Navier.Semantics.QuantizedWork.FiniteGrid
