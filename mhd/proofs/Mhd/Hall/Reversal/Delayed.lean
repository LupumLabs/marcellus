import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith

/-!
# Information needed for diagonal survival after a delay

Hidden coordinates are numbered from zero, with a separate coordinate for each sign.
The restart also supplies the visible state and the total initial mass. The additional
measurements form one bounded complex linear map, chosen before seeing the state.
No continuity is required of the prediction rule.
-/

namespace Mhd.HallReversal.Delayed

open Filter
open scoped lp Topology

noncomputable section

abbrev Hidden := ℓ²(ℕ, ℂ)
abbrev Readout (n : ℕ) := Hidden →L[ℂ] (Fin n → ℂ)

/-- Insert a block of coefficients starting at coordinate k. -/
private def block (k d : ℕ) : (Fin d → ℂ) →ₗ[ℂ] Hidden where
  toFun a := ∑ i : Fin d, lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k + i.val) (a i)
  map_add' a b := by simp only [Pi.add_apply, lp.single_add, Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply, lp.single_smul, Finset.smul_sum, RingHom.id_apply]

private theorem block_apply (k : ℕ) {d : ℕ} (a : Fin d → ℂ) (j : ℕ) :
    block k d a j = ∑ i : Fin d, (Pi.single (k + i.val) (a i) : ℕ → ℂ) j := by
  change lp.evalₗ (𝕜 := ℂ) (fun _ : ℕ ↦ ℂ) 2 j
    (∑ i : Fin d, lp.single 2 (k + i.val) (a i)) = _
  rw [map_sum]
  rfl

private theorem block_read (k : ℕ) {d : ℕ} (a : Fin d → ℂ) (i : Fin d) :
    block k d a (k + i.val) = a i := by
  rw [block_apply, Finset.sum_eq_single i]
  · exact Pi.single_eq_same _ _
  · intro j _ h
    exact Pi.single_eq_of_ne (fun e ↦ h (Fin.ext (Nat.add_left_cancel e.symm))) _
  · simp

/-- Every block of n + 1 coordinates contains a unit input invisible to n bounded complex-linear readings. -/
theorem exists_kernel_block {n : ℕ} (A : Readout n) (k : ℕ) :
    ∃ x : Hidden, ‖x‖ = 1 ∧ A x = 0 ∧ ∀ j, x j ≠ 0 → k ≤ j ∧ j ≤ k + n := by
  have hker : LinearMap.ker (A.toLinearMap.comp (block k (n + 1))) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let u := block k (n + 1) a
  have hu : u ≠ 0 := by
    intro h
    apply hne
    funext i
    rw [← block_read k a i, show block k (n + 1) a = 0 from h]
    rfl
  have hz : A u = 0 := ha
  refine ⟨(‖u‖ : ℂ)⁻¹ • u, ?_, by rw [map_smul, hz, smul_zero], ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · intro j hj
    by_contra hout
    apply hj
    rw [lp.coeFn_smul, Pi.smul_apply, block_apply,
      Finset.sum_eq_zero, smul_zero]
    intro i _
    apply Pi.single_eq_of_ne
    omega

/-- The unweighted energy of a square-summable state. -/
theorem mass_sum (x : Hidden) : HasSum (fun j ↦ ‖x j‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

def survival (w : ℕ → ℝ) (x : Hidden) : ℝ := ∑' j, w j * ‖x j‖ ^ 2

variable {w : ℕ → ℝ}

theorem summable_survival (hw : ∀ j, 0 ≤ w j) (hm : Antitone w) (x : Hidden) :
    Summable (fun j ↦ w j * ‖x j‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw j) (sq_nonneg _))
    _ ((mass_sum x).mul_left (w 0)).summable
  exact fun j ↦ mul_le_mul_of_nonneg_right (hm (Nat.zero_le j)) (sq_nonneg _)

/-- A unit vector supported in a block has survival between its endpoint weights. -/
theorem survival_block (hw : ∀ j, 0 ≤ w j) (hm : Antitone w)
    {x : Hidden} (hx : ‖x‖ = 1) {k l : ℕ}
    (hs : ∀ j, x j ≠ 0 → k ≤ j ∧ j ≤ l) :
    w l ≤ survival w x ∧ survival w x ≤ w k := by
  have h := mass_sum x
  rw [hx, one_pow] at h
  have eq (c : ℝ) : ∑' j, c * ‖x j‖ ^ 2 = c := by
    simpa only [mul_one] using (h.mul_left c).tsum_eq
  have hsum := summable_survival hw hm x
  constructor
  · rw [← eq (w l)]
    refine ((h.mul_left _).summable.tsum_le_tsum ?_ hsum)
    intro j
    by_cases hj : x j = 0
    · simp [hj]
    exact mul_le_mul_of_nonneg_right (hm (hs j hj).2) (sq_nonneg _)
  · rw [← eq (w k)]
    refine hsum.tsum_le_tsum ?_ (h.mul_left _).summable
    intro j
    by_cases hj : x j = 0
    · simp [hj]
    exact mul_le_mul_of_nonneg_right (hm (hs j hj).1) (sq_nonneg _)

/-- The same n coordinate functionals are used at every requested time. -/
def coordinates (n : ℕ) : Readout n :=
  ContinuousLinearMap.pi fun i : Fin n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i.val

def measured {n : ℕ} (w : ℕ → ℝ) (a : Fin n → ℂ) : ℝ :=
  ∑ i, w i.val * ‖a i‖ ^ 2

def residual {n : ℕ} (m : ℝ) (a : Fin n → ℂ) : ℝ := m - ∑ i, ‖a i‖ ^ 2

theorem residual_eq (n : ℕ) (x : Hidden) :
    residual (‖x‖ ^ 2) (coordinates n x) = ∑' j : ℕ, ‖x (j + n)‖ ^ 2 := by
  change ‖x‖ ^ 2 - ∑ i : Fin n, ‖x i.val‖ ^ 2 = _
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ‖x j‖ ^ 2), ← (mass_sum x).tsum_eq,
    ← (mass_sum x).summable.sum_add_tsum_nat_add n, add_sub_cancel_left]

theorem survival_interval (hw : ∀ j, 0 ≤ w j) (hm : Antitone w) (n : ℕ) (x : Hidden) :
    let a := coordinates n x
    let r := residual (‖x‖ ^ 2) a
    0 ≤ r ∧ r ≤ ‖x‖ ^ 2 ∧
      measured w a ≤ survival w x ∧ survival w x ≤ measured w a + w n * r := by
  have hs := summable_survival hw hm x
  have split : survival w x = measured w (coordinates n x) +
      ∑' j : ℕ, w (j + n) * ‖x (j + n)‖ ^ 2 := by
    unfold survival measured
    rw [← hs.sum_add_tsum_nat_add n, ← Fin.sum_univ_eq_sum_range]
    rfl
  dsimp only
  refine ⟨?_, sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_, ?_⟩
  · rw [residual_eq]
    exact tsum_nonneg fun _ ↦ sq_nonneg _
  · rw [split]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ mul_nonneg (hw _) (sq_nonneg _))
  · rw [split, residual_eq, ← tsum_mul_left]
    apply add_le_add_right
    refine ((summable_nat_add_iff n).mpr hs).tsum_le_tsum ?_
      (((summable_nat_add_iff n).mpr (mass_sum x).summable).mul_left _)
    exact fun j ↦ mul_le_mul_of_nonneg_right (hm (Nat.le_add_left _ j)) (sq_nonneg _)

/-- The sharp local bound uses the actual omitted mass. -/
theorem midpoint_error (hw : ∀ j, 0 ≤ w j) (hm : Antitone w) (n : ℕ) (x : Hidden) :
    let a := coordinates n x
    let r := residual (‖x‖ ^ 2) a
    |survival w x - (measured w a + w n * r / 2)| ≤ w n * r / 2 := by
  obtain ⟨_, _, h₁, h₂⟩ := survival_interval hw hm n x
  dsimp only
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On the common zero record, no scalar answer can improve on half the first
omitted weight. The second test vector may move arbitrarily far into the tail. -/
theorem kernel_lower_bound (hw : ∀ j, 0 ≤ w j) (hm : Antitone w)
    (ht : Tendsto w atTop (𝓝 0)) {n : ℕ} (A : Readout n) {p e : ℝ}
    (hp : ∀ x : Hidden, ‖x‖ = 1 → A x = 0 → |survival w x - p| ≤ e) :
    w n / 2 ≤ e := by
  obtain ⟨x, hx, hxA, sx⟩ := exists_kernel_block A 0
  have hslow := (survival_block hw hm hx sx).1
  rw [zero_add] at hslow
  have hpred := (abs_le.mp (hp x hx hxA)).2
  have htail : p - e ≤ 0 := by
    apply ge_of_tendsto ht
    refine Eventually.of_forall fun k ↦ ?_
    obtain ⟨y, hy, hyA, sy⟩ := exists_kernel_block A k
    have hfast := (survival_block hw hm hy sy).2
    linarith [(abs_le.mp (hp y hy hyA)).1]
  linarith

variable {V T : Type*} [NormedAddCommGroup V]

/-- Orthogonal splitting of initial mass into visible and hidden parts. -/
def mass (z : V) (x : Hidden) : ℝ := ‖z‖ ^ 2 + ‖x‖ ^ 2

/-- Integrated loss from restart, including the interval before the first requested time.
The visible survival law can be arbitrary because the entire visible state is known. -/
def loss (v : T → V → ℝ) (W : T → ℕ → ℝ) (t : T) (z : V) (x : Hidden) : ℝ :=
  mass z x - (v t z + survival (W t) x)

/-- A budget is attainable if one readout and one rule work on the entire unit ball
and time window. The rule sees time, visible state, total mass and all n readings. -/
def budgets (n : ℕ) (L : T → V → Hidden → ℝ) : Set ℝ :=
  {e | ∃ (A : Readout n) (P : T → V → ℝ → (Fin n → ℂ) → ℝ),
    ∀ (t : T) (z : V) (x : Hidden), mass z x ≤ 1 →
      |L t z x - P t z (mass z x) (A x)| ≤ e}

/-- We use this infimum only with a nonempty, bounded below set of budgets. -/
def risk (n : ℕ) (L : T → V → Hidden → ℝ) : ℝ := sInf (budgets n L)

def predict (v : T → V → ℝ) (W : T → ℕ → ℝ) {n : ℕ}
    (t : T) (z : V) (m : ℝ) (a : Fin n → ℂ) : ℝ :=
  m - (v t z + (measured (W t) a + W t n * residual (m - ‖z‖ ^ 2) a / 2))

variable {W : T → ℕ → ℝ} {b : T}

/-- With coordinate readings the error is at most half the omitted mass times
the largest omitted weight, at every time. -/
theorem predict_error (v : T → V → ℝ) (t : T) (hw : ∀ j, 0 ≤ W t j)
    (hm : Antitone (W t)) (n : ℕ) (z : V) (x : Hidden) :
    |loss v W t z x - predict v W t z (mass z x) (coordinates n x)| ≤
      W t n * residual (‖x‖ ^ 2) (coordinates n x) / 2 := by
  unfold loss predict mass
  rw [add_sub_cancel_left, sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, abs_sub_comm]
  exact midpoint_error hw hm n x

/-- It suffices that the first omitted weight is maximal at one requested time b. -/
theorem midpoint_attains (v : T → V → ℝ) (n : ℕ)
    (hw : ∀ t j, 0 ≤ W t j) (hm : ∀ t, Antitone (W t))
    (hb : ∀ t, W t n ≤ W b n) :
    W b n / 2 ∈ budgets n (loss v W) := by
  refine ⟨coordinates n, predict v W, fun t z x h ↦ ?_⟩
  apply (predict_error v t (hw t) (hm t) n z x).trans
  obtain ⟨_, hr, _, _⟩ := survival_interval (hw t) (hm t) n x
  have hx : ‖x‖ ^ 2 ≤ 1 := (le_add_of_nonneg_left (sq_nonneg ‖z‖)).trans h
  have hmul := mul_le_mul_of_nonneg_left (hr.trans hx) (hw t n)
  linarith [hb t]

/-- No other bounded linear readings or nonlinear predictor improve this budget.
Only the time b and the zero visible state are needed for the lower bound. -/
theorem budget_lower (v : T → V → ℝ) (n : ℕ)
    (hw : ∀ j, 0 ≤ W b j) (hm : Antitone (W b)) (ht : Tendsto (W b) atTop (𝓝 0))
    {e : ℝ} (he : e ∈ budgets n (loss v W)) :
    W b n / 2 ≤ e := by
  obtain ⟨A, P, hP⟩ := he
  apply kernel_lower_bound hw hm ht A (p := 1 - v b 0 - P b 0 1 0)
  intro x hx hA
  have hmass : mass (0 : V) x = 1 := by simp [mass, hx]
  have he := hP b 0 x hmass.le
  rw [loss, hmass, hA] at he
  rw [abs_sub_comm]
  convert he using 2
  ring

/-- The minimum is attained, even if the supremum of the predictor's errors
is only approached along escaping unit vectors. -/
theorem optimal_budget (v : T → V → ℝ) (n : ℕ)
    (hw : ∀ t j, 0 ≤ W t j) (hm : ∀ t, Antitone (W t))
    (hb : ∀ t, W t n ≤ W b n) (ht : Tendsto (W b) atTop (𝓝 0)) :
    IsLeast (budgets n (loss v W)) (W b n / 2) :=
  ⟨midpoint_attains v n hw hm hb, fun _ he ↦ budget_lower v n (hw b) (hm b) ht he⟩

theorem risk_eq (v : T → V → ℝ) (n : ℕ)
    (hw : ∀ t j, 0 ≤ W t j) (hm : ∀ t, Antitone (W t))
    (hb : ∀ t, W t n ≤ W b n) (ht : Tendsto (W b) atTop (𝓝 0)) :
    risk n (loss v W) = W b n / 2 :=
  (optimal_budget v n hw hm hb ht).csInf_eq

/-- At a single fixed delay, any decreasing nonnegative null sequence suffices. -/
theorem fixed_delay (v : V → ℝ) (n : ℕ) (hw : ∀ j, 0 ≤ w j)
    (hm : Antitone w) (ht : Tendsto w atTop (𝓝 0)) :
    risk n (loss (fun _ : Unit ↦ v) (fun _ ↦ w)) = w n / 2 :=
  risk_eq (b := ()) _ n (fun _ ↦ hw) (fun _ ↦ hm) (fun _ ↦ le_rfl) ht

/-- The list of rates counts both signs, with multiplicity. -/
def weights (time : T → ℝ) (γ : ℕ → ℝ) (t : T) (j : ℕ) : ℝ :=
  Real.exp (-2 * time t * γ j)

/-- The earliest requested time controls the entire window. No assumption is
made about the spacing or simplicity of the rates. -/
theorem exponential_budget (v : T → V → ℝ) (n : ℕ) {time : T → ℝ} {γ : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ γ j) (hm : Monotone γ) (ht : Tendsto γ atTop atTop)
    (hb : 0 < time b) (hmin : ∀ t, time b ≤ time t) :
    IsLeast (budgets n (loss v (weights time γ))) (Real.exp (-2 * time b * γ n) / 2) := by
  apply optimal_budget (b := b)
  · exact fun _ _ ↦ (Real.exp_pos _).le
  · intro t i j hij
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hm hij) (by linarith [hmin t]))
  · intro t
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith [hmin t]) (hγ n))
  · exact Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (by linarith))

/-- One extra complex reading cannot improve the risk if the next two rates tie. -/
theorem tied_rates (v : T → V → ℝ) (n : ℕ) {time : T → ℝ} {γ : ℕ → ℝ}
    (hγ : ∀ j, 0 ≤ γ j) (hm : Monotone γ) (ht : Tendsto γ atTop atTop)
    (hb : 0 < time b) (hmin : ∀ t, time b ≤ time t) (tie : γ n = γ (n + 1)) :
    risk (n + 1) (loss v (weights time γ)) = risk n (loss v (weights time γ)) := by
  unfold risk
  rw [(exponential_budget v n hγ hm ht hb hmin).csInf_eq,
    (exponential_budget v (n + 1) hγ hm ht hb hmin).csInf_eq, tie]

variable {L F : T → V → Hidden → ℝ} {δ e r : ℝ} {n : ℕ}

/-- The same measurements and prediction rule can be used for both models. -/
theorem budget_transfer
    (hδ : ∀ t z x, mass z x ≤ 1 → |F t z x - L t z x| ≤ δ)
    (he : e ∈ budgets n L) : e + δ ∈ budgets n F := by
  obtain ⟨A, P, hp⟩ := he
  refine ⟨A, P, fun t z x h ↦ ?_⟩
  apply (abs_sub_le _ (L t z x) _).trans
  rw [add_comm e]
  exact add_le_add (hδ t z x h) (hp t z x h)

/-- A uniform scalar error on the ball transfers the limiting optimum to a
two-sided bound on the finite-period infimum. The latter need not be attained. -/
theorem risk_transfer (hr : IsLeast (budgets n L) r)
    (hδ : ∀ t z x, mass z x ≤ 1 → |F t z x - L t z x| ≤ δ) :
    |risk n F - r| ≤ δ := by
  have upper := budget_transfer hδ hr.1
  have lower : r - δ ∈ lowerBounds (budgets n F) := by
    intro e he
    apply sub_le_iff_le_add.mpr
    exact hr.2 (budget_transfer (fun t z x h ↦ by
      rw [abs_sub_comm]
      exact hδ t z x h) he)
  have hl := le_csInf ⟨_, upper⟩ lower
  have hu := csInf_le ⟨_, lower⟩ upper
  unfold risk
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Measurements may change with resolution. Uniform convergence of the target
alone suffices for convergence of the optimal errors. -/
theorem risk_tendsto (hr : IsLeast (budgets n L) r)
    {family : ℕ → T → V → Hidden → ℝ} {err : ℕ → ℝ}
    (hδ : ∀ m t z x, mass z x ≤ 1 → |family m t z x - L t z x| ≤ err m)
    (ht : Tendsto err atTop (𝓝 0)) :
    Tendsto (fun m ↦ risk n (family m)) atTop (𝓝 r) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ht
  rw [Real.norm_eq_abs]
  exact risk_transfer hr (hδ m)

end

end Mhd.HallReversal.Delayed
