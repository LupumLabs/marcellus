import Navier.Stokes3Analytic.Observation.HeatDefect
import Navier.Stokes3Analytic.Reference.FinitePath

/-! Separate time partitions for the nonlinear source and the finite reference defect. -/

namespace Navier.Stokes3Analytic.Observation.HeatTerminal

open Set MeasureTheory Mild Trace HeatBilinear HeatIntegral

/-- A finite nondecreasing sequence of time nodes from zero to `T`. -/
structure Partition (T : ℝ) (n : ℕ) where
  node : ℕ → ℝ
  monotone : MonotoneOn node (Iic n)
  start : node 0 = 0
  finish : node n = T

theorem Partition.ordered {T : ℝ} {n : ℕ} (p : Partition T n) {i : ℕ} (hi : i < n) :
    p.node i ≤ p.node (i + 1) := p.monotone hi.le (Nat.succ_le_of_lt hi) (Nat.le_succ _)

theorem Partition.nonneg {T : ℝ} {n : ℕ} (p : Partition T n) : 0 ≤ T := by
  simpa only [p.start, p.finish] using p.monotone (Nat.zero_le n) (mem_Iic.mpr le_rfl) (Nat.zero_le n)

/-- The joint tangential viscous observation. -/
noncomputable def observe (nu : ℝ) (L : Lengths) (P : Patch) (z : Coeff) : EuclideanSpace ℂ (Fin 2) :=
  tangentialPart P.axis (viscous nu L P z)

private theorem summable_viscous {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} (viscosity : 0 ≤ nu)
    (finite : InH 0 L z) (solenoidal : Solenoidal L z) :
    Summable (fun l => (patchIntegral L P l * (Complex.I * nu)) • Trace.shear L P.axis l (z l)) := by
  refine Summable.of_norm_bounded (finite.mul_left (P.area * nu)) fun l => ?_
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg viscosity, weight_zero, one_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (patch_integral_norm_le L P l) viscosity)
    (norm_shear_le L P.axis l (solenoidal l)) (norm_nonneg _) (mul_nonneg P.area_nonneg viscosity)

theorem observe_sub {nu : ℝ} {L : Lengths} (P : Patch) {z w : Coeff} (viscosity : 0 ≤ nu)
    (fz : InH 0 L z) (fw : InH 0 L w) (sz : Solenoidal L z) (sw : Solenoidal L w) :
    observe nu L P (z - w) = observe nu L P z - observe nu L P w := by
  unfold observe
  rw [← map_sub, viscous, viscous, viscous, ← smul_sub,
    ← (summable_viscous P viscosity fz sz).tsum_sub (summable_viscous P viscosity fw sw)]
  apply congrArg (fun x : EuclideanSpace ℂ (Fin 3) => tangentialPart P.axis (P.sign • x))
  exact tsum_congr fun l => by rw [Pi.sub_apply, shear_sub, smul_sub]

private theorem observe_add {nu : ℝ} {L : Lengths} (P : Patch) {z w : Coeff} (viscosity : 0 ≤ nu)
    (fz : InH 0 L z) (fw : InH 0 L w) (sz : Solenoidal L z) (sw : Solenoidal L w) :
    observe nu L P (z + w) = observe nu L P z + observe nu L P w := by
  unfold observe
  rw [← map_add, viscous, viscous, viscous, ← smul_add,
    ← (summable_viscous P viscosity fz sz).tsum_add (summable_viscous P viscosity fw sw)]
  apply congrArg (fun x : EuclideanSpace ℂ (Fin 3) => tangentialPart P.axis (P.sign • x))
  apply tsum_congr
  intro l
  simp only [Pi.add_apply, Trace.shear, PiLp.add_apply, smul_add, add_smul]
  abel

private theorem observe_sum {nu : ℝ} {L : Lengths} (P : Patch) (viscosity : 0 ≤ nu) {z : ℕ → Coeff}
    (n : ℕ) (finite : ∀ i < n, InH 0 L (z i)) (solenoidal : ∀ i < n, Solenoidal L (z i)) :
    InH 0 L (∑ i ∈ Finset.range n, z i) ∧ Solenoidal L (∑ i ∈ Finset.range n, z i) ∧
      observe nu L P (∑ i ∈ Finset.range n, z i) = ∑ i ∈ Finset.range n, observe nu L P (z i) := by
  induction n with
  | zero => simp [InH, Solenoidal, observe, viscous, Trace.shear]
  | succ n ih =>
    obtain ⟨fs, ss, hsum⟩ := ih (fun i hi => finite i (hi.trans n.lt_succ_self))
      (fun i hi => solenoidal i (hi.trans n.lt_succ_self))
    have fn := finite n n.lt_succ_self
    have sn := solenoidal n n.lt_succ_self
    simp only [Finset.sum_range_succ]
    exact ⟨(moment_add fs fn).1, Local.Solenoidal.add ss sn,
      (observe_add P viscosity fs fn ss sn).trans (congrArg (· + observe nu L P (z n)) hsum)⟩

/-- Coefficientwise heat integrability on a single time interval. -/
def IntegrableOn (nu : ℝ) (L : Lengths) (T : ℝ) (f : ℝ → Coeff) (s t : ℝ) : Prop :=
  ∀ l, IntervalIntegrable (fun τ => S nu (T - τ) L (f τ) l) volume s t

theorem integrableOn_of_continuous {nu s t T : ℝ} {L : Lengths} {f : ℝ → Coeff}
    (order : s ≤ t) (cont : ∀ l, ContinuousOn (fun τ => f τ l) (Icc s t)) :
    IntegrableOn nu L T f s t := fun l => Error.integrable_heat (cont l) le_rfl order le_rfl T

private theorem integral_sub {nu s t T : ℝ} {L : Lengths} {g d : ℝ → Coeff}
    (ig : IntegrableOn nu L T g s t) (id : IntegrableOn nu L T d s t) :
    heatIntegral nu L T s t (g - d) = heatIntegral nu L T s t g - heatIntegral nu L T s t d := by
  funext l
  simp only [heatIntegral, S, Pi.sub_apply, smul_sub]
  exact intervalIntegral.integral_sub (ig l) (id l)

/-- The heat integral of a source is the sum of its integrals on any partition. -/
theorem integral_eq_sum {nu T : ℝ} {L : Lengths} {f : ℝ → Coeff} {n : ℕ} (p : Partition T n)
    (int : ∀ i < n, IntegrableOn nu L T f (p.node i) (p.node (i + 1))) :
    heatIntegral nu L T 0 T f = ∑ i ∈ Finset.range n, heatIntegral nu L T (p.node i) (p.node (i + 1)) f := by
  funext l
  rw [Finset.sum_apply]
  simpa only [heatIntegral, p.start, p.finish] using
    (intervalIntegral.sum_integral_adjacent_intervals (fun i hi => int i hi l)).symm

private theorem integrable_on_substep {nu T : ℝ} {L : Lengths} {f : ℝ → Coeff} {n m : ℕ}
    (p : Partition T n) (c : Partition T m)
    (int : ∀ i < m, IntegrableOn nu L T f (c.node i) (c.node (i + 1))) {i : ℕ} (hi : i < n) :
    IntegrableOn nu L T f (p.node i) (p.node (i + 1)) := fun l => by
  have global := IntervalIntegrable.trans_iterate (fun j hj => int j hj l)
  rw [c.start, c.finish] at global
  apply global.mono_set
  rw [uIcc_of_le (p.ordered hi), uIcc_of_le p.nonneg]
  apply Icc_subset_Icc
  · rw [← p.start]
    exact p.monotone (Nat.zero_le n) hi.le (Nat.zero_le i)
  · exact (p.monotone (Nat.succ_le_of_lt hi) (mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt hi)).trans_eq p.finish

/-- A local error Duhamel identity on each substep telescopes to the two global integrals.
The defect can be integrated on its own partition. -/
theorem terminal_eq {nu T : ℝ} {L : Lengths} {e g d : ℝ → Coeff} {n m : ℕ}
    (p : Partition T n) (c : Partition T m) (initial : e 0 = 0)
    (duhamel : ∀ i < n, Error.Duhamel nu L (p.node i) (p.node (i + 1)) e (g - d))
    (ig : ∀ i < n, IntegrableOn nu L T g (p.node i) (p.node (i + 1)))
    (id : ∀ i < m, IntegrableOn nu L T d (c.node i) (c.node (i + 1))) :
    e T = heatIntegral nu L T 0 T g - heatIntegral nu L T 0 T d := by
  let z i := S nu (T - p.node i) L (e (p.node i))
  have split (i : ℕ) (hi : i < n) :
      z (i + 1) - z i = heatIntegral nu L T (p.node i) (p.node (i + 1)) g -
        heatIntegral nu L T (p.node i) (p.node (i + 1)) d := by
    have order := p.ordered hi
    exact (duhamel_eq (duhamel i hi) ⟨le_rfl, order⟩ ⟨order, le_rfl⟩ order).trans
      (integral_sub (ig i hi) (integrable_on_substep p c id hi))
  have telescoped := Finset.sum_range_sub z n
  have base : z 0 = 0 := by
    funext l
    simp [z, p.start, initial, S]
  have last : z n = e T := by
    funext l
    simp [z, p.finish, S, heat]
  rw [base, last, sub_zero] at telescoped
  rw [← telescoped, Finset.sum_congr rfl (fun i hi => split i (Finset.mem_range.mp hi)), Finset.sum_sub_distrib,
    ← integral_eq_sum p ig, ← integral_eq_sum p (fun _ hi => integrable_on_substep p c id hi)]

/-- Add the nonlinear first-moment costs and finite defect observation costs on their own
partitions. `g` can be the negative nonlinear source in `Error.coeff_error`. -/
theorem terminal_le {nu T : ℝ} {L : Lengths} (P : Patch) {e g d : ℝ → Coeff} {n m : ℕ}
    (p : Partition T n) (c : Partition T m) (viscosity : 0 ≤ nu) (initial : e 0 = 0)
    (duhamel : ∀ i < n, Error.Duhamel nu L (p.node i) (p.node (i + 1)) e (g - d))
    (ig : ∀ i < n, IntegrableOn nu L T g (p.node i) (p.node (i + 1)))
    (id : ∀ i < m, IntegrableOn nu L T d (c.node i) (c.node (i + 1))) {G D : ℕ → ℝ}
    (nonlinear : ∀ i < n, let z := heatIntegral nu L T (p.node i) (p.node (i + 1)) g
      InH 0 L z ∧ Solenoidal L z ∧ H 0 L z ≤ G i)
    (defect : ∀ i < m, let z := heatIntegral nu L T (c.node i) (c.node (i + 1)) d
      InH 0 L z ∧ Solenoidal L z ∧ ‖observe nu L P z‖ ≤ D i) :
    ‖observe nu L P (e T)‖ ≤ P.area * nu * (∑ i ∈ Finset.range n, G i) + ∑ i ∈ Finset.range m, D i := by
  let a i := heatIntegral nu L T (p.node i) (p.node (i + 1)) g
  let b i := heatIntegral nu L T (c.node i) (c.node (i + 1)) d
  obtain ⟨fa, sa, obs_a⟩ := observe_sum (z := a) P viscosity n (fun i hi => (nonlinear i hi).1)
    (fun i hi => (nonlinear i hi).2.1)
  obtain ⟨fb, sb, obs_b⟩ := observe_sum (z := b) P viscosity m (fun i hi => (defect i hi).1)
    (fun i hi => (defect i hi).2.1)
  rw [terminal_eq p c initial duhamel ig id, integral_eq_sum p ig, integral_eq_sum c id]
  change ‖observe nu L P ((∑ i ∈ Finset.range n, a i) - ∑ i ∈ Finset.range m, b i)‖ ≤ _
  rw [observe_sub P viscosity fa fb sa sb, obs_a, obs_b, Finset.mul_sum]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ((norm_sum_le _ _).trans ?_))
  · apply Finset.sum_le_sum
    intro i hi
    obtain ⟨finite, solenoidal, moment⟩ := nonlinear i (Finset.mem_range.mp hi)
    exact (norm_tangentialPart_le P.axis _).trans ((viscous_le_moment P viscosity finite solenoidal).trans
      (mul_le_mul_of_nonneg_left moment (mul_nonneg P.area_nonneg viscosity)))
  · exact Finset.sum_le_sum fun i hi => (defect i (Finset.mem_range.mp hi)).2.2

/-- Discharge a nonlinear substep cost by integrating a pointwise first-moment majorant. -/
theorem nonlinear_control {nu s t T G : ℝ} {L : Lengths} {g : ℝ → Coeff} {M : ℝ → ℝ}
    (order : s ≤ t) (cont : ∀ l, ContinuousOn (fun τ => g τ l) (Icc s t))
    (solenoidal : ∀ τ ∈ Icc s t, Solenoidal L (g τ)) (majorant : IntervalIntegrable M volume s t)
    (bound : ∀ τ ∈ Icc s t, InH 0 L (S nu (T - τ) L (g τ)) ∧ H 0 L (S nu (T - τ) L (g τ)) ≤ M τ)
    (cost : (∫ τ in s..t, M τ) ≤ G) :
    let z := heatIntegral nu L T s t g
    InH 0 L z ∧ Solenoidal L z ∧ H 0 L z ≤ G := by
  obtain ⟨finite, moment⟩ := moment_le order (integrableOn_of_continuous order cont) majorant bound
  exact ⟨finite, HeatDefect.heatIntegral_solenoidal order cont solenoidal, moment.trans cost⟩

/-- Discharge a Hermite cell cost with the finite modewise defect estimate. -/
theorem defect_control {nu s t T D : ℝ} {L : Lengths} (P : Patch) (J : Finset Mode)
    {d : ℝ → Coeff} {lo hi W B E : Mode → ℝ} (viscosity : 0 ≤ nu) (order : s ≤ t) (terminal : t ≤ T)
    (cont : ∀ l, ContinuousOn (fun τ => d τ l) (Icc s t)) (solenoidal : ∀ τ ∈ Icc s t, Solenoidal L (d τ))
    (support : ∀ τ ∈ Icc s t, ∀ l ∉ J, d τ l = 0)
    (lower : ∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) (upper : ∀ l ∈ J, ‖kappa L l‖ ≤ hi l)
    (patch : ∀ l ∈ J, ‖patchIntegral L P l‖ ≤ W l) (defect : ∀ τ ∈ Icc s t, ∀ l ∈ J, ‖d τ l‖ ≤ B l)
    (decay : ∀ l ∈ J, Real.exp (-(nu * lo l ^ 2 * (T - t))) ≤ E l)
    (cost : (nu * ∑ l ∈ J, W l * hi l * B l * E l * HeatDefect.cellFactor (nu * lo l ^ 2) (t - s)) ≤ D) :
    let z := heatIntegral nu L T s t d
    InH 0 L z ∧ Solenoidal L z ∧ ‖observe nu L P z‖ ≤ D := by
  have finite : Reference.FinitePath.OnCarrier J (heatIntegral nu L T s t d) :=
    fun _ hl => HeatDefect.heatIntegral_eq_zero_off order support hl
  exact ⟨Reference.FinitePath.inH finite 0 L, HeatDefect.heatIntegral_solenoidal order cont solenoidal,
    (HeatDefect.tangential_le P J viscosity order terminal cont solenoidal support lower upper patch defect decay).trans cost⟩

end Navier.Stokes3Analytic.Observation.HeatTerminal

/-- info: 'Navier.Stokes3Analytic.Observation.HeatTerminal.observe_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatTerminal.observe_sub

/-- info: 'Navier.Stokes3Analytic.Observation.HeatTerminal.terminal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatTerminal.terminal_eq

/-- info: 'Navier.Stokes3Analytic.Observation.HeatTerminal.terminal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatTerminal.terminal_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatTerminal.nonlinear_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatTerminal.nonlinear_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatTerminal.defect_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatTerminal.defect_control
