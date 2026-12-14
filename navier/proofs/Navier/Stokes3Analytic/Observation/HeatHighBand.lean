import Navier.Stokes3Analytic.Observation.HeatMixedColumnTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Actual high-output error mass, full finite histories, and simultaneous band prices. -/

namespace Navier.Stokes3Analytic.Observation.HeatHighBand

open Set MeasureTheory Bilinear Mild Local Trace Pressure
open HeatIntegral HeatTerminal HeatRow HeatSignedCollar HeatMixedColumn HeatMixedColumnTime
open Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

/-- Equality with the physical cutoff belongs to the low band. -/
def highWeight (L : Lengths) (F : ℝ) (l : Mode) : ℝ := if F < ‖kappa L l‖ then 1 else 0

def mass (L : Lengths) (F : ℝ) (z : Coeff) : ℝ := ∑' l, highWeight L F l * ‖z l‖

theorem highWeight_nonneg (L : Lengths) (F : ℝ) (l : Mode) : 0 ≤ highWeight L F l := by
  unfold highWeight
  split_ifs <;> norm_num

theorem highWeight_le_one (L : Lengths) (F : ℝ) (l : Mode) : highWeight L F l ≤ 1 := by
  unfold highWeight
  split_ifs <;> norm_num

theorem mass_nonneg (L : Lengths) (F : ℝ) (z : Coeff) : 0 ≤ mass L F z :=
  tsum_nonneg fun l => mul_nonneg (highWeight_nonneg L F l) (norm_nonneg _)

theorem mass_summable {L : Lengths} {F : ℝ} {z : Coeff} (finite : InX 0 L z) :
    Summable (fun l => highWeight L F l * ‖z l‖) :=
  (summable_norm finite).of_nonneg_of_le
    (fun l => mul_nonneg (highWeight_nonneg L F l) (norm_nonneg _))
    (fun l => mul_le_of_le_one_left (norm_nonneg _) (highWeight_le_one L F l))

theorem mass_le_total {L : Lengths} {F : ℝ} {z : Coeff} (finite : InX 0 L z) :
    mass L F z ≤ normRho 0 L z := by
  simpa only [mass, normRho, weight_zero, one_mul] using
    (mass_summable (F := F) finite).tsum_le_tsum
      (fun l => mul_le_of_le_one_left (norm_nonneg _) (highWeight_le_one L F l))
      (summable_norm finite)

theorem mass_neg (L : Lengths) (F : ℝ) (z : Coeff) : mass L F (-z) = mass L F z := by
  simp only [mass, Pi.neg_apply, norm_neg]

theorem mass_add {L : Lengths} {F : ℝ} {x y : Coeff}
    (fx : Summable (fun l => highWeight L F l * ‖x l‖))
    (fy : Summable (fun l => highWeight L F l * ‖y l‖)) :
    Summable (fun l => highWeight L F l * ‖(x + y) l‖) ∧
      mass L F (x + y) ≤ mass L F x + mass L F y :=
  HeatQuadraticPair.weighted_add (highWeight_nonneg L F) fx fy

theorem mass_sub {L : Lengths} {F : ℝ} {x y : Coeff}
    (fx : Summable (fun l => highWeight L F l * ‖x l‖))
    (fy : Summable (fun l => highWeight L F l * ‖y l‖)) :
    Summable (fun l => highWeight L F l * ‖(x - y) l‖) ∧
      mass L F (x - y) ≤ mass L F x + mass L F y := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, norm_neg, mass_neg] using
    mass_add fx (show Summable (fun l => highWeight L F l * ‖(-y) l‖) by
      simpa only [Pi.neg_apply, norm_neg] using fy)

/-- Inherited high mass is damped from its actual original time. -/
theorem mass_heat_le {L : Lengths} {F nu lag : ℝ} {z : Coeff}
    (cutoff : 0 ≤ F) (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (finite : InX 0 L z) :
    mass L F (S nu lag L z) ≤ Real.exp (-(nu * F ^ 2 * lag)) * mass L F z := by
  have point (l : Mode) : highWeight L F l * ‖S nu lag L z l‖ ≤
      Real.exp (-(nu * F ^ 2 * lag)) * (highWeight L F l * ‖z l‖) := by
    by_cases high : F < ‖kappa L l‖
    · simp only [highWeight, if_pos high, one_mul, norm_S]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have square := pow_le_pow_left₀ cutoff high.le 2
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left square viscosity) time]
    · simp [highWeight, high]
  have majorant := (mass_summable (F := F) finite).mul_left (Real.exp (-(nu * F ^ 2 * lag)))
  have member := majorant.of_nonneg_of_le
    (fun l => mul_nonneg (highWeight_nonneg L F l) (norm_nonneg _)) point
  exact (member.tsum_le_tsum point majorant).trans_eq tsum_mul_left

/-- Suppliers bound every eligible physical output, including outputs beyond any table. -/
structure TailKernel (nu F : ℝ) (k : ℝ → ℝ) : Prop where
  nonneg : ∀ lag, 0 < lag → 0 ≤ k lag
  bound : ∀ lag, 0 < lag → ∀ q, F < q →
    q * Real.exp (-(nu * q ^ 2 * lag)) ≤ k lag

def smoothingKernel (nu lag : ℝ) : ℝ := (2 * Real.exp 1 * nu * lag) ^ (-1 / 2 : ℝ)

theorem smoothingKernel_valid {nu F : ℝ} (viscosity : 0 < nu) :
    TailKernel nu F (smoothingKernel nu) where
  nonneg := fun _ _ => Real.rpow_nonneg (by positivity) _
  bound := fun _ time q _ => smoothing viscosity time q

/-- Beyond the heat peak, the endpoint frequency bounds every larger output. -/
theorem tail_endpoint_le {nu F lag q : ℝ} (cutoff : 0 ≤ F)
    (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (peak : 1 ≤ 2 * nu * lag * F ^ 2)
    (high : F ≤ q) :
    q * Real.exp (-(nu * q ^ 2 * lag)) ≤ F * Real.exp (-(nu * F ^ 2 * lag)) := by
  let f (x : ℝ) := x * Real.exp (-(nu * x ^ 2 * lag))
  have derivative (x : ℝ) : HasDerivAt f
      (Real.exp (-(nu * x ^ 2 * lag)) * (1 - 2 * nu * lag * x ^ 2)) x := by
    convert! (hasDerivAt_id x).mul
      ((Real.hasDerivAt_exp _).comp x ((((hasDerivAt_id x).pow 2).const_mul nu).mul_const lag).neg) using 1
    simp [id]
    ring
  have decreasing : AntitoneOn f (Ici F) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici F)
      (fun x _ => (derivative x).continuousAt.continuousWithinAt)
      (fun x _ => (derivative x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(derivative x).deriv]
    have square := pow_le_pow_left₀ cutoff (show F ≤ x from interior_subset hx) 2
    have h := mul_le_mul_of_nonneg_left square (by positivity : 0 ≤ 2 * nu * lag)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  exact decreasing (mem_Ici.mpr le_rfl) (mem_Ici.mpr high) high

def tailKernel (nu F lag : ℝ) : ℝ :=
  if 1 ≤ 2 * nu * lag * F ^ 2 then F * Real.exp (-(nu * F ^ 2 * lag))
  else smoothingKernel nu lag

theorem tailKernel_valid {nu F : ℝ} (cutoff : 0 ≤ F) (viscosity : 0 < nu) :
    TailKernel nu F (tailKernel nu F) where
  nonneg := by
    intro lag time
    unfold tailKernel
    split_ifs
    · exact mul_nonneg cutoff (Real.exp_pos _).le
    · exact (smoothingKernel_valid (F := F) viscosity).nonneg lag time
  bound := by
    intro lag time q high
    unfold tailKernel
    split_ifs with peak
    · exact tail_endpoint_le cutoff viscosity.le time.le peak high.le
    · exact smoothing viscosity time q

/-- The high-output nonlinear source uses the same ordered-pair half-factor. -/
theorem nonlinear_mass_le {L : Lengths} {v e : Coeff} {nu lag F K V r : ℝ}
    (sv : Solenoidal L v) (se : Solenoidal L e) (fv : InX 0 L v) (fe : InX 0 L e)
    (knonneg : 0 ≤ K)
    (kernel : ∀ l, F < ‖kappa L l‖ → ‖kappa L l‖ * heat nu lag L l ≤ K)
    (velocity : normRho 0 L v ≤ V) (radius : normRho 0 L e ≤ r) :
    Summable (fun l => highWeight L F l *
      ‖S nu lag L (-(B L e e + B L e v + B L v e)) l‖) ∧
      mass L F (S nu lag L (-(B L e e + B L e v + B L v e))) ≤
        K * (V * r + r ^ 2 / 2) := by
  let c l := highWeight L F l * heat nu lag L l
  have nonneg (l : Mode) : 0 ≤ c l :=
    mul_nonneg (highWeight_nonneg L F l) (heat_pos _ _ _ _).le
  have bound (l : Mode) : c l * ‖kappa L l‖ ≤ K := by
    by_cases high : F < ‖kappa L l‖
    · simpa only [c, highWeight, if_pos high, one_mul, mul_comm] using kernel l high
    · simpa only [c, highWeight, if_neg high, zero_mul] using knonneg
  have result := HeatQuadraticPair.nonlinear_multiplier sv se fv fe nonneg knonneg bound velocity radius
  simpa only [c, mass, norm_S, mul_assoc] using result

/-- No kernel assertion is made at zero lag. -/
theorem nonlinear_integral_mass_le {L : Lengths} {nu F b c T : ℝ}
    (v : FinitePiece L) {u : ℝ → Coeff} {V r k : ℝ → ℝ}
    (start : 0 ≤ b) (order : b ≤ c) (finish : c ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (kernel : TailKernel nu F k)
    (velocity : ∀ᵐ t ∂volume.restrict (Icc b c), normRho 0 L (v.value t) ≤ V t)
    (radius : ∀ᵐ t ∂volume.restrict (Icc b c), normRho 0 L (u t - v.value t) ≤ r t)
    (majorant : IntervalIntegrable (fun t => k (T - t) * (V t * r t + r t ^ 2 / 2)) volume b c) :
    Summable (fun l => highWeight L F l *
      ‖heatIntegral nu L T b c (HeatReference.nonlinear L u v.value) l‖) ∧
      mass L F (heatIntegral nu L T b c (HeatReference.nonlinear L u v.value)) ≤
        ∫ t in b..c, k (T - t) * (V t * r t + r t ^ 2 / 2) := by
  have inside : Icc b c ⊆ Icc 0 T := Icc_subset_Icc start finish
  apply weighted_integral_le_ae order (highWeight_nonneg L F)
    (integrableOn_of_continuous order
      (fun l => (v.continuousOn_nonlinear path solenoidal l).mono inside)) majorant
  filter_upwards [velocity, radius, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (volume.ae_ne T)] with t hv hr ht unequal
  have lag : 0 < T - t := sub_pos.mpr (lt_of_le_of_ne (ht.2.trans finish) unequal)
  exact nonlinear_mass_le (v.solenoidal t)
    (Mild.Solenoidal.sub (solenoidal t (inside ht)) (v.solenoidal t))
    (inX (v.finite t) 0 L) ((path.inX (inside ht)).sub (inX (v.finite t) 0 L))
    (kernel.nonneg _ lag) (fun l high => kernel.bound _ lag _ high) hv hr

/-- Complete finite actual defects may be proved to have zero high projection. -/
theorem mass_zero_of_carrier {L : Lengths} {F : ℝ} {J : Finset Mode} {z : Coeff}
    (support : OnCarrier J z) (low : ∀ l ∈ J, ‖kappa L l‖ ≤ F) : mass L F z = 0 := by
  have zero : (fun l => highWeight L F l * ‖z l‖) = 0 := by
    funext l
    by_cases member : l ∈ J
    · simp [highWeight, not_lt.mpr (low l member)]
    · simp [support l member]
  rw [mass, zero]
  exact _root_.tsum_zero

/-- The outgoing trace at node n is explicit, also for the empty history n=0.
Only cells i<n evolve; the seam from piece i to piece (i+1) is always retained. -/
structure History (L : Lengths) (T : ℝ) (n : ℕ) where
  node : ℕ → ℝ
  monotone : Monotone node
  initial : node 0 = 0
  terminal : node n = T
  piece : ℕ → FinitePiece L

def History.jump {L : Lengths} {T : ℝ} {n : ℕ} (p : History L T n) (i : ℕ) : Coeff :=
  seam (p.piece i) (p.piece (i + 1)) (p.node (i + 1))

/-- A history with no terminal reference change proves equality of its two
terminal traces. The outgoing piece is never chosen by a fallback index. -/
theorem History.jump_zero {L : Lengths} {T : ℝ} {n i : ℕ} (p : History L T n)
    (same : (p.piece (i + 1)).value (p.node (i + 1)) =
      (p.piece i).value (p.node (i + 1))) : p.jump i = 0 := by
  simp only [History.jump, seam, same, sub_self]

private theorem integral_sub {nu T a b : ℝ} {L : Lengths} {f g : ℝ → Coeff}
    (hf : HeatTerminal.IntegrableOn nu L T f a b)
    (hg : HeatTerminal.IntegrableOn nu L T g a b) :
    heatIntegral nu L T a b (f - g) =
      heatIntegral nu L T a b f - heatIntegral nu L T a b g := by
  funext l
  simp only [heatIntegral, S, Pi.sub_apply, smul_sub]
  exact intervalIntegral.integral_sub (hf l) (hg l)

/-- Transport at every cell uses one original path, force and physical clock. -/
theorem History.transport {L : Lengths} {nu T : ℝ} {U : Coeff} {n : ℕ}
    (p : History L T n) {u : ℝ → Coeff} {i : ℕ} (cell : i < n)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t) :
    S nu (T - p.node (i + 1)) L (u (p.node (i + 1)) - (p.piece (i + 1)).value (p.node (i + 1))) =
      S nu (T - p.node i) L (u (p.node i) - (p.piece i).value (p.node i)) +
      heatIntegral nu L T (p.node i) (p.node (i + 1))
        (HeatReference.nonlinear L u (p.piece i).value) -
      heatIntegral nu L T (p.node i) (p.node (i + 1)) ((p.piece i).defect nu U) -
      S nu (T - p.node (i + 1)) L (p.jump i) := by
  have start : 0 ≤ p.node i := by simpa only [p.initial] using p.monotone (Nat.zero_le i)
  have order := p.monotone (Nat.le_succ i)
  have finish : p.node (i + 1) ≤ T := by simpa only [p.terminal] using p.monotone (Nat.succ_le_of_lt cell)
  have inside : Icc (p.node i) (p.node (i + 1)) ⊆ Icc 0 T := Icc_subset_Icc start finish
  have ni := integrableOn_of_continuous (nu := nu) (L := L) (T := T) order
    (fun l => ((p.piece i).continuousOn_nonlinear path solenoidal l).mono inside)
  have di := integrableOn_of_continuous (nu := nu) (L := L) (T := T) order
    (fun l => ((p.piece i).continuousOn_defect nu U T l).mono inside)
  have identity := HeatIntegral.duhamel_eq (T := T)
    ((p.piece i).error_duhamel start finish path solenoidal evolution)
    ⟨le_rfl, order⟩ ⟨order, le_rfl⟩ order
  rw [integral_sub ni di] at identity
  have seamEq := error_seam (p.piece i) (p.piece (i + 1)) (p.node (i + 1)) u
  rw [seamEq]
  ext l j
  have coord := congrArg (fun z : Coeff => z l j) identity
  simp only [S, Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, mul_sub, History.jump] at coord ⊢
  linear_combination coord

/-- All n original cells contribute. Initial, actual defect and seam debts are explicit. -/
theorem History.mass_le {L : Lengths} {nu F T : ℝ} {U : Coeff} {n : ℕ}
    (p : History L T n) {u : ℝ → Coeff} {N D J : ℕ → ℝ}
    (viscosity : 0 ≤ nu) (path : PathIn 0 L T u)
    (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (nonlinear : ∀ i < n,
      Summable (fun l => highWeight L F l * ‖heatIntegral nu L T (p.node i) (p.node (i + 1))
        (HeatReference.nonlinear L u (p.piece i).value) l‖) ∧
      mass L F (heatIntegral nu L T (p.node i) (p.node (i + 1))
        (HeatReference.nonlinear L u (p.piece i).value)) ≤ N i)
    (defect : ∀ i < n,
      Summable (fun l => highWeight L F l * ‖heatIntegral nu L T (p.node i) (p.node (i + 1))
        ((p.piece i).defect nu U) l‖) ∧
      mass L F (heatIntegral nu L T (p.node i) (p.node (i + 1)) ((p.piece i).defect nu U)) ≤ D i)
    (seams : ∀ i < n, mass L F (S nu (T - p.node (i + 1)) L (p.jump i)) ≤ J i) :
    mass L F (u T - (p.piece n).value T) ≤
      mass L F (S nu T L (u 0 - (p.piece 0).value 0)) +
        ∑ i ∈ Finset.range n, (N i + D i + J i) := by
  have inside (i : ℕ) (hi : i ≤ n) : p.node i ∈ Icc 0 T :=
    ⟨by simpa only [p.initial] using p.monotone (Nat.zero_le i),
      by simpa only [p.terminal] using p.monotone hi⟩
  have incoming (i : ℕ) (hi : i ≤ n) :
      Summable (fun l => highWeight L F l *
        ‖S nu (T - p.node i) L (u (p.node i) - (p.piece i).value (p.node i)) l‖) :=
    mass_summable ((normRho_S_le viscosity (sub_nonneg.mpr (inside i hi).2)
      ((path.inX (inside i hi)).sub (inX ((p.piece i).finite _) 0 L))).1)
  have seamFinite (i : ℕ) (hi : i < n) :
      Summable (fun l => highWeight L F l * ‖S nu (T - p.node (i + 1)) L (p.jump i) l‖) :=
    mass_summable ((normRho_S_le viscosity (sub_nonneg.mpr (inside (i + 1) (Nat.succ_le_of_lt hi)).2)
      ((inX ((p.piece (i + 1)).finite _) 0 L).sub (inX ((p.piece i).finite _) 0 L))).1)
  have accumulated : ∀ m ≤ n,
      mass L F (S nu (T - p.node m) L (u (p.node m) - (p.piece m).value (p.node m))) ≤
        mass L F (S nu T L (u 0 - (p.piece 0).value 0)) +
          ∑ i ∈ Finset.range m, (N i + D i + J i) := by
    intro m
    induction m with
    | zero => intro _; simp [p.initial]
    | succ m induction =>
      intro hm
      have cell : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      obtain ⟨fn, bn⟩ := nonlinear m cell
      obtain ⟨fd, bd⟩ := defect m cell
      obtain ⟨fa, ba⟩ := mass_add (incoming m (Nat.le_of_succ_le hm)) fn
      obtain ⟨fb, bb⟩ := mass_sub fa fd
      have bc := (mass_sub fb (seamFinite m cell)).2
      rw [p.transport cell path solenoidal evolution]
      have bound := bc.trans (add_le_add bb le_rfl)
      have old := induction (Nat.le_of_succ_le hm)
      rw [Finset.sum_range_succ]
      exact bound.trans (by linarith only [ba, bn, bd, seams m cell, old])
  have result := accumulated n le_rfl
  have heat_zero (z : Coeff) : S nu 0 L z = z := by
    funext l
    simp [S, heat]
  simpa only [p.terminal, sub_self, heat_zero] using result

/-- The carrier contains the force, value, rate, and every quadratic output. -/
def defectCarrier {L : Lengths} (force : Finset Mode) (v : FinitePiece L) : Finset Mode :=
  let C := force ∪ v.carrier
  C ∪ Reference.Residual.sumCarrier C C

theorem defect_onCarrier {L : Lengths} {U : Coeff} {force : Finset Mode}
    (v : FinitePiece L) (finite : OnCarrier force U) (nu t : ℝ) :
    OnCarrier (defectCarrier force v) (v.defect nu U t) := by
  exact Reference.Residual.actual_onCarrier
    (finite.mono Finset.subset_union_left)
    ((v.finite t).mono Finset.subset_union_right)
    ((v.finite_rate t).mono Finset.subset_union_right) nu L

theorem defect_integral_onCarrier {L : Lengths} {U : Coeff} {force : Finset Mode}
    (v : FinitePiece L) (finite : OnCarrier force U) (nu T a b : ℝ) (order : a ≤ b) :
    OnCarrier (defectCarrier force v) (heatIntegral nu L T a b (v.defect nu U)) := by
  intro l outside
  exact HeatDefect.heatIntegral_eq_zero_off order
    (fun t _ => defect_onCarrier v finite nu t) outside

/-- A zero high-defect price must cover the complete actual defect carrier. -/
theorem defect_integral_mass_zero {L : Lengths} {U : Coeff} {force : Finset Mode} {F : ℝ}
    (v : FinitePiece L) (finite : OnCarrier force U) (nu T a b : ℝ) (order : a ≤ b)
    (low : ∀ l ∈ defectCarrier force v, ‖kappa L l‖ ≤ F) :
    mass L F (heatIntegral nu L T a b (v.defect nu U)) = 0 :=
  mass_zero_of_carrier (defect_integral_onCarrier v finite nu T a b order) low

/-- A full-history allowance from the actual error equations. The sums retain
known high defect and seam mass until separate proofs set them to zero. -/
theorem History.allowance {L : Lengths} {nu F T : ℝ} {U : Coeff} {n : ℕ}
    (p : History L T n) {u : ℝ → Coeff} {force : Finset Mode} {V r : ℕ → ℝ → ℝ} {k : ℝ → ℝ}
    (cutoff : 0 ≤ F) (viscosity : 0 ≤ nu) (finite : OnCarrier force U)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (kernel : TailKernel nu F k)
    (velocity : ∀ i < n, ∀ᵐ t ∂volume.restrict (Icc (p.node i) (p.node (i + 1))),
      normRho 0 L ((p.piece i).value t) ≤ V i t)
    (radius : ∀ i < n, ∀ᵐ t ∂volume.restrict (Icc (p.node i) (p.node (i + 1))),
      normRho 0 L (u t - (p.piece i).value t) ≤ r i t)
    (majorant : ∀ i < n, IntervalIntegrable
      (fun t => k (T - t) * (V i t * r i t + r i t ^ 2 / 2)) volume (p.node i) (p.node (i + 1))) :
    mass L F (u T - (p.piece n).value T) ≤
      Real.exp (-(nu * F ^ 2 * T)) * mass L F (u 0 - (p.piece 0).value 0) +
      ∑ i ∈ Finset.range n,
        ((∫ t in (p.node i)..(p.node (i + 1)), k (T - t) * (V i t * r i t + r i t ^ 2 / 2)) +
          mass L F (heatIntegral nu L T (p.node i) (p.node (i + 1)) ((p.piece i).defect nu U)) +
          Real.exp (-(nu * F ^ 2 * (T - p.node (i + 1)))) * mass L F (p.jump i)) := by
  have Tnonneg : 0 ≤ T := by simpa only [p.initial, p.terminal] using p.monotone (Nat.zero_le n)
  have inside (i : ℕ) (hi : i ≤ n) : p.node i ∈ Icc 0 T :=
    ⟨by simpa only [p.initial] using p.monotone (Nat.zero_le i),
      by simpa only [p.terminal] using p.monotone hi⟩
  have controlled := p.mass_le viscosity path solenoidal evolution
    (N := fun i => ∫ t in (p.node i)..(p.node (i + 1)),
      k (T - t) * (V i t * r i t + r i t ^ 2 / 2))
    (D := fun i => mass L F (heatIntegral nu L T (p.node i) (p.node (i + 1)) ((p.piece i).defect nu U)))
    (J := fun i => Real.exp (-(nu * F ^ 2 * (T - p.node (i + 1)))) * mass L F (p.jump i))
    (fun i hi => nonlinear_integral_mass_le (p.piece i) (inside i (Nat.le_of_lt hi)).1
      (p.monotone (Nat.le_succ i)) (inside (i + 1) (Nat.succ_le_of_lt hi)).2
      path solenoidal kernel (velocity i hi) (radius i hi) (majorant i hi))
    (fun i _ => ⟨mass_summable (inX (defect_integral_onCarrier (p.piece i) finite nu T
      (p.node i) (p.node (i + 1)) (p.monotone (Nat.le_succ i))) 0 L), le_rfl⟩)
    (fun i hi => mass_heat_le cutoff viscosity
      (sub_nonneg.mpr (inside (i + 1) (Nat.succ_le_of_lt hi)).2)
      ((inX ((p.piece (i + 1)).finite _) 0 L).sub (inX ((p.piece i).finite _) 0 L)))
  exact controlled.trans (add_le_add
    (mass_heat_le cutoff viscosity Tnonneg
      ((path.inX ⟨le_rfl, Tnonneg⟩).sub (inX ((p.piece 0).finite 0) 0 L))) le_rfl)

/-- One actual mixed charge under simultaneous total and high mass caps. -/
def bandPrice (r h A E : ℝ) : ℝ := r * A + min h r * max (E - A) 0

theorem mixed_pairing_le_bands {L : Lengths} {Λ : AddSubgroup Mode} {h v e : Coeff}
    {J : Finset Mode} {nu lag F K r H A E : ℝ}
    (sv : Solenoidal L v) (se : Solenoidal L e) (mean : MeanZero e)
    (supported : Lattice.Supported Λ e) (support : OnCarrier J v) (finite : InX 0 L e)
    (derivative : DerivativeBound L h nu lag K) (anonneg : 0 ≤ A)
    (low : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ ≤ F → ‖column L h v nu lag J j‖ ≤ A)
    (high : ∀ j ∈ Λ, j ≠ 0 → F < ‖kappa L j‖ → ‖column L h v nu lag J j‖ ≤ E)
    (total : normRho 0 L e ≤ r) (band : mass L F e ≤ H) :
    ‖pairing h (S nu lag L (B L v e + B L e v))‖ ≤ bandPrice r H A E := by
  rw [mixed_pairing_eq sv se mean support finite derivative]
  let d := max (E - A) 0
  have dnonneg : 0 ≤ d := le_max_right _ _
  have majorant : Summable (fun j => A * ‖e j‖ + d * (highWeight L F j * ‖e j‖)) :=
    ((summable_norm finite).mul_left A).add ((mass_summable finite).mul_left d)
  have term (j : Mode) : ‖contract (column L h v nu lag J j) (e j)‖ ≤
      A * ‖e j‖ + d * (highWeight L F j * ‖e j‖) := by
    by_cases member : j ∈ Λ
    · by_cases zero : j = 0
      · simp [zero, show e 0 = 0 from mean, contract]
      · by_cases eligible : F < ‖kappa L j‖
        · simp only [highWeight, if_pos eligible, one_mul, ← add_mul]
          exact (norm_contract _ _).trans (mul_le_mul_of_nonneg_right
            ((high j member zero eligible).trans (by dsimp only [d]; linarith [le_max_left (E - A) 0]))
            (norm_nonneg _))
        · simp only [highWeight, if_neg eligible, zero_mul, mul_zero, add_zero]
          exact (norm_contract _ _).trans (mul_le_mul_of_nonneg_right
            (low j member zero (le_of_not_gt eligible)) (norm_nonneg _))
    · simp [supported j member, contract]
  have bound := tsum_of_norm_bounded majorant.hasSum term
  have sum : (∑' j, (A * ‖e j‖ + d * (highWeight L F j * ‖e j‖))) =
      A * normRho 0 L e + d * mass L F e := by
    rw [Summable.tsum_add ((summable_norm finite).mul_left A) ((mass_summable finite).mul_left d),
      tsum_mul_left, tsum_mul_left]
    simp only [mass, normRho, weight_zero, one_mul]
  rw [sum] at bound
  have highCap : mass L F e ≤ min H r := le_min band ((mass_le_total finite).trans total)
  exact bound.trans (by
    dsimp only [bandPrice]
    have first := mul_le_mul_of_nonneg_left total anonneg
    have second := mul_le_mul_of_nonneg_left highCap dnonneg
    dsimp only [d] at second
    nlinarith only [first, second])

/-- Band prices constrain actual error mass, rather than uniform column norms. -/
structure BandCell {L : Lengths} (Λ : AddSubgroup Mode) (h : Coeff)
    (nu F T b c : ℝ) (u : ℝ → Coeff) (v : FinitePiece L) where
  legality : RowCell ⊤ h nu T b c u v
  lowPrice : ℝ → ℝ
  highPrice : ℝ → ℝ
  highCap : ℝ → ℝ
  supported : ∀ᵐ t ∂volume.restrict (Icc b c), Lattice.Supported Λ (u t - v.value t)
  low_nonneg : ∀ᵐ t ∂volume.restrict (Icc b c), 0 ≤ lowPrice t
  high_bound : ∀ᵐ t ∂volume.restrict (Icc b c), mass L F (u t - v.value t) ≤ highCap t
  low : ∀ᵐ t ∂volume.restrict (Icc b c), ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ ≤ F →
    ‖column L h (v.value t) nu (T - t) v.carrier j‖ ≤ lowPrice t
  high : ∀ᵐ t ∂volume.restrict (Icc b c), ∀ j ∈ Λ, j ≠ 0 → F < ‖kappa L j‖ →
    ‖column L h (v.value t) nu (T - t) v.carrier j‖ ≤ highPrice t
  integrable : IntervalIntegrable (fun t =>
    bandPrice (legality.radius t) (highCap t) (lowPrice t) (highPrice t) +
      legality.derivativePrice t * legality.radius t ^ 2 / 2) volume b c

def BandCell.toSharp {L : Lengths} {Λ : AddSubgroup Mode} {h : Coeff} {nu F T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : BandCell Λ h nu F T b c u v)
    (start : 0 ≤ b) (finish : c ≤ T) (path : PathIn 0 L T u)
    (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t)) : SharpCell h nu T b c u v where
  legality := cell.legality
  mixedBudget := fun t => bandPrice (cell.legality.radius t) (cell.highCap t) (cell.lowPrice t) (cell.highPrice t)
  integrable := cell.integrable
  mixed_bound := by
    have inside : Icc b c ⊆ Icc 0 T := Icc_subset_Icc start finish
    filter_upwards [cell.legality.radius_bound, cell.legality.mean, cell.supported,
      cell.low_nonneg, cell.high_bound, cell.low, cell.high,
      cell.legality.derivative_nonneg, cell.legality.derivative, ae_restrict_mem measurableSet_Icc]
      with t hr hm hs ha hb hl hh hk hd ht
    exact mixed_pairing_le_bands (v.solenoidal t)
      (Mild.Solenoidal.sub (solenoidal t (inside ht)) (v.solenoidal t)) hm hs (v.finite t)
      ((path.inX (inside ht)).sub (inX (v.finite t) 0 L))
      (derivativeBound_of_multiplier hk hd) ha hl hh hr hb

/-- An extra zero entry makes the finite cumulative maximum total even when
there are no history cells or no cells have started. -/
def cumulativeEntry {n : ℕ} (node amplitude : Fin n → ℝ) (t : ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some i => if node i ≤ t then max (amplitude i) 0 else 0

def cumulativeEnvelope {n : ℕ} (node amplitude : Fin n → ℝ) (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Option (Fin n))).sup' Finset.univ_nonempty (cumulativeEntry node amplitude t)

theorem cumulativeEnvelope_nonneg {n : ℕ} (node amplitude : Fin n → ℝ) (t : ℝ) :
    0 ≤ cumulativeEnvelope node amplitude t := by
  simpa only [cumulativeEnvelope, cumulativeEntry] using
    (Finset.le_sup' (s := Finset.univ) (f := cumulativeEntry node amplitude t)
      (b := none) (Finset.mem_univ none))

theorem cumulativeEnvelope_dominates {n : ℕ} (node amplitude : Fin n → ℝ) (i : Fin n)
    {t : ℝ} (started : node i ≤ t) : amplitude i ≤ cumulativeEnvelope node amplitude t := by
  have bound := Finset.le_sup' (s := Finset.univ) (f := cumulativeEntry node amplitude t)
    (b := some i) (Finset.mem_univ (some i))
  exact (le_max_left _ _).trans (by simpa only [cumulativeEnvelope, cumulativeEntry, if_pos started] using bound)

theorem cumulativeEnvelope_mono {n : ℕ} (node amplitude : Fin n → ℝ) :
    Monotone (cumulativeEnvelope node amplitude) := by
  intro s t order
  unfold cumulativeEnvelope
  apply (Finset.sup'_le_iff Finset.univ_nonempty _).mpr
  intro i member
  apply le_trans _ (Finset.le_sup' (s := Finset.univ)
    (f := cumulativeEntry node amplitude t) (b := i) member)
  cases i with
  | none => exact le_rfl
  | some i =>
    by_cases started : node i ≤ s
    · simp only [cumulativeEntry, if_pos started, if_pos (started.trans order)]
      exact le_rfl
    · simp only [cumulativeEntry, if_neg started]
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl

theorem cumulativeEnvelope_zero_before {n : ℕ} (node amplitude : Fin n → ℝ)
    (start : ∀ i, 0 ≤ node i) {t : ℝ} (negative : t < 0) : cumulativeEnvelope node amplitude t = 0 := by
  apply le_antisymm _ (cumulativeEnvelope_nonneg node amplitude t)
  unfold cumulativeEnvelope
  apply (Finset.sup'_le_iff Finset.univ_nonempty _).mpr
  intro i _
  cases i with
  | none => exact le_rfl
  | some i => simp only [cumulativeEntry, if_neg (not_le.mpr (negative.trans_le (start i))), le_refl]

/-- The cumulative source is monotone on the original physical clock. -/
def convolutionAllowance (k m : ℝ → ℝ) (t : ℝ) : ℝ := ∫ lag in (0 : ℝ)..t, k lag * m (t - lag)

/-- The common source envelope bounds the sum of every original history cell. -/
theorem History.source_envelope {L : Lengths} {T : ℝ} {n : ℕ} (p : History L T n)
    {k m : ℝ → ℝ} {V r : ℕ → ℝ → ℝ}
    (positive : ∀ lag, 0 < lag → 0 ≤ k lag)
    (envelope : ∀ i < n, ∀ᵐ t ∂volume.restrict (Icc (p.node i) (p.node (i + 1))),
      V i t * r i t + r i t ^ 2 / 2 ≤ m t)
    (majorant : ∀ i < n, IntervalIntegrable
      (fun t => k (T - t) * (V i t * r i t + r i t ^ 2 / 2)) volume (p.node i) (p.node (i + 1)))
    (integrable : IntervalIntegrable (fun t => k (T - t) * m t) volume 0 T) :
    (∑ i ∈ Finset.range n, ∫ t in (p.node i)..(p.node (i + 1)),
      k (T - t) * (V i t * r i t + r i t ^ 2 / 2)) ≤ convolutionAllowance k m T := by
  have Tnonneg : 0 ≤ T := by simpa only [p.initial, p.terminal] using p.monotone (Nat.zero_le n)
  have inside (i : ℕ) (hi : i ≤ n) : p.node i ∈ Icc 0 T :=
    ⟨by simpa only [p.initial] using p.monotone (Nat.zero_le i),
      by simpa only [p.terminal] using p.monotone hi⟩
  have envInt (i : ℕ) (hi : i < n) :
      IntervalIntegrable (fun t => k (T - t) * m t) volume (p.node i) (p.node (i + 1)) := by
    apply integrable.mono_set
    rw [uIcc_of_le (p.monotone (Nat.le_succ i)), uIcc_of_le Tnonneg]
    exact Icc_subset_Icc (inside i (Nat.le_of_lt hi)).1 (inside (i + 1) (Nat.succ_le_of_lt hi)).2
  have each (i : ℕ) (hi : i < n) :
      (∫ t in (p.node i)..(p.node (i + 1)), k (T - t) * (V i t * r i t + r i t ^ 2 / 2)) ≤
        ∫ t in (p.node i)..(p.node (i + 1)), k (T - t) * m t := by
    apply intervalIntegral.integral_mono_ae_restrict (p.monotone (Nat.le_succ i)) (majorant i hi) (envInt i hi)
    filter_upwards [envelope i hi, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne T)] with t bound ht unequal
    have lag : 0 < T - t := sub_pos.mpr (lt_of_le_of_ne
      (ht.2.trans (inside (i + 1) (Nat.succ_le_of_lt hi)).2) unequal)
    exact mul_le_mul_of_nonneg_left bound (positive _ lag)
  have reflected : (∫ t in (0 : ℝ)..T, k (T - t) * m t) = convolutionAllowance k m T := by
    simpa only [convolutionAllowance, sub_self, sub_zero, sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left (fun lag => k lag * m (T - lag)) T (a := 0) (b := T)
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∫ t in (p.node i)..(p.node (i + 1)), k (T - t) * m t :=
      Finset.sum_le_sum fun i hi => each i (Finset.mem_range.mp hi)
    _ = ∫ t in (0 : ℝ)..T, k (T - t) * m t := by
      simpa only [p.initial, p.terminal] using intervalIntegral.sum_integral_adjacent_intervals envInt
    _ = _ := reflected

/-- These debts may vary with target time and are not asserted to be monotone. -/
def History.knownDebt {L : Lengths} {T : ℝ} {n : ℕ} (p : History L T n)
    (nu F : ℝ) (U : Coeff) : ℝ :=
  Real.exp (-(nu * F ^ 2 * T)) * mass L F (U - (p.piece 0).value 0) +
    ∑ i ∈ Finset.range n,
      (mass L F (heatIntegral nu L T (p.node i) (p.node (i + 1)) ((p.piece i).defect nu U)) +
        Real.exp (-(nu * F ^ 2 * (T - p.node (i + 1)))) * mass L F (p.jump i))

/-- A source-only specialization requires proofs for all three known debts. -/
theorem History.knownDebt_zero {L : Lengths} {T nu F : ℝ} {n : ℕ} {U : Coeff}
    (p : History L T n)
    (initial : mass L F (U - (p.piece 0).value 0) = 0)
    (defects : ∀ i < n, mass L F
      (heatIntegral nu L T (p.node i) (p.node (i + 1)) ((p.piece i).defect nu U)) = 0)
    (seams : ∀ i < n, mass L F (p.jump i) = 0) : p.knownDebt nu F U = 0 := by
  simp only [History.knownDebt, initial, mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  rw [defects i (Finset.mem_range.mp hi), seams i (Finset.mem_range.mp hi), mul_zero, add_zero]

/-- The positive convolution and the separate known debts price the actual error. -/
theorem History.allowance_convolution {L : Lengths} {nu F T : ℝ} {U : Coeff} {n : ℕ}
    (p : History L T n) {u : ℝ → Coeff} {force : Finset Mode} {V r : ℕ → ℝ → ℝ} {k m : ℝ → ℝ}
    (cutoff : 0 ≤ F) (viscosity : 0 ≤ nu) (finite : OnCarrier force U)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (kernel : TailKernel nu F k)
    (velocity : ∀ i < n, ∀ᵐ t ∂volume.restrict (Icc (p.node i) (p.node (i + 1))),
      normRho 0 L ((p.piece i).value t) ≤ V i t)
    (radius : ∀ i < n, ∀ᵐ t ∂volume.restrict (Icc (p.node i) (p.node (i + 1))),
      normRho 0 L (u t - (p.piece i).value t) ≤ r i t)
    (majorant : ∀ i < n, IntervalIntegrable
      (fun t => k (T - t) * (V i t * r i t + r i t ^ 2 / 2)) volume (p.node i) (p.node (i + 1)))
    (envelope : ∀ i < n, ∀ᵐ t ∂volume.restrict (Icc (p.node i) (p.node (i + 1))),
      V i t * r i t + r i t ^ 2 / 2 ≤ m t)
    (integrable : IntervalIntegrable (fun t => k (T - t) * m t) volume 0 T) :
    mass L F (u T - (p.piece n).value T) ≤ convolutionAllowance k m T + p.knownDebt nu F U := by
  have Tnonneg : 0 ≤ T := by simpa only [p.initial, p.terminal] using p.monotone (Nat.zero_le n)
  have initial : u 0 = U := by rw [evolution 0 ⟨le_rfl, Tnonneg⟩, Gluing.mild_zero]
  have all := p.allowance cutoff viscosity finite path solenoidal evolution kernel velocity radius majorant
  rw [initial] at all
  have source := p.source_envelope kernel.nonneg envelope majorant integrable
  apply all.trans
  simp only [History.knownDebt, Finset.sum_add_distrib]
  linarith only [source]

/-- A positive lag convolution of a nonnegative monotone source is monotone.
No maximum is exchanged with an integral. -/
theorem convolutionAllowance_mono {k m : ℝ → ℝ} {s t : ℝ}
    (start : 0 ≤ s) (order : s ≤ t) (positive : ∀ lag ∈ Icc 0 t, 0 ≤ k lag)
    (source : ∀ x, 0 ≤ m x) (monotone : Monotone m)
    (first : IntervalIntegrable (fun lag => k lag * m (s - lag)) volume 0 s)
    (second : IntervalIntegrable (fun lag => k lag * m (t - lag)) volume 0 t) :
    convolutionAllowance k m s ≤ convolutionAllowance k m t := by
  have subset : uIcc (0 : ℝ) s ⊆ uIcc 0 t := by
    rw [uIcc_of_le start, uIcc_of_le (start.trans order)]
    exact Icc_subset_Icc le_rfl order
  have restricted := second.mono_set subset
  have point := intervalIntegral.integral_mono_on start first restricted
    (fun lag hl => mul_le_mul_of_nonneg_left (monotone (sub_le_sub_right order lag))
      (positive lag ⟨hl.1, hl.2.trans order⟩))
  have nonneg : ∀ᵐ lag ∂volume.restrict (Ioc 0 t), 0 ≤ k lag * m (t - lag) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with lag hl
    exact mul_nonneg (positive lag ⟨hl.1.le, hl.2⟩) (source _)
  exact point.trans (intervalIntegral.integral_mono_interval le_rfl start order nonneg second)

/-- The right endpoint supplier bounds the entire closed target cell. -/
theorem closed_cell_cap {k m : ℝ → ℝ} {a b t H : ℝ}
    (start : 0 ≤ a) (inside : t ∈ Icc a b)
    (positive : ∀ lag ∈ Icc 0 b, 0 ≤ k lag) (source : ∀ x, 0 ≤ m x)
    (monotone : Monotone m)
    (first : IntervalIntegrable (fun lag => k lag * m (t - lag)) volume 0 t)
    (second : IntervalIntegrable (fun lag => k lag * m (b - lag)) volume 0 b)
    (cap : convolutionAllowance k m b ≤ H) : convolutionAllowance k m t ≤ H :=
  (convolutionAllowance_mono (start.trans inside.1) inside.2 positive source monotone first second).trans cap

/-- Initial, defect and seam debts require their own all-time envelope.
Only the positive source convolution uses the right endpoint monotonicity. -/
theorem actual_closed_cell_cap {L : Lengths} {F a b t H D : ℝ}
    {e : ℝ → Coeff} {k m debt : ℝ → ℝ}
    (start : 0 ≤ a) (inside : t ∈ Icc a b)
    (actual : ∀ s ∈ Icc a b, mass L F (e s) ≤ convolutionAllowance k m s + debt s)
    (debts : ∀ s ∈ Icc a b, debt s ≤ D)
    (positive : ∀ lag ∈ Icc 0 b, 0 ≤ k lag) (source : ∀ x, 0 ≤ m x)
    (monotone : Monotone m)
    (first : IntervalIntegrable (fun lag => k lag * m (t - lag)) volume 0 t)
    (second : IntervalIntegrable (fun lag => k lag * m (b - lag)) volume 0 b)
    (cap : convolutionAllowance k m b ≤ H) : mass L F (e t) ≤ H + D :=
  (actual t inside).trans (add_le_add
    (closed_cell_cap start inside positive source monotone first second cap) (debts t inside))

end
end Navier.Stokes3Analytic.Observation.HeatHighBand

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.tailKernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.tailKernel_valid

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.nonlinear_integral_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.nonlinear_integral_mass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.History.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.History.transport

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.History.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.History.mass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.History.allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.History.allowance

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.mixed_pairing_le_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.mixed_pairing_le_bands

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.BandCell.toSharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.BandCell.toSharp

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.cumulativeEnvelope_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.cumulativeEnvelope_mono

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.History.allowance_convolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.History.allowance_convolution

/-- info: 'Navier.Stokes3Analytic.Observation.HeatHighBand.actual_closed_cell_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatHighBand.actual_closed_cell_cap
