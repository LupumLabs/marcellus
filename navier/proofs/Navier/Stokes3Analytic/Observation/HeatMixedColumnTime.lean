import Navier.Stokes3Analytic.Observation.HeatQuadraticPair
import Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction

/-! Signed column integration and transport on the same original mild path. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedColumnTime

open Set MeasureTheory Bilinear Mild Local Trace Pressure
open HeatIntegral HeatTerminal HeatRow HeatSignedCollar HeatMixedColumn Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

theorem contract_as_inner (x y : HeatMixedColumn.Vector) :
    contract x y = inner ℂ (conjugate x) y := by
  rw [contract_comm]
  exact contract_eq_inner y x

theorem pairing_add {h x y : Coeff}
    (fx : Summable (fun l => contract (h l) (x l)))
    (fy : Summable (fun l => contract (h l) (y l))) :
    pairing h (x + y) = pairing h x + pairing h y := by
  change (∑' l, contract (h l) (x l + y l)) =
    (∑' l, contract (h l) (x l)) + ∑' l, contract (h l) (y l)
  simp only [contract_add_right]
  exact fx.tsum_add fy

theorem pairing_neg (h x : Coeff) : pairing h (-x) = -pairing h x := by
  simp only [pairing, Pi.neg_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib, tsum_neg]

theorem pair_term_le_rowMass {L : Lengths} {h z : Coeff}
    (solenoidal : Solenoidal L z) (mean : MeanZero z) (l : Mode) :
    ‖contract (h l) (z l)‖ ≤ rowWeight ⊤ L h l * ‖z l‖ := by
  classical
  by_cases zero : l = 0
  · simp [zero, show z 0 = 0 from mean, contract]
  rw [rowWeight, Set.indicator_of_mem (show l ∈ (⊤ : AddSubgroup Mode) from trivial)]
  rw [show contract (h l) (z l) = contract (leray L l (h l)) (z l) from
    (contract_leray L zero _ (solenoidal l)).symm]
  exact norm_contract _ _

theorem pair_summable_of_rowMass {L : Lengths} {h z : Coeff}
    (finite : Summable (fun l => rowWeight ⊤ L h l * ‖z l‖))
    (solenoidal : Solenoidal L z) (mean : MeanZero z) :
    Summable (fun l => contract (h l) (z l)) ∧
      (∑' l, ‖contract (h l) (z l)‖) ≤ rowMass ⊤ L h z := by
  have norms := finite.of_nonneg_of_le (fun _ => norm_nonneg _)
    (pair_term_le_rowMass solenoidal mean)
  exact ⟨norms.of_norm, norms.tsum_le_tsum (pair_term_le_rowMass solenoidal mean) finite⟩

/-- A separate absolute budget proves the exchange of the all-mode sum and time integral. -/
theorem pairing_heatIntegral_eq {nu b c T : ℝ} {L : Lengths} {h : Coeff}
    {f : ℝ → Coeff} {N : ℝ → ℝ} (order : b ≤ c)
    (int : HeatTerminal.IntegrableOn nu L T f b c)
    (majorant : IntervalIntegrable N volume b c)
    (absolute : ∀ᵐ t ∂volume.restrict (Icc b c),
      Summable (fun l => ‖contract (h l) (S nu (T - t) L (f t) l)‖) ∧
        (∑' l, ‖contract (h l) (S nu (T - t) L (f t) l)‖) ≤ N t) :
    Summable (fun l => contract (h l) (heatIntegral nu L T b c f l)) ∧
      pairing h (heatIntegral nu L T b c f) =
        ∫ t in b..c, pairing h (S nu (T - t) L (f t)) := by
  let F (l : Mode) (t : ℝ) := contract (h l) (S nu (T - t) L (f t) l)
  have fi (l : Mode) : IntervalIntegrable (F l) volume b c := by
    simp only [F, contract_as_inner, ← innerSL_apply_apply]
    exact ⟨(innerSL ℂ (conjugate (h l))).integrable_comp (int l).1,
      (innerSL ℂ (conjugate (h l))).integrable_comp (int l).2⟩
  have nonneg (l : Mode) : 0 ≤ ∫ t in b..c, ‖F l t‖ :=
    intervalIntegral.integral_nonneg order fun _ _ => norm_nonneg _
  have finite (J : Finset Mode) :
      (∑ l ∈ J, ∫ t in b..c, ‖F l t‖) ≤ ∫ t in b..c, N t := by
    rw [← intervalIntegral.integral_finsetSum (fun l _ => (fi l).norm)]
    have sumInt : IntervalIntegrable (fun t => ∑ l ∈ J, ‖F l t‖) volume b c := by
      rw [show (fun t => ∑ l ∈ J, ‖F l t‖) = ∑ l ∈ J, fun t => ‖F l t‖ from
        funext fun t => (Finset.sum_apply t J (fun l t => ‖F l t‖)).symm]
      exact IntervalIntegrable.sum J fun l _ => (fi l).norm
    apply intervalIntegral.integral_mono_ae_restrict order sumInt majorant
    filter_upwards [absolute] with t ht
    exact (ht.1.sum_le_tsum J (fun _ _ => norm_nonneg _)).trans ht.2
  have normInt : Summable (fun l => ∫ t in b..c, ‖F l t‖) :=
    summable_of_sum_le nonneg finite
  have exchanged := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun l => (fi l).1)
    (by simpa only [intervalIntegral.integral_of_le order] using normInt)
  have coordinate (l : Mode) :
      contract (h l) (heatIntegral nu L T b c f l) = ∫ t in b..c, F l t := by
    simp only [heatIntegral, F, contract_as_inner, ← innerSL_apply_apply]
    exact (ContinuousLinearMap.intervalIntegral_comp_comm _ (int l)).symm
  have exchanged' : HasSum (fun l => ∫ t in b..c, F l t)
      (∫ t in b..c, ∑' l, F l t) := by
    simpa only [intervalIntegral.integral_of_le order] using exchanged
  have result : HasSum (fun l => contract (h l) (heatIntegral nu L T b c f l))
      (∫ t in b..c, pairing h (S nu (T - t) L (f t))) := by
    rw [show (fun l => contract (h l) (heatIntegral nu L T b c f l)) =
      (fun l => ∫ t in b..c, F l t) from funext coordinate]
    exact exchanged'
  exact ⟨result.summable, result.tsum_eq⟩

theorem nonlinear_solenoidal (L : Lengths) (u v : ℝ → Coeff) (t : ℝ) :
    Solenoidal L (HeatReference.nonlinear L u v t) := by
  have h := Local.Solenoidal.add
    (Local.Solenoidal.add (B_solenoidal L (u t - v t) (u t - v t))
      (B_solenoidal L (u t - v t) (v t))) (B_solenoidal L (v t) (u t - v t))
  intro l
  simpa only [HeatReference.nonlinear, Pi.neg_apply, PiLp.neg_apply, dot,
    mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using h l

theorem nonlinear_mean (L : Lengths) (u v : ℝ → Coeff) (t : ℝ) :
    MeanZero (HeatReference.nonlinear L u v t) := by
  change -(B L (u t - v t) (u t - v t) 0 + B L (u t - v t) (v t) 0 +
    B L (v t) (u t - v t) 0) = 0
  simp only [show ∀ a b : Coeff, B L a b 0 = 0 from fun a b => B_meanZero L a b,
    add_zero, neg_zero]

/-- One time cell carries a positive legality supplier and a separate signed price.
The positive supplier is never substituted by a norm-after-sum column price. -/
structure ColumnCell {L : Lengths} (Λ : AddSubgroup Mode) (h : Coeff) (nu T b c : ℝ)
    (u : ℝ → Coeff) (v : FinitePiece L) where
  legality : RowCell ⊤ h nu T b c u v
  columnPrice : ℝ → ℝ
  supported : ∀ᵐ t ∂volume.restrict (Icc b c), Lattice.Supported Λ (u t - v.value t)
  column_nonneg : ∀ᵐ t ∂volume.restrict (Icc b c), 0 ≤ columnPrice t
  column_bound : ∀ᵐ t ∂volume.restrict (Icc b c), ∀ j ∈ Λ, j ≠ 0 →
    ‖column L h (v.value t) nu (T - t) v.carrier j‖ ≤ columnPrice t
  integrable : IntervalIntegrable (fun t => columnPrice t * legality.radius t +
    legality.derivativePrice t * legality.radius t ^ 2) volume b c

def ColumnCell.majorant {L : Lengths} {Λ : AddSubgroup Mode} {h : Coeff} {nu T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : ColumnCell Λ h nu T b c u v) (t : ℝ) : ℝ :=
  cell.columnPrice t * cell.legality.radius t +
    cell.legality.derivativePrice t * cell.legality.radius t ^ 2

theorem nonlinear_pairing_le {Λ : AddSubgroup Mode} {L : Lengths} {h v e : Coeff}
    {J : Finset Mode} {nu lag C K r : ℝ}
    (sv : Solenoidal L v) (se : Solenoidal L e) (finite : InX 0 L e)
    (mean : MeanZero e) (supported : Lattice.Supported Λ e) (support : OnCarrier J v)
    (cnonneg : 0 ≤ C) (knonneg : 0 ≤ K)
    (check : MultiplierBound ⊤ L h 0 nu lag 1 K)
    (price : ∀ j ∈ Λ, j ≠ 0 → ‖column L h v nu lag J j‖ ≤ C)
    (radius : normRho 0 L e ≤ r) :
    ‖pairing h (S nu lag L (-(B L e e + B L e v + B L v e)))‖ ≤ C * r + K * r ^ 2 := by
  have derivative := derivativeBound_of_multiplier knonneg check
  obtain ⟨fq, bq⟩ := quadratic_rowMass_le se finite knonneg check radius
  have sq := S_solenoidal nu lag L (B_solenoidal L e e)
  have mq := S_meanZero nu lag L (B_meanZero L e e)
  have summable_q := (pair_summable_of_rowMass fq sq mq).1
  have summable_m := mixed_pair_summable sv se support finite derivative
  have mixed := (norm_mixed_pairing_le sv se mean supported support finite derivative price).trans
    (mul_le_mul_of_nonneg_left radius cnonneg)
  have quadratic := (norm_pairing_le_rowMass fq sq mq
    (fun _ outside => False.elim (outside (by trivial)))).trans bq
  have identity : S nu lag L (-(B L e e + B L e v + B L v e)) =
      -(S nu lag L (B L e e) + S nu lag L (B L v e + B L e v)) := by
    ext l i
    simp only [S, Pi.neg_apply, Pi.add_apply, smul_neg, smul_add, PiLp.neg_apply,
      PiLp.add_apply]
    abel
  rw [identity, pairing_neg, norm_neg, pairing_add summable_q summable_m]
  exact (norm_add_le _ _).trans ((add_le_add quadratic mixed).trans_eq (add_comm _ _))

theorem ColumnCell.absolute {L : Lengths} {Λ : AddSubgroup Mode} {h : Coeff} {nu T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : ColumnCell Λ h nu T b c u v)
    (start : 0 ≤ b) (finish : c ≤ T) (path : PathIn 0 L T u)
    (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t)) :
    ∀ᵐ t ∂volume.restrict (Icc b c),
      Summable (fun l => ‖contract (h l) (S nu (T - t) L
        (HeatReference.nonlinear L u v.value t) l)‖) ∧
      (∑' l, ‖contract (h l) (S nu (T - t) L
        (HeatReference.nonlinear L u v.value t) l)‖) ≤ cell.legality.majorant t := by
  have inside : Icc b c ⊆ Icc 0 T := Icc_subset_Icc start finish
  filter_upwards [cell.legality.radius_bound, cell.legality.mean, cell.legality.supported,
    cell.legality.amplitudes, cell.legality.mixed_nonneg, cell.legality.derivative_nonneg,
    cell.legality.mixed, cell.legality.derivative, ae_restrict_mem measurableSet_Icc]
    with t hr hm hs ha hc hk hmc hqc ht
  obtain ⟨member, bound⟩ := nonlinear_rowMass_le (v.solenoidal t)
    (Mild.Solenoidal.sub (solenoidal t (inside ht)) (v.solenoidal t))
    ((path.inX (inside ht)).sub (inX (v.finite t) 0 L)) hm hs ha (v.finite t) hc hk hmc hqc hr
  have controlled := pair_summable_of_rowMass member
    (S_solenoidal nu (T - t) L (nonlinear_solenoidal L u v.value t))
    (S_meanZero nu (T - t) L (nonlinear_mean L u v.value t))
  exact ⟨controlled.1.norm, controlled.2.trans bound⟩

/-- No supplier is required at the terminal zero-lag singleton. -/
theorem ColumnCell.control {L : Lengths} {Λ : AddSubgroup Mode} {h : Coeff} {nu T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : ColumnCell Λ h nu T b c u v)
    (start : 0 ≤ b) (order : b ≤ c) (finish : c ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t)) :
    Summable (fun l => contract (h l)
      (heatIntegral nu L T b c (HeatReference.nonlinear L u v.value) l)) ∧
    ‖pairing h (heatIntegral nu L T b c (HeatReference.nonlinear L u v.value))‖ ≤
      ∫ t in b..c, cell.majorant t := by
  have inside : Icc b c ⊆ Icc 0 T := Icc_subset_Icc start finish
  obtain ⟨finite, identity⟩ := pairing_heatIntegral_eq order
    (integrableOn_of_continuous order
      (fun l => (v.continuousOn_nonlinear path solenoidal l).mono inside))
    cell.legality.integrable (cell.absolute start finish path solenoidal)
  refine ⟨finite, ?_⟩
  rw [identity]
  apply intervalIntegral.norm_integral_le_of_norm_le order _ cell.integrable
  have point : ∀ᵐ t ∂volume.restrict (Icc b c),
      ‖pairing h (S nu (T - t) L (HeatReference.nonlinear L u v.value t))‖ ≤ cell.majorant t := by
    filter_upwards [cell.legality.radius_bound, cell.legality.mean, cell.supported,
      cell.column_nonneg, cell.legality.derivative_nonneg, cell.column_bound,
      cell.legality.derivative, ae_restrict_mem measurableSet_Icc]
      with t hr hm hs hc hk hmc hqc ht
    exact nonlinear_pairing_le (v.solenoidal t)
      (Mild.Solenoidal.sub (solenoidal t (inside ht)) (v.solenoidal t))
      ((path.inX (inside ht)).sub (inX (v.finite t) 0 L)) hm hs (v.finite t) hc hk hqc hmc hr
  exact (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self point)

/-- The known signed correction is retained, as is inherited error from the original path. -/
theorem remainder_pairing_le {nu a s T K r : ℝ} {L : Lengths} {U : Coeff}
    {Λ : AddSubgroup Mode} {h : Coeff} (left right : FinitePiece L) {u : ℝ → Coeff}
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (incoming : normRho 0 L (u a - left.value a) ≤ r)
    (mean : MeanZero (u a - left.value a)) (knonneg : 0 ≤ K)
    (incoming_price : MultiplierBound ⊤ L h 0 nu (T - a) 0 K)
    (cell0 : ColumnCell Λ h nu T a s u left) (cell1 : ColumnCell Λ h nu T s T u right) :
    Summable (fun l => contract (h l)
      ((u T - right.value T - correction nu U a s T left right) l)) ∧
    ‖pairing h (u T - right.value T - correction nu U a s T left right)‖ ≤
      K * r + (∫ t in a..s, cell0.majorant t) + ∫ t in s..T, cell1.majorant t := by
  have aT : a ∈ Icc 0 T := ⟨start, first.trans second⟩
  obtain ⟨fi, bi⟩ := incoming_rowMass_le
    ((path.inX aT).sub (inX (left.finite a) 0 L)) knonneg incoming_price incoming
  have si := S_solenoidal nu (T - a) L
    (Mild.Solenoidal.sub (solenoidal a aT) (left.solenoidal a))
  have mi := S_meanZero nu (T - a) L mean
  have incomingFinite := (pair_summable_of_rowMass fi si mi).1
  have incomingBound := (norm_pairing_le_rowMass fi si mi
    (fun _ outside => False.elim (outside (by trivial)))).trans bi
  obtain ⟨f0, b0⟩ := cell0.control start first second path solenoidal
  obtain ⟨f1, b1⟩ := cell1.control (start.trans first) second le_rfl path solenoidal
  rw [two_piece_error_eq left right start first second path solenoidal evolution]
  have sumFinite : Summable (fun l => contract (h l)
      ((S nu (T - a) L (u a - left.value a) +
        heatIntegral nu L T a s (HeatReference.nonlinear L u left.value)) l)) := by
    simpa only [Pi.add_apply, contract_add_right] using incomingFinite.add f0
  refine ⟨by simpa only [Pi.add_apply, contract_add_right] using sumFinite.add f1, ?_⟩
  rw [pairing_add sumFinite f1, pairing_add incomingFinite f0]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add incomingBound b0)) b1))

/-- Original-row physical contact. The known correction keeps its signed real
pairing. The terminal pressure uses the full raw error, not the remainder. -/
theorem original_row_physical_le {nu a s T K r R : ℝ} {L : Lengths} {U : Coeff}
    {Λ : AddSubgroup Mode} {F : Finset Mode} (P : Patch)
    (left right : FinitePiece L) {u : ℝ → Coeff} {f : Scalar}
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (force : OnCarrier F U) (forcing : InS 0 L f) (moment : InH 0 L (u T))
    (incoming : normRho 0 L (u a - left.value a) ≤ r)
    (mean : MeanZero (u a - left.value a))
    (terminal_mean : MeanZero (u T - right.value T))
    (terminal_radius : normRho 0 L (u T - right.value T) ≤ R) (knonneg : 0 ≤ K)
    (incoming_price : MultiplierBound ⊤ L (row nu L P (right.value T) P.axis)
      0 nu (T - a) 0 K)
    (cell0 : ColumnCell Λ (row nu L P (right.value T) P.axis) nu T a s u left)
    (cell1 : ColumnCell Λ (row nu L P (right.value T) P.axis) nu T s T u right) :
    |HeatSignedCollarTraction.axialTraction nu L P (u T) f -
      HeatSignedCollarTraction.axialTraction nu L P (right.value T) f -
      (pairing (row nu L P (right.value T) P.axis)
        (correction nu U a s T left right)).re| ≤
      (K * r + (∫ t in a..s, cell0.majorant t) + ∫ t in s..T, cell1.majorant t) +
        P.area * (1 / 2 * R ^ 2) := by
  let h := row nu L P (right.value T) P.axis
  let z := correction nu U a s T left right
  let w := u T - right.value T - z
  have T0 : T ∈ Icc 0 T := ⟨start.trans (first.trans second), le_rfl⟩
  have fu := path.inX T0
  have fv := inX (right.finite T) 0 L
  have sv := right.solenoidal T
  have su := solenoidal T T0
  obtain ⟨fw, bw⟩ := remainder_pairing_le left right start first second path solenoidal
    evolution incoming mean knonneg incoming_price cell0 cell1
  have fz : Summable (fun l => contract (h l) (z l)) :=
    (hasSum_sum_of_ne_finset_zero (s := knownCarrier F left right) fun l hl => by
      simp only [z, correction_onCarrier left right force first second l hl, contract,
        PiLp.zero_apply, mul_zero, Finset.sum_const_zero]).summable
  have split : pairing h (u T - right.value T) = pairing h w + pairing h z := by
    rw [show u T - right.value T = w + z by dsimp only [w]; abel]
    exact pairing_add fw fz
  rw [HeatSignedCollarTraction.physical_sub_apply P fu fv moment
    (inH (right.finite T) 0 L) forcing su sv]
  change |(pairing h (u T - right.value T)).re +
    (pressureTraction L P (pressure L (u T - right.value T) (u T - right.value T)) P.axis).re -
    (pairing h z).re| ≤ _
  rw [split, Complex.add_re]
  rw [show ((pairing h w).re + (pairing h z).re) +
      (pressureTraction L P (pressure L (u T - right.value T) (u T - right.value T)) P.axis).re -
      (pairing h z).re = (pairing h w).re +
      (pressureTraction L P (pressure L (u T - right.value T) (u T - right.value T)) P.axis).re by ring]
  have diagonal := pressure_diag_le le_rfl (fu.sub fv) (solenoidal_sub su sv) terminal_mean
  have quadratic := ((PiLp.norm_apply_le _ P.axis).trans
    (pressure_trace_le_normS P diagonal.1)).trans
      (mul_le_mul_of_nonneg_left diagonal.2 P.area_nonneg)
  have square := pow_le_pow_left₀ (normRho_nonneg 0 L (u T - right.value T)) terminal_radius 2
  exact (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans bw)
    ((Complex.abs_re_le_norm _).trans (quadratic.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left square (by norm_num)) P.area_nonneg))))

/-- An actual mixed budget can use simultaneous total and high-band mass.
The independent positive supplier still proves all exchanges. -/
structure SharpCell {L : Lengths} (h : Coeff) (nu T b c : ℝ)
    (u : ℝ → Coeff) (v : FinitePiece L) where
  legality : RowCell ⊤ h nu T b c u v
  mixedBudget : ℝ → ℝ
  mixed_bound : ∀ᵐ t ∂volume.restrict (Icc b c),
    ‖pairing h (S nu (T - t) L
      (B L (v.value t) (u t - v.value t) + B L (u t - v.value t) (v.value t)))‖ ≤
        mixedBudget t
  integrable : IntervalIntegrable (fun t => mixedBudget t +
    legality.derivativePrice t * legality.radius t ^ 2 / 2) volume b c

def SharpCell.majorant {L : Lengths} {h : Coeff} {nu T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : SharpCell h nu T b c u v) (t : ℝ) : ℝ :=
  cell.mixedBudget t + cell.legality.derivativePrice t * cell.legality.radius t ^ 2 / 2

/-- Existing complete columns supply the sharper source budget directly. -/
def ColumnCell.toSharp {L : Lengths} {Λ : AddSubgroup Mode} {h : Coeff} {nu T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : ColumnCell Λ h nu T b c u v)
    (start : 0 ≤ b) (finish : c ≤ T) (path : PathIn 0 L T u)
    (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (int : IntervalIntegrable (fun t => cell.columnPrice t * cell.legality.radius t +
      cell.legality.derivativePrice t * cell.legality.radius t ^ 2 / 2) volume b c) :
    SharpCell h nu T b c u v where
  legality := cell.legality
  mixedBudget := fun t => cell.columnPrice t * cell.legality.radius t
  integrable := int
  mixed_bound := by
    have inside : Icc b c ⊆ Icc 0 T := Icc_subset_Icc start finish
    filter_upwards [cell.legality.radius_bound, cell.legality.mean, cell.supported,
      cell.column_nonneg, cell.legality.derivative_nonneg, cell.column_bound,
      cell.legality.derivative, ae_restrict_mem measurableSet_Icc]
      with t hr hm hs hc hk hmc hqc ht
    exact (norm_mixed_pairing_le (v.solenoidal t)
      (Mild.Solenoidal.sub (solenoidal t (inside ht)) (v.solenoidal t)) hm hs (v.finite t)
      ((path.inX (inside ht)).sub (inX (v.finite t) 0 L))
      (derivativeBound_of_multiplier hk hqc) hmc).trans
        (mul_le_mul_of_nonneg_left hr hc)

/-- The actual quadratic source is symmetrized before its norm is priced. -/
theorem nonlinear_pairing_le_half {L : Lengths} {h v e : Coeff} {nu lag K r M : ℝ}
    (se : Solenoidal L e) (finite : InX 0 L e) (knonneg : 0 ≤ K)
    (check : MultiplierBound ⊤ L h 0 nu lag 1 K)
    (radius : normRho 0 L e ≤ r)
    (fm : Summable (fun l => contract (h l) (S nu lag L (B L v e + B L e v) l)))
    (mixed : ‖pairing h (S nu lag L (B L v e + B L e v))‖ ≤ M) :
    ‖pairing h (S nu lag L (-(B L e e + B L e v + B L v e)))‖ ≤ M + K * r ^ 2 / 2 := by
  obtain ⟨fq, bq⟩ := HeatQuadraticPair.quadratic_rowMass_half se finite knonneg check radius
  have sq := S_solenoidal nu lag L (B_solenoidal L e e)
  have mq := S_meanZero nu lag L (B_meanZero L e e)
  have summable_q := (pair_summable_of_rowMass fq sq mq).1
  have quadratic := (norm_pairing_le_rowMass fq sq mq
    (fun _ outside => False.elim (outside (by trivial)))).trans bq
  have identity : S nu lag L (-(B L e e + B L e v + B L v e)) =
      -(S nu lag L (B L e e) + S nu lag L (B L v e + B L e v)) := by
    ext l i
    simp only [S, Pi.neg_apply, Pi.add_apply, smul_neg, smul_add, PiLp.neg_apply, PiLp.add_apply]
    abel
  rw [identity, pairing_neg, norm_neg, pairing_add summable_q fm]
  exact (norm_add_le _ _).trans ((add_le_add quadratic mixed).trans_eq (add_comm _ _))

theorem SharpCell.control {L : Lengths} {h : Coeff} {nu T b c : ℝ}
    {u : ℝ → Coeff} {v : FinitePiece L} (cell : SharpCell h nu T b c u v)
    (start : 0 ≤ b) (order : b ≤ c) (finish : c ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t)) :
    Summable (fun l => contract (h l)
      (heatIntegral nu L T b c (HeatReference.nonlinear L u v.value) l)) ∧
    ‖pairing h (heatIntegral nu L T b c (HeatReference.nonlinear L u v.value))‖ ≤
      ∫ t in b..c, cell.majorant t := by
  have inside : Icc b c ⊆ Icc 0 T := Icc_subset_Icc start finish
  have absolute : ∀ᵐ t ∂volume.restrict (Icc b c),
      Summable (fun l => ‖contract (h l) (S nu (T - t) L
        (HeatReference.nonlinear L u v.value t) l)‖) ∧
      (∑' l, ‖contract (h l) (S nu (T - t) L
        (HeatReference.nonlinear L u v.value t) l)‖) ≤ cell.legality.majorant t := by
    filter_upwards [cell.legality.radius_bound, cell.legality.mean, cell.legality.supported,
      cell.legality.amplitudes, cell.legality.mixed_nonneg, cell.legality.derivative_nonneg,
      cell.legality.mixed, cell.legality.derivative, ae_restrict_mem measurableSet_Icc]
      with t hr hm hs ha hc hk hmc hqc ht
    obtain ⟨member, bound⟩ := nonlinear_rowMass_le (v.solenoidal t)
      (Mild.Solenoidal.sub (solenoidal t (inside ht)) (v.solenoidal t))
      ((path.inX (inside ht)).sub (inX (v.finite t) 0 L)) hm hs ha (v.finite t) hc hk hmc hqc hr
    have controlled := pair_summable_of_rowMass member
      (S_solenoidal nu (T - t) L (nonlinear_solenoidal L u v.value t))
      (S_meanZero nu (T - t) L (nonlinear_mean L u v.value t))
    exact ⟨controlled.1.norm, controlled.2.trans bound⟩
  obtain ⟨finite, identity⟩ := pairing_heatIntegral_eq order
    (integrableOn_of_continuous order
      (fun l => (v.continuousOn_nonlinear path solenoidal l).mono inside))
    cell.legality.integrable absolute
  refine ⟨finite, ?_⟩
  rw [identity]
  apply intervalIntegral.norm_integral_le_of_norm_le order _ cell.integrable
  have point : ∀ᵐ t ∂volume.restrict (Icc b c),
      ‖pairing h (S nu (T - t) L (HeatReference.nonlinear L u v.value t))‖ ≤ cell.majorant t := by
    filter_upwards [cell.legality.radius_bound, cell.legality.derivative_nonneg,
      cell.legality.derivative, cell.mixed_bound, ae_restrict_mem measurableSet_Icc]
      with t hr hk hqc hm ht
    have fe := (path.inX (inside ht)).sub (inX (v.finite t) 0 L)
    have se := Mild.Solenoidal.sub (solenoidal t (inside ht)) (v.solenoidal t)
    exact nonlinear_pairing_le_half se fe hk hqc hr
      (mixed_pair_summable (v.solenoidal t) se (v.finite t) fe
        (derivativeBound_of_multiplier hk hqc)) hm
  exact (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self point)

theorem sharp_remainder_pairing_le {nu a s T K r : ℝ} {L : Lengths} {U : Coeff}
    {h : Coeff} (left right : FinitePiece L) {u : ℝ → Coeff}
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (incoming : normRho 0 L (u a - left.value a) ≤ r)
    (mean : MeanZero (u a - left.value a)) (knonneg : 0 ≤ K)
    (incoming_price : MultiplierBound ⊤ L h 0 nu (T - a) 0 K)
    (cell0 : SharpCell h nu T a s u left) (cell1 : SharpCell h nu T s T u right) :
    Summable (fun l => contract (h l)
      ((u T - right.value T - correction nu U a s T left right) l)) ∧
    ‖pairing h (u T - right.value T - correction nu U a s T left right)‖ ≤
      K * r + (∫ t in a..s, cell0.majorant t) + ∫ t in s..T, cell1.majorant t := by
  have aT : a ∈ Icc 0 T := ⟨start, first.trans second⟩
  obtain ⟨fi, bi⟩ := incoming_rowMass_le
    ((path.inX aT).sub (inX (left.finite a) 0 L)) knonneg incoming_price incoming
  have si := S_solenoidal nu (T - a) L
    (Mild.Solenoidal.sub (solenoidal a aT) (left.solenoidal a))
  have mi := S_meanZero nu (T - a) L mean
  have incomingFinite := (pair_summable_of_rowMass fi si mi).1
  have incomingBound := (norm_pairing_le_rowMass fi si mi
    (fun _ outside => False.elim (outside (by trivial)))).trans bi
  obtain ⟨f0, b0⟩ := cell0.control start first second path solenoidal
  obtain ⟨f1, b1⟩ := cell1.control (start.trans first) second le_rfl path solenoidal
  rw [two_piece_error_eq left right start first second path solenoidal evolution]
  have sumFinite : Summable (fun l => contract (h l)
      ((S nu (T - a) L (u a - left.value a) +
        heatIntegral nu L T a s (HeatReference.nonlinear L u left.value)) l)) := by
    simpa only [Pi.add_apply, contract_add_right] using incomingFinite.add f0
  refine ⟨by simpa only [Pi.add_apply, contract_add_right] using sumFinite.add f1, ?_⟩
  rw [pairing_add sumFinite f1, pairing_add incomingFinite f0]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add incomingBound b0)) b1))

theorem sharp_original_row_physical_le {nu a s T K r R : ℝ} {L : Lengths} {U : Coeff}
    {F : Finset Mode} (P : Patch)
    (left right : FinitePiece L) {u : ℝ → Coeff} {f : Scalar}
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (force : OnCarrier F U) (forcing : InS 0 L f) (moment : InH 0 L (u T))
    (incoming : normRho 0 L (u a - left.value a) ≤ r)
    (mean : MeanZero (u a - left.value a))
    (terminal_mean : MeanZero (u T - right.value T))
    (terminal_radius : normRho 0 L (u T - right.value T) ≤ R) (knonneg : 0 ≤ K)
    (incoming_price : MultiplierBound ⊤ L (row nu L P (right.value T) P.axis)
      0 nu (T - a) 0 K)
    (cell0 : SharpCell (row nu L P (right.value T) P.axis) nu T a s u left)
    (cell1 : SharpCell (row nu L P (right.value T) P.axis) nu T s T u right) :
    |HeatSignedCollarTraction.axialTraction nu L P (u T) f -
      HeatSignedCollarTraction.axialTraction nu L P (right.value T) f -
      (pairing (row nu L P (right.value T) P.axis)
        (correction nu U a s T left right)).re| ≤
      (K * r + (∫ t in a..s, cell0.majorant t) + ∫ t in s..T, cell1.majorant t) +
        P.area * (1 / 2 * R ^ 2) := by
  let h := row nu L P (right.value T) P.axis
  let z := correction nu U a s T left right
  let w := u T - right.value T - z
  have T0 : T ∈ Icc 0 T := ⟨start.trans (first.trans second), le_rfl⟩
  have fu := path.inX T0
  have fv := inX (right.finite T) 0 L
  have sv := right.solenoidal T
  have su := solenoidal T T0
  obtain ⟨fw, bw⟩ := sharp_remainder_pairing_le left right start first second path solenoidal
    evolution incoming mean knonneg incoming_price cell0 cell1
  have fz : Summable (fun l => contract (h l) (z l)) :=
    (hasSum_sum_of_ne_finset_zero (s := knownCarrier F left right) fun l hl => by
      simp only [z, correction_onCarrier left right force first second l hl, contract,
        PiLp.zero_apply, mul_zero, Finset.sum_const_zero]).summable
  have split : pairing h (u T - right.value T) = pairing h w + pairing h z := by
    rw [show u T - right.value T = w + z by dsimp only [w]; abel]
    exact pairing_add fw fz
  rw [HeatSignedCollarTraction.physical_sub_apply P fu fv moment
    (inH (right.finite T) 0 L) forcing su sv]
  change |(pairing h (u T - right.value T)).re +
    (pressureTraction L P (pressure L (u T - right.value T) (u T - right.value T)) P.axis).re -
    (pairing h z).re| ≤ _
  rw [split, Complex.add_re]
  rw [show ((pairing h w).re + (pairing h z).re) +
      (pressureTraction L P (pressure L (u T - right.value T) (u T - right.value T)) P.axis).re -
      (pairing h z).re = (pairing h w).re +
      (pressureTraction L P (pressure L (u T - right.value T) (u T - right.value T)) P.axis).re by ring]
  have diagonal := pressure_diag_le le_rfl (fu.sub fv) (solenoidal_sub su sv) terminal_mean
  have quadratic := ((PiLp.norm_apply_le _ P.axis).trans
    (pressure_trace_le_normS P diagonal.1)).trans
      (mul_le_mul_of_nonneg_left diagonal.2 P.area_nonneg)
  have square := pow_le_pow_left₀ (normRho_nonneg 0 L (u T - right.value T)) terminal_radius 2
  exact (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans bw)
    ((Complex.abs_re_le_norm _).trans (quadratic.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left square (by norm_num)) P.area_nonneg))))

end
end Navier.Stokes3Analytic.Observation.HeatMixedColumnTime

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.pairing_heatIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.pairing_heatIntegral_eq

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.ColumnCell.control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.ColumnCell.control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.remainder_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.remainder_pairing_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.original_row_physical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.original_row_physical_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.SharpCell.control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.SharpCell.control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.sharp_remainder_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.sharp_remainder_pairing_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.sharp_original_row_physical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedColumnTime.sharp_original_row_physical_le
