import Navier.Stokes3Analytic.Reference.PhysicalTimePolynomial
import Navier.Stokes3Analytic.Gluing

/-! Two finite polynomial references for the same unweighted mild solution. -/

namespace Navier.Stokes3Analytic.Observation.TwoSlab

open Set Filter Topology MeasureTheory Bilinear Mild Local Continuation
open Reference FinitePath PhysicalTimePolynomial PolynomialBarrier
open scoped ENNReal

set_option autoImplicit false

/-- Subtract the exact homogeneous contribution and apply the zero-incoming comparison
with a tube reduced by the greatest homogeneous contribution on the slab. -/
private theorem le_envelope_with_initial {α h b η : ℝ} {S : Finset ℕ} {δ : ℕ → ℝ} {R : ℝ → ℝ}
    (rate_nonneg : 0 ≤ α) (time : 0 ≤ h) (incoming_nonneg : 0 ≤ η)
    (nonneg : ∀ q ∈ S, 0 ≤ δ q)
    (denominators : ∀ q ∈ S, 0 < 1 - α * h / ((q : ℝ) + 2))
    (check : η * Real.exp (α * h) + envelope α S δ h < b)
    (continuous : ContinuousOn R (Icc 0 h)) (initial : R 0 ≤ η)
    (slope_bound : ∀ x ∈ Ico 0 h, R x < b → ∀ a, α * R x + residual S δ x < a →
      ∃ᶠ z in 𝓝[>] x, slope R x z < a) :
    ∀ x ∈ Icc 0 h, R x ≤ η * Real.exp (α * x) + envelope α S δ x ∧ R x < b := by
  let F (x : ℝ) := η * Real.exp (α * x)
  let Y (x : ℝ) := R x - F x
  have F_mono (x : ℝ) (hx : x ≤ h) : F x ≤ F h :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx rate_nonneg))
      incoming_nonneg
  have F_deriv (x : ℝ) : HasDerivAt F (α * F x) x := by
    simpa only [F, id_eq, mul_one, mul_assoc, mul_left_comm, mul_comm] using
      ((((hasDerivAt_id x).const_mul α).exp).const_mul η)
  have hy : ContinuousOn Y (Icc 0 h) :=
    continuous.sub (fun x _ => (F_deriv x).continuousAt.continuousWithinAt)
  have y0 : Y 0 ≤ 0 := by simpa [Y, F, sub_nonpos] using initial
  have shift_slope (x : ℝ) (hx : x ∈ Ico 0 h) (below : Y x < b - F h) (a : ℝ)
      (above : α * Y x + residual S δ x < a) : ∃ᶠ z in 𝓝[>] x, slope Y x z < a := by
    have Rbelow : R x < b := by
      change R x - F x < b - F h at below
      linarith [F_mono x hx.2.le]
    let ε := (a - (α * Y x + residual S δ x)) / 2
    have εpos : 0 < ε := by dsimp [ε]; linarith
    have aboveR : α * R x + residual S δ x < a + α * F x - ε := by
      dsimp [ε, Y] at *
      linarith
    have nearF : ∀ᶠ z in 𝓝[>] x, α * F x - ε < slope F x z :=
      ((F_deriv x).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
        (Ioi_mem_nhds (sub_lt_self _ εpos))
    refine ((slope_bound x hx Rbelow _ aboveR).and_eventually nearF).mono fun z hz => ?_
    have identity : slope Y x z = slope R x z - slope F x z := by
      simp only [slope_def_field, Y, ← sub_div]
      congr 1
      ring
    rw [identity]
    linarith [hz.1, hz.2]
  have bounds := le_envelope (R := Y) (b := b - F h) rate_nonneg time nonneg denominators
    (by change envelope α S δ h < b - (η * Real.exp (α * h)); linarith) hy y0 shift_slope
  intro x hx
  obtain ⟨le, lt⟩ := bounds x hx
  change R x - F x ≤ _ at le
  change R x - F x < _ at lt
  change R x ≤ F x + _ ∧ _
  exact ⟨by linarith, by linarith [F_mono x hx.2]⟩

/-- Each slab has its own exact elapsed-time coefficients, signed carrier and caps. -/
structure Slab where
  duration : ℝ
  carrier : Finset Mode
  coeff : Fin 4 → Coeff
  massCap : Fin 4 → ℝ
  momentCap : Fin 4 → ℝ
  defectCap : ℕ → ℝ
  tube : ℝ

noncomputable abbrev Slab.value (s : Slab) : ℝ → Coeff := PhysicalTimePolynomial.value s.coeff

noncomputable def Slab.velocity (s : Slab) : ℝ := ∑ j : Fin 4, s.massCap j * s.duration ^ (j : ℕ)

noncomputable def Slab.moment (s : Slab) : ℝ := ∑ j : Fin 4, s.momentCap j * s.duration ^ (j : ℕ)

noncomputable def Slab.growthRate (s : Slab) (nu : ℝ) : ℝ := Continuation.rate nu s.moment s.velocity s.tube

/-- The separate original-force carrier contributes only to the linear part of the residual. -/
def Slab.residualCarrier (s : Slab) (F : Finset Mode) : Finset Mode :=
  (s.carrier ∪ F) ∪ Residual.sumCarrier s.carrier s.carrier

structure Slab.Caps (s : Slab) (nu : ℝ) (L : Lengths) (U : Coeff) (F : Finset Mode) : Prop where
  time : 0 < s.duration
  finite : ∀ j, OnCarrier s.carrier (s.coeff j)
  solenoidal : ∀ j, Solenoidal L (s.coeff j)
  mass : ∀ j, (∑ l ∈ s.carrier, ‖s.coeff j l‖) ≤ s.massCap j
  moment : ∀ j, (∑ l ∈ s.carrier, ‖kappa L l‖ * ‖s.coeff j l‖) ≤ s.momentCap j
  residual : ∀ j : Fin 7, (∑ l ∈ s.residualCarrier F,
    ‖Residual.residualCoefficients nu L 2 U s.coeff j l‖) ≤ s.defectCap j

/-- The incoming homogeneous and per-power defect contributions are checked separately.
An exactly zero incoming radius needs no homogeneous growth estimate. -/
structure Slab.Check (s : Slab) (nu η G D r : ℝ) : Prop where
  growth : 0 < η → Real.exp (s.growthRate nu * s.duration) ≤ G
  denominators : ∀ q ∈ Finset.range 7, 0 < 1 - s.growthRate nu * s.duration / ((q : ℝ) + 2)
  defect : envelope (s.growthRate nu) (Finset.range 7) s.defectCap s.duration ≤ D
  outgoing : G * η + D ≤ r
  strict : r < s.tube

private theorem Slab.Caps.value_onCarrier {s : Slab} {nu : ℝ} {L : Lengths} {U : Coeff} {F : Finset Mode}
    (caps : s.Caps nu L U F) (t : ℝ) : OnCarrier s.carrier (s.value t) := by
  rw [Slab.value, value_eq]
  exact Residual.polynomial_onCarrier caps.finite t

private theorem Slab.Caps.residual_onCarrier {s : Slab} {nu : ℝ} {L : Lengths} {U : Coeff} {F : Finset Mode}
    (caps : s.Caps nu L U F) (source : OnCarrier F U) (j : Fin 7) :
    OnCarrier (s.residualCarrier F) (Residual.residualCoefficients nu L 2 U s.coeff j) := by
  have linear := Residual.linear_coefficients_onCarrier (source.mono Finset.subset_union_right)
    (fun j => (caps.finite j).mono Finset.subset_union_left) nu L 2 j
  exact (linear.mono Finset.subset_union_left).add
    ((Residual.convection_coefficients_onCarrier caps.finite L j).mono Finset.subset_union_right)

private theorem Slab.Caps.defect_le {s : Slab} {nu : ℝ} {L : Lengths} {U : Coeff} {F : Finset Mode}
    (caps : s.Caps nu L U F) (source : OnCarrier F U) {t : ℝ} (time : 0 ≤ t) :
    normRho 0 L (defect nu L U s.coeff t) ≤ PolynomialBarrier.residual (Finset.range 7) s.defectCap t := by
  let d := Residual.residualCoefficients nu L 2 U s.coeff
  rw [defect_eq caps.finite, normRho_eq_sum (Residual.polynomial_onCarrier (caps.residual_onCarrier source) t),
    PolynomialBarrier.residual, ← Fin.sum_univ_eq_sum_range]
  simp only [Trace.weight_zero, one_mul]
  calc
    _ ≤ ∑ l ∈ s.residualCarrier F, ∑ j : Fin 7, ‖d j l‖ * t ^ (j : ℕ) := by
      refine Finset.sum_le_sum fun l _ => ?_
      simp only [Residual.polynomial, Finset.sum_apply, Pi.smul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg time _), mul_comm]
    _ = ∑ j : Fin 7, (∑ l ∈ s.residualCarrier F, ‖d j l‖) * t ^ (j : ℕ) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (caps.residual j) (pow_nonneg time _)

/-- Recenter only the reference. The mild solution's datum on this slab is its own actual value. -/
private theorem Slab.Caps.bound {s : Slab} {nu η G D r : ℝ} {L : Lengths} {U u₀ : Coeff}
    {F : Finset Mode} {u : ℝ → Coeff} (viscous : 0 < nu) (force_support : OnCarrier F U)
    (caps : s.Caps nu L U F) (check : s.Check nu η G D r) (incoming_nonneg : 0 ≤ η)
    (path : PathIn 0 L s.duration u) (solenoidal : ∀ t ∈ Icc 0 s.duration, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 s.duration, u t = mild nu L u₀ (Residual.forcing nu L U) u t)
    (dissipation : (∫⁻ t in Ioc 0 s.duration, Dissipation.dissipation 0 L (u t)) ≠ ∞)
    (initial : normRho 0 L (u 0 - s.value 0) ≤ η) :
    (∀ t ∈ Icc 0 s.duration, normRho 0 L (u t - s.value t) < s.tube) ∧
      normRho 0 L (u s.duration - s.value s.duration) ≤ r := by
  have carrier (j : Fin 7) := caps.residual_onCarrier force_support j
  have reference := supplies_reference (U := s.coeff 0) rfl caps.finite nu L s.duration caps.solenoidal
  have caps_at (t : ℝ) (ht : t ∈ Icc 0 s.duration) :
      normRho 0 L (s.value t) ≤ s.velocity ∧ H 0 L (s.value t) ≤ s.moment := by
    exact value_caps caps.finite L (fun j => by
      simpa only [normRho_eq_sum (caps.finite j), Trace.weight_zero, one_mul] using caps.mass j)
      (fun j => by
        simpa only [H_eq_sum (caps.finite j), Trace.weight_zero, one_mul] using caps.moment j) ht
  have Dnonneg : 0 ≤ s.moment := (tsum_nonneg (Regularity.moment_term_nonneg 0 L _)).trans
    (caps_at 0 ⟨le_rfl, caps.time.le⟩).2
  have Vnonneg : 0 ≤ s.velocity := (normRho_nonneg 0 L _).trans (caps_at 0 ⟨le_rfl, caps.time.le⟩).1
  have δnonneg (q : ℕ) (hq : q ∈ Finset.range 7) : 0 ≤ s.defectCap q :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (caps.residual ⟨q, Finset.mem_range.mp hq⟩)
  obtain ⟨continuous, slopes⟩ := Error.dini_of_reference_time_residual (u := u) (v := s.value)
    (d := defect nu L U s.coeff) (ε := PolynomialBarrier.residual (Finset.range 7) s.defectCap) viscous
    path reference.path solenoidal reference.solenoidal
    (fun l => (continuous_const : Continuous fun _ : ℝ => Residual.diagonal nu L U l).continuousOn)
    evolution (fun l => (Residual.cell_residual_continuous caps.finite nu L (-1) 2 U l).continuousOn)
    (fun t _ => by rw [defect_eq caps.finite]; exact inX (Residual.polynomial_onCarrier carrier t) 0 L)
    (fun l x _ y _ _ => by
      simpa only [Slab.value, PhysicalTimePolynomial.value, defect, PhysicalTimePolynomial.rate,
        Residual.forcing, Pi.add_apply, Pi.sub_apply] using Residual.cubic_duhamel nu L U (-1) 2 s.coeff x y l)
    (fun t ht => (caps_at t ht).1) reference.firstMoment (fun t ht => (caps_at t ht).2)
    (continuous_residual _ _).continuousOn (fun _ ht => caps.defect_le force_support ht.1)
    dissipation reference.finiteDissipation
  have homogeneous : η * Real.exp (s.growthRate nu * s.duration) ≤ G * η := by
    rcases incoming_nonneg.eq_or_lt with zero | pos
    · simp [← zero]
    exact (mul_le_mul_of_nonneg_left (check.growth pos) incoming_nonneg).trans_eq (mul_comm _ _)
  have total := (add_le_add homogeneous check.defect).trans check.outgoing
  have bound := le_envelope_with_initial (rate_nonneg viscous Dnonneg) caps.time.le incoming_nonneg
    δnonneg check.denominators (total.trans_lt check.strict) continuous initial
    (fun t ht below a above => slopes t ht a
      ((polynomial_le viscous Vnonneg (normRho_nonneg 0 L _) below.le).trans_lt above))
  exact ⟨fun t ht => (bound t ht).2, (bound s.duration ⟨caps.time.le, le_rfl⟩).1.trans total⟩

/-- Time translation at the true solution's current value retains its original constant force. -/
private theorem translate_solution {nu a h T : ℝ} {L : Lengths} {U : Coeff} {u : ℝ → Coeff}
    (ha : 0 ≤ a) (finish : h + a ≤ T) (path : PathIn 0 L T u)
    (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T, u t = mild nu L U (Residual.forcing nu L U) u t)
    (dissipation : (∫⁻ t in Ioc 0 T, Dissipation.dissipation 0 L (u t)) ≠ ∞) :
    PathIn 0 L h (Gluing.translate a u) ∧
      (∀ t ∈ Icc 0 h, Solenoidal L ((Gluing.translate a u) t)) ∧
      (∀ t ∈ Icc 0 h, Gluing.translate a u t =
        mild nu L (u a) (Residual.forcing nu L U) (Gluing.translate a u) t) ∧
      (∫⁻ t in Ioc 0 h, Dissipation.dissipation 0 L (Gluing.translate a u t)) ≠ ∞ := by
  have fits : MapsTo (fun t => t + a) (Icc 0 h) (Icc 0 T) := fun t ht =>
    ⟨by linarith [ht.1], (add_le_add_left ht.2 a).trans finish⟩
  obtain ⟨_, adm⟩ := Error.exists_admissible (le_refl (0 : ℝ)) path solenoidal
  refine ⟨pathIn_of_lift (fun t ht => path.inX (fits ht))
    ((PathIn.continuousOn_lift path).comp (continuous_add_const a).continuousOn fits),
    (fun t ht => solenoidal (t + a) (fits ht)), ?_, ?_⟩
  · intro t ht
    have shift : t + a - a = t := by ring
    have order : a ≤ t + a := by linarith [ht.1]
    change u (t + a) = mild nu L (u a) (Gluing.translate a (Residual.forcing nu L U))
      (Gluing.translate a u) t
    rw [show mild nu L (u a) (Gluing.translate a (Residual.forcing nu L U)) (Gluing.translate a u) t =
      Gluing.mildFrom nu L a (u a) (Residual.forcing nu L U) u (t + a) by
        simpa only [shift] using Gluing.mild_translate nu L a (u a) (Residual.forcing nu L U) u (t + a)]
    rw [evolution (t + a) (fits ht)]
    rw [Gluing.mild_split (g := Residual.forcing nu L U) ha order
      (fun l => (continuous_const : Continuous fun _ : ℝ => Residual.diagonal nu L U l).continuousOn)
      (fun l => (adm.continuousOn_B l).mono (Icc_subset_Icc_right (fits ht).2)),
      ← evolution a ⟨ha, order.trans (fits ht).2⟩]
  · have preimage : (fun t : ℝ => t + a) ⁻¹' Ioc a (h + a) = Ioc 0 h := by
      ext t
      change (a < t + a ∧ t + a ≤ h + a) ↔ 0 < t ∧ t ≤ h
      constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
    have shift := (measurePreserving_add_right (volume : Measure ℝ) a).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (f := fun t => Dissipation.dissipation 0 L (u t))
      (Ioc a (h + a))
    rw [preimage] at shift
    change (∫⁻ t in Ioc 0 h, Dissipation.dissipation 0 L (u (t + a))) ≠ ∞
    rw [shift]
    exact ne_top_of_le_ne_top dissipation (lintegral_mono_set (Ioc_subset_Ioc ha finish))

/-- The finite discrepancy charges modes present on either side of the seam. -/
theorem norm_anchor_eq_sum {L : Lengths} {S₀ S₁ : Finset Mode} {z₀ z₁ : Coeff}
    (old : OnCarrier S₀ z₀) (new : OnCarrier S₁ z₁) :
    normRho 0 L (z₀ - z₁) = ∑ l ∈ S₀ ∪ S₁, ‖z₀ l - z₁ l‖ := by
  have support := (old.mono (R := S₀ ∪ S₁) Finset.subset_union_left).sub
    (new.mono Finset.subset_union_right)
  rw [normRho_eq_sum support]
  simp only [Trace.weight_zero, one_mul, Pi.sub_apply]

/-- The two references may disagree at the seam. The global mild solution and the projected
force are the same on both slabs. The new incoming radius pays for the old true endpoint
error and the full signed union-carrier discrepancy. Both strict tubes hold on their closed
slabs, and each certified outgoing radius bounds the actual endpoint error. -/
theorem two_slab_error {nu G₀ D₀ r₀ η G₁ D₁ r₁ J : ℝ} {L : Lengths} {U : Coeff}
    {F : Finset Mode} {u : ℝ → Coeff} (first next : Slab) (viscous : 0 < nu)
    (force_support : OnCarrier F U) (initial : first.coeff 0 = U)
    (first_caps : first.Caps nu L U F) (next_caps : next.Caps nu L U F)
    (first_check : first.Check nu 0 G₀ D₀ r₀) (next_check : next.Check nu η G₁ D₁ r₁)
    (jump : (∑ l ∈ first.carrier ∪ next.carrier, ‖first.value first.duration l - next.coeff 0 l‖) ≤ J)
    (carry : r₀ + J ≤ η)
    (path : PathIn 0 L (first.duration + next.duration) u)
    (solenoidal : ∀ t ∈ Icc 0 (first.duration + next.duration), Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 (first.duration + next.duration),
      u t = mild nu L U (Residual.forcing nu L U) u t)
    (dissipation : (∫⁻ t in Ioc 0 (first.duration + next.duration), Dissipation.dissipation 0 L (u t)) ≠ ∞) :
    (∀ t ∈ Icc 0 first.duration, normRho 0 L (u t - first.value t) < first.tube) ∧
    normRho 0 L (u first.duration - first.value first.duration) ≤ r₀ ∧
    normRho 0 L (u first.duration - next.value 0) ≤ η ∧
    (∀ t ∈ Icc 0 next.duration, normRho 0 L (u (t + first.duration) - next.value t) < next.tube) ∧
    normRho 0 L (u (first.duration + next.duration) - next.value next.duration) ≤ r₁ := by
  have end_le : first.duration ≤ first.duration + next.duration := le_add_of_nonneg_right next_caps.time.le
  have inside : Icc 0 first.duration ⊆ Icc 0 (first.duration + next.duration) := Icc_subset_Icc_right end_le
  have rest : u 0 = first.value 0 := by
    rw [show first.value 0 = first.coeff 0 from value_zero _, initial,
      evolution 0 (inside ⟨le_rfl, first_caps.time.le⟩), Gluing.mild_zero]
  obtain ⟨first_tube, endpoint⟩ := first_caps.bound viscous force_support first_check le_rfl
    (PathIn.mono path end_le) (fun t ht => solenoidal t (inside ht)) (fun t ht => evolution t (inside ht))
    (ne_top_of_le_ne_top dissipation (lintegral_mono_set (Ioc_subset_Ioc_right end_le)))
    (by rw [rest, sub_self, normRho_zero])
  have old_support := first_caps.value_onCarrier first.duration
  have new_support := next_caps.finite 0
  have jump_bound := (norm_anchor_eq_sum (L := L) old_support new_support).trans_le jump
  have actual_incoming : normRho 0 L (u first.duration - next.value 0) ≤ η := by
    rw [show next.value 0 = next.coeff 0 from value_zero _,
      ← sub_add_sub_cancel (u first.duration) (first.value first.duration) (next.coeff 0)]
    exact (normRho_add_le
      ((path.inX (inside ⟨first_caps.time.le, le_rfl⟩)).sub (inX old_support 0 L))
      ((inX old_support 0 L).sub (inX new_support 0 L))).trans ((add_le_add endpoint jump_bound).trans carry)
  obtain ⟨path', solenoidal', evolution', dissipation'⟩ := translate_solution first_caps.time.le
    (le_of_eq (add_comm _ _)) path solenoidal evolution dissipation
  obtain ⟨next_tube, terminal⟩ := next_caps.bound viscous force_support next_check
    ((normRho_nonneg 0 L _).trans actual_incoming) path' solenoidal' evolution' dissipation'
    (by simpa only [Gluing.translate, zero_add] using actual_incoming)
  exact ⟨first_tube, endpoint, actual_incoming, next_tube,
    by simpa only [Gluing.translate, add_comm next.duration first.duration] using terminal⟩

end Navier.Stokes3Analytic.Observation.TwoSlab

/-- info: 'Navier.Stokes3Analytic.Observation.TwoSlab.norm_anchor_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.TwoSlab.norm_anchor_eq_sum

/-- info: 'Navier.Stokes3Analytic.Observation.TwoSlab.two_slab_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.TwoSlab.two_slab_error
