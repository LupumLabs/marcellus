import Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction

/-! The signed two-piece collar at its actual finite physical centre.
Every allowance sees the row at the corrected centre. Terminal first-moment
and all-frequency radius premises remain explicit. -/

namespace Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical

open Set MeasureTheory Bilinear Mild Local Trace Pressure Physical
open HeatIntegral HeatTerminal HeatRow HeatSignedCollar HeatSignedCollarTraction
open Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

/-- The signed correction is part of the finite terminal velocity centre. -/
def centre {L : Lengths} (nu : ℝ) (U : Coeff) (a s T : ℝ)
    (left right : FinitePiece L) : Coeff :=
  right.value T + correction nu U a s T left right

theorem centre_onCarrier {nu a s T : ℝ} {L : Lengths} {U : Coeff} {F : Finset Mode}
    (left right : FinitePiece L) (force : OnCarrier F U) (first : a ≤ s) (second : s ≤ T) :
    OnCarrier (knownCarrier F left right) (centre nu U a s T left right) := by
  apply OnCarrier.add
  · exact (right.finite T).mono (by intro l hl; simp [knownCarrier, hl])
  · exact correction_onCarrier left right force first second

private theorem integral_source_eq {nu T a b : ℝ} {L : Lengths} {U : Coeff}
    (v : FinitePiece L) (start : 0 ≤ a) (order : a ≤ b) (finish : b ≤ T) :
    heatIntegral nu L T a b (fun t => Reference.Residual.forcing nu L U t -
      B L (v.value t) (v.value t) + v.defect nu U t) =
        heatIntegral nu L T a b (Reference.Residual.forcing nu L U) -
          heatIntegral nu L T a b (fun t => B L (v.value t) (v.value t)) +
            heatIntegral nu L T a b (v.defect nu U) := by
  have inside : Icc a b ⊆ Icc 0 T := Icc_subset_Icc start finish
  have ig := integrableOn_of_continuous (nu := nu) (L := L) (T := T) order
    (fun _ => continuousOn_const : ∀ l, ContinuousOn
      (fun t => Reference.Residual.forcing nu L U t l) (Icc a b))
  have ib := integrableOn_of_continuous (nu := nu) (L := L) (T := T) order
    (fun l => (v.continuousOn_B T l).mono inside)
  have id := integrableOn_of_continuous (nu := nu) (L := L) (T := T) order
    (fun l => (v.continuousOn_defect nu U T l).mono inside)
  simp only [HeatTerminal.IntegrableOn, S] at ig ib id
  funext l
  simp only [heatIntegral, Pi.add_apply, Pi.sub_apply, S, smul_add, smul_sub]
  have split := intervalIntegral.integral_add ((ig l).sub (ib l)) (id l)
  rw [intervalIntegral.integral_sub (ig l) (ib l)] at split
  exact split

/-- Telescoping the actual reference equations removes both signed defects
and the seam. Thus centre legality follows from the physical reference
values and original force, without assuming a class for the correction. -/
theorem centre_eq {nu a s T : ℝ} {L : Lengths} {U : Coeff}
    (left right : FinitePiece L) (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T) :
    centre nu U a s T left right =
      S nu (T - a) L (left.value a) +
        (heatIntegral nu L T a s (Reference.Residual.forcing nu L U) +
          heatIntegral nu L T s T (Reference.Residual.forcing nu L U)) -
        (heatIntegral nu L T a s (fun t => B L (left.value t) (left.value t)) +
          heatIntegral nu L T s T (fun t => B L (right.value t) (right.value t))) := by
  have h0 := HeatIntegral.duhamel_eq (T := T) (left.reference_duhamel nu U a s)
    ⟨le_rfl, first⟩ ⟨first, le_rfl⟩ first
  have h1 := HeatIntegral.duhamel_eq (T := T) (right.reference_duhamel nu U s T)
    ⟨le_rfl, second⟩ ⟨second, le_rfl⟩ second
  rw [integral_source_eq left start first second] at h0
  rw [integral_source_eq right (start.trans first) second le_rfl] at h1
  have final_heat : S nu (T - T) L (right.value T) = right.value T := by
    funext l
    simp [S, heat]
  change S nu (T - s) L (left.value s) - S nu (T - a) L (left.value a) = _ at h0
  change S nu (T - T) L (right.value T) - S nu (T - s) L (right.value s) = _ at h1
  rw [final_heat] at h1
  have hs : S nu (T - s) L (seam left right s) =
      S nu (T - s) L (right.value s) - S nu (T - s) L (left.value s) := by
    funext l
    simp only [seam, S, Pi.sub_apply, smul_sub]
  unfold centre correction
  rw [hs]
  ext l i
  have h0i := congrArg (fun z : Coeff => z l i) h0
  have h1i := congrArg (fun z : Coeff => z l i) h1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.neg_apply] at h0i h1i ⊢
  linear_combination h0i + h1i

private theorem integral_mean {nu T a b : ℝ} {L : Lengths} {f : ℝ → Coeff}
    (order : a ≤ b) (mean : ∀ t ∈ Icc a b, MeanZero (f t)) :
    MeanZero (heatIntegral nu L T a b f) := by
  change (∫ t in a..b, S nu (T - t) L (f t) 0) = 0
  calc
    _ = ∫ _t in a..b, (0 : Vector) := intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le order] at ht
      simp only [S, show f t 0 = 0 from mean t ht, smul_zero]
    _ = 0 := intervalIntegral.integral_zero

private theorem integral_solenoidal {nu T a b : ℝ} {L : Lengths} {f : ℝ → Coeff}
    (order : a ≤ b) (int : HeatTerminal.IntegrableOn nu L T f a b)
    (solenoidal : ∀ t ∈ Icc a b, Solenoidal L (f t)) :
    Solenoidal L (heatIntegral nu L T a b f) := by
  intro l
  change dot L l (heatIntegral nu L T a b f l) = 0
  rw [dot_eq_inner, ← innerSL_apply_apply, heatIntegral,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (int l)]
  calc
    _ = ∫ _t in a..b, (0 : ℂ) := intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le order] at ht
      rw [innerSL_apply_apply, ← dot_eq_inner]
      exact S_solenoidal nu (T - t) L (solenoidal t ht) l
    _ = 0 := intervalIntegral.integral_zero

private theorem integral_real {nu T a b : ℝ} {L : Lengths} {f : ℝ → Coeff}
    (order : a ≤ b) (int : HeatTerminal.IntegrableOn nu L T f a b)
    (real : ∀ t ∈ Icc a b, IsReal (f t)) : IsReal (heatIntegral nu L T a b f) := by
  have coord (l : Mode) (i : Fin 3) : heatIntegral nu L T a b f l i =
      ∫ t in a..b, S nu (T - t) L (f t) l i := by
    exact ((EuclideanSpace.proj (𝕜 := ℂ) i).intervalIntegral_comp_comm (int l)).symm
  intro l i
  rw [coord, coord, ← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le order] at ht
  exact S_isReal nu (T - t) L (real t ht) l i

theorem centre_class {nu a s T : ℝ} {L : Lengths} {U : Coeff}
    (left right : FinitePiece L) (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T)
    (realU : IsReal U) (solenoidalU : Solenoidal L U)
    (real_left : ∀ t, IsReal (left.value t)) (real_right : ∀ t, IsReal (right.value t))
    (mean_left : MeanZero (left.value a)) :
    IsReal (centre nu U a s T left right) ∧
      MeanZero (centre nu U a s T left right) ∧
        Solenoidal L (centre nu U a s T left right) := by
  have inside0 : Icc a s ⊆ Icc 0 T := Icc_subset_Icc start second
  have inside1 : Icc s T ⊆ Icc 0 T := Icc_subset_Icc (start.trans first) le_rfl
  have ig0 := integrableOn_of_continuous (nu := nu) (L := L) (T := T) first
    (fun _ => continuousOn_const : ∀ l, ContinuousOn
      (fun t => Reference.Residual.forcing nu L U t l) (Icc a s))
  have ig1 := integrableOn_of_continuous (nu := nu) (L := L) (T := T) second
    (fun _ => continuousOn_const : ∀ l, ContinuousOn
      (fun t => Reference.Residual.forcing nu L U t l) (Icc s T))
  have ib0 := integrableOn_of_continuous (nu := nu) (L := L) (T := T) first
    (fun l => (left.continuousOn_B T l).mono inside0)
  have ib1 := integrableOn_of_continuous (nu := nu) (L := L) (T := T) second
    (fun l => (right.continuousOn_B T l).mono inside1)
  have rg (t : ℝ) : IsReal (Reference.Residual.forcing nu L U t) :=
    Reference.Residual.diagonal_real realU nu L
  have mg (t : ℝ) : MeanZero (Reference.Residual.forcing nu L U t) := by
    simp [MeanZero, Reference.Residual.forcing, Reference.Residual.diagonal, kappa_zero]
  have sg (t : ℝ) : Solenoidal L (Reference.Residual.forcing nu L U t) := by
    intro l
    change dot L l (((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) • U l) = 0
    have zero : dot L l (U l) = 0 := solenoidalU l
    rw [dot_eq_inner, inner_smul_right, ← dot_eq_inner, zero, mul_zero]
  rw [centre_eq left right start first second]
  exact ⟨Local.IsReal.sub (Local.IsReal.add (S_isReal nu (T - a) L (real_left a))
      (Local.IsReal.add (integral_real first ig0 (fun t _ => rg t))
        (integral_real second ig1 (fun t _ => rg t))))
      (Local.IsReal.add (integral_real first ib0 (fun t _ => Reference.Residual.B_real (left.finite t)
        (real_left t) (real_left t)))
        (integral_real second ib1 (fun t _ => Reference.Residual.B_real (right.finite t)
          (real_right t) (real_right t)))),
    Local.MeanZero.sub (Local.MeanZero.add (S_meanZero nu (T - a) L mean_left)
      (Local.MeanZero.add (integral_mean first (fun t _ => mg t))
        (integral_mean second (fun t _ => mg t))))
      (Local.MeanZero.add (integral_mean first (fun t _ => B_meanZero L _ _))
        (integral_mean second (fun t _ => B_meanZero L _ _))),
    Mild.Solenoidal.sub (Local.Solenoidal.add (S_solenoidal nu (T - a) L (left.solenoidal a))
      (Local.Solenoidal.add (integral_solenoidal first ig0 (fun t _ => sg t))
        (integral_solenoidal second ig1 (fun t _ => sg t))))
      (Local.Solenoidal.add (integral_solenoidal first ib0 (fun t _ => B_solenoidal L _ _))
        (integral_solenoidal second ib1 (fun t _ => B_solenoidal L _ _)))⟩

/-- The corrected centre retains both mixed orders and the diagonal
pressure of the signed correction, before any norm is taken. -/
theorem centre_pressure {nu a s T : ℝ} {L : Lengths} {U : Coeff} {F : Finset Mode}
    (left right : FinitePiece L) (force : OnCarrier F U) (first : a ≤ s) (second : s ≤ T) :
    let z := correction nu U a s T left right
    pressure L (centre nu U a s T left right) (centre nu U a s T left right) =
      pressure L (right.value T) (right.value T) + pressure L (right.value T) z +
        pressure L z (right.value T) + pressure L z z := by
  have fb := inX (centre_onCarrier (nu := nu) left right force first second) 0 L
  have fv := inX (right.finite T) 0 L
  have split := pressure_sub le_rfl fb fv
  have diff : centre nu U a s T left right - right.value T = correction nu U a s T left right := by
    unfold centre
    abel
  rw [diff] at split
  dsimp only
  linear_combination split

theorem centre_supported {nu a s T : ℝ} {L : Lengths} {U : Coeff} {F : Finset Mode}
    {Λ : AddSubgroup Mode} (left right : FinitePiece L) (force : OnCarrier F U)
    (first : a ≤ s) (second : s ≤ T) (force_lattice : ∀ l ∈ F, l ∈ Λ)
    (left_lattice : ∀ l ∈ left.carrier, l ∈ Λ) (right_lattice : ∀ l ∈ right.carrier, l ∈ Λ) :
    Lattice.Supported Λ (centre nu U a s T left right) := by
  have carrier := centre_onCarrier (nu := nu) left right force first second
  have subset : ∀ l ∈ knownCarrier F left right, l ∈ Λ := by
    intro l hl
    have base : ∀ j ∈ F ∪ left.carrier ∪ right.carrier, j ∈ Λ := by
      intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · rcases Finset.mem_union.mp hj with hj | hj
        · exact force_lattice j hj
        · exact left_lattice j hj
      · exact right_lattice j hj
    rcases Finset.mem_union.mp hl with hl | hl
    · exact base l hl
    · obtain ⟨⟨p, q⟩, pq, rfl⟩ := Finset.mem_image.mp hl
      exact Λ.add_mem (base p (Finset.mem_product.mp pq).1) (base q (Finset.mem_product.mp pq).2)
  intro l outside
  exact carrier l (fun hl => outside (subset l hl))

/-- Full physical traction at the same signed finite centre. All input
columns and output frequencies are priced by `row(centre)`, and the only
terminal nonlinear debt is the complete diagonal pressure of `u-centre`.
The terminal first moment and full-lattice radius are supplied explicitly. -/
theorem physical_error_le {nu a s T K r R : ℝ} {L : Lengths} {U : Coeff} {F : Finset Mode}
    {Λ : AddSubgroup Mode} (P : Patch) (left right : FinitePiece L) {u : ℝ → Coeff}
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    (force : OnCarrier F U) (realU : IsReal U) (solenoidalU : Solenoidal L U)
    (real_left : ∀ t, IsReal (left.value t)) (real_right : ∀ t, IsReal (right.value t))
    (mean_left : MeanZero (left.value a))
    (force_lattice : ∀ l ∈ F, l ∈ Λ) (left_lattice : ∀ l ∈ left.carrier, l ∈ Λ)
    (right_lattice : ∀ l ∈ right.carrier, l ∈ Λ)
    (moment : InH 0 L (u T)) (mean_u : MeanZero (u T)) (support_u : Lattice.Supported Λ (u T))
    {f : Scalar} (forcing_pressure : InS 0 L f)
    (incoming : normRho 0 L (u a - left.value a) ≤ r) (knonneg : 0 ≤ K)
    (incoming_price : MultiplierBound Λ L
      (row nu L P (centre nu U a s T left right) P.axis) 0 nu (T - a) 0 K)
    (cell0 : RowCell Λ (row nu L P (centre nu U a s T left right) P.axis) nu T a s u left)
    (cell1 : RowCell Λ (row nu L P (centre nu U a s T left right) P.axis) nu T s T u right)
    (terminal_radius : normRho 0 L (u T - centre nu U a s T left right) ≤ R) :
    |axialTraction nu L P (u T) f - axialTraction nu L P (centre nu U a s T left right) f| ≤
      K * r + (∫ t in a..s, cell0.majorant t) + (∫ t in s..T, cell1.majorant t) +
        P.area * (1 / 2 * R ^ 2) := by
  have nonnegT := start.trans (first.trans second)
  have fu := path.inX ⟨nonnegT, le_rfl⟩
  have finite_b := centre_onCarrier (nu := nu) left right force first second
  have fb := inX finite_b 0 L
  have mb := inH finite_b 0 L
  have class_b := centre_class (nu := nu) left right start first second realU solenoidalU real_left real_right mean_left
  have hb := centre_supported (nu := nu) left right force first second force_lattice left_lattice right_lattice
  obtain ⟨finite, bound⟩ := remainder_rowMass_le left right start first second path solenoidal evolution
    incoming knonneg incoming_price cell0 cell1
  have diff : u T - centre nu U a s T left right =
      u T - right.value T - correction nu U a s T left right := by
    unfold centre
    abel
  rw [← diff] at finite bound
  exact axial_error_le_of_rowMass P fu fb moment mb forcing_pressure
    (solenoidal T ⟨nonnegT, le_rfl⟩) class_b.2.2 mean_u class_b.2.1 support_u hb
      terminal_radius finite bound

end
end Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_onCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_onCarrier

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_eq

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_class

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_pressure

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.centre_supported

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.physical_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical.physical_error_le
