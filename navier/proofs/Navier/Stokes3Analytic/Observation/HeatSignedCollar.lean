import Navier.Stokes3Analytic.Observation.HeatRow

/-! Signed transport of the actual defects of two finite C1 reference pieces.
The mild solution is never restarted at the collar or at the reference seam. -/

namespace Navier.Stokes3Analytic.Observation.HeatSignedCollar

open Set MeasureTheory Bilinear Mild Local HeatIntegral HeatTerminal HeatReference
open Reference Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

/-- One frozen reference piece, extended in its original physical time.
Only the reference and its actual derivative have a finite carrier. -/
structure FinitePiece (L : Lengths) where
  carrier : Finset Mode
  value : ℝ → Coeff
  rate : ℝ → Coeff
  finite : ∀ t, OnCarrier carrier (value t)
  finite_rate : ∀ t, OnCarrier carrier (rate t)
  derivative : ∀ t l, HasDerivAt (fun x => value x l) (rate t l) t
  continuous_rate : ∀ l, Continuous (fun t => rate t l)
  solenoidal : ∀ t, Solenoidal L (value t)

theorem FinitePiece.continuous_value {L : Lengths} (v : FinitePiece L) (l : Mode) :
    Continuous (fun t => v.value t l) :=
  continuous_iff_continuousAt.mpr fun t => (v.derivative t l).continuousAt

theorem FinitePiece.pathIn {L : Lengths} (v : FinitePiece L) (T : ℝ) :
    PathIn 0 L T v.value :=
  FinitePath.pathIn (fun t _ => v.finite t)
    (fun l _ => (v.continuous_value l).continuousOn)

theorem FinitePiece.continuousOn_B {L : Lengths} (v : FinitePiece L) (T : ℝ) (l : Mode) :
    ContinuousOn (fun t => B L (v.value t) (v.value t) l) (Icc 0 T) := by
  obtain ⟨M, admissible⟩ := Error.exists_admissible (ρ := 0) (T := T) le_rfl (v.pathIn T)
    (fun t _ => v.solenoidal t)
  exact admissible.continuousOn_B l

/-- The defect is defined from the same piece, derivative, and original force. -/
def FinitePiece.defect {L : Lengths} (v : FinitePiece L) (nu : ℝ) (U : Coeff) : ℝ → Coeff :=
  Residual.actual nu L U v.value v.rate

theorem FinitePiece.continuousOn_defect {L : Lengths} (v : FinitePiece L)
    (nu : ℝ) (U : Coeff) (T : ℝ) (l : Mode) :
    ContinuousOn (fun t => v.defect nu U t l) (Icc 0 T) := by
  change ContinuousOn (fun t => v.rate t l +
    ((nu * ‖kappa L l‖ ^ 2 : ℝ) : ℂ) • (v.value t l - U l) +
      B L (v.value t) (v.value t) l) (Icc 0 T)
  exact ((v.continuous_rate l).continuousOn.add
    (continuousOn_const.smul ((v.continuous_value l).continuousOn.sub continuousOn_const))).add
      (v.continuousOn_B T l)

/-- The reference equation follows from its actual derivative, not from a
certificate asserting the desired error equation. -/
theorem FinitePiece.reference_duhamel {L : Lengths} (v : FinitePiece L)
    (nu : ℝ) (U : Coeff) (a b : ℝ) :
    Error.Duhamel nu L a b v.value (fun t =>
      Residual.forcing nu L U t - B L (v.value t) (v.value t) + v.defect nu U t) :=
  fun l s _ t _ _ => Residual.duhamel_of_derivative nu L U v.value v.rate
    v.derivative v.continuous_rate s t l

/-- Error evolution uses the same original mild solution and the same force. -/
theorem FinitePiece.error_duhamel {nu a b T : ℝ} {L : Lengths} {U : Coeff}
    (v : FinitePiece L) {u : ℝ → Coeff} (start : 0 ≤ a) (finish : b ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Residual.forcing nu L U) u t) :
    Error.Duhamel nu L a b (u - v.value)
      (HeatReference.nonlinear L u v.value - v.defect nu U) := by
  have inside : Icc a b ⊆ Icc 0 T := Icc_subset_Icc start finish
  obtain ⟨M, admissible⟩ := Error.exists_admissible (ρ := 0) (T := T) le_rfl path solenoidal
  exact Error.coeff_error (nu := nu) (ρ := 0) (a := a) (b := b) (L := L)
    (g := Residual.forcing nu L U) (u := u) (v := v.value) (d := v.defect nu U)
    le_rfl (fun t ht => path.inX (inside ht))
    (fun t _ => inX (v.finite t) 0 L) (fun t ht => solenoidal t (inside ht))
    (fun t _ => v.solenoidal t) (fun _ => continuousOn_const)
    (fun l => (admissible.continuousOn_B l).mono inside)
    (fun l => (v.continuousOn_B T l).mono inside)
    (fun l => (v.continuousOn_defect nu U T l).mono inside)
    (Error.duhamel_of_mild (nu := nu) (L := L) (T := T) (a := a) (b := b)
      (g := Residual.forcing nu L U) (u := u) (fun _ => continuousOn_const) admissible.continuousOn_B
      evolution start finish) (v.reference_duhamel nu U a b)

theorem FinitePiece.continuousOn_nonlinear {T : ℝ} {L : Lengths} (v : FinitePiece L)
    {u : ℝ → Coeff} (path : PathIn 0 L T u)
    (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t)) (l : Mode) :
    ContinuousOn (fun t => HeatReference.nonlinear L u v.value t l) (Icc 0 T) := by
  obtain ⟨M, admissible⟩ := Error.exists_admissible (ρ := 0) (T := T) le_rfl path solenoidal
  apply ((v.continuousOn_B T l).sub (admissible.continuousOn_B l)).congr
  intro t ht
  exact (congrFun (Error.B_error (ρ := 0) le_rfl (solenoidal t ht) (v.solenoidal t)
    (path.inX ht) (inX (v.finite t) 0 L)) l).symm

/-- `J=v⁺-v⁻`; the error of the unchanged solution jumps by `-J`. -/
def seam {L : Lengths} (left right : FinitePiece L) (s : ℝ) : Coeff :=
  right.value s - left.value s

theorem error_seam {L : Lengths} (left right : FinitePiece L) (s : ℝ) (u : ℝ → Coeff) :
    u s - right.value s = (u s - left.value s) - seam left right s := by
  unfold seam
  abel

/-- The known signed defect and seam correction, excluding `u(a)-left(a)`.
For `a<s`, `left(a)` is the incoming right trace; no earlier seam is charged. -/
def correction {L : Lengths} (nu : ℝ) (U : Coeff) (a s T : ℝ)
    (left right : FinitePiece L) : Coeff :=
  -heatIntegral nu L T a s (left.defect nu U) -
    heatIntegral nu L T s T (right.defect nu U) - S nu (T - s) L (seam left right s)

private theorem integral_sub {nu T a b : ℝ} {L : Lengths} {f g : ℝ → Coeff}
    (hf : HeatTerminal.IntegrableOn nu L T f a b)
    (hg : HeatTerminal.IntegrableOn nu L T g a b) :
    heatIntegral nu L T a b (f - g) =
      heatIntegral nu L T a b f - heatIntegral nu L T a b g := by
  funext l
  simp only [heatIntegral, S, Pi.sub_apply, smul_sub]
  exact intervalIntegral.integral_sub (hf l) (hg l)

private theorem heat_sub (nu t : ℝ) (L : Lengths) (x y : Coeff) :
    S nu t L (x - y) = S nu t L x - S nu t L y := by
  funext l
  simp only [S, Pi.sub_apply, smul_sub]

/-- The two actual error equations telescope while retaining the sign of
every known defect and the nonzero seam. The unknown error is not truncated. -/
theorem two_piece_error_eq {nu a s T : ℝ} {L : Lengths} {U : Coeff}
    (left right : FinitePiece L) {u : ℝ → Coeff}
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T)
    (path : PathIn 0 L T u) (solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 T,
      u t = mild nu L U (Residual.forcing nu L U) u t) :
    u T - right.value T - correction nu U a s T left right =
      S nu (T - a) L (u a - left.value a) +
        heatIntegral nu L T a s (HeatReference.nonlinear L u left.value) +
        heatIntegral nu L T s T (HeatReference.nonlinear L u right.value) := by
  have s0 := start.trans first
  have sub0 : Icc a s ⊆ Icc 0 T := Icc_subset_Icc start second
  have sub1 : Icc s T ⊆ Icc 0 T := Icc_subset_Icc s0 le_rfl
  have n0 := HeatTerminal.integrableOn_of_continuous (nu := nu) (L := L) (T := T) first
    (fun l => (left.continuousOn_nonlinear path solenoidal l).mono sub0)
  have n1 := HeatTerminal.integrableOn_of_continuous (nu := nu) (L := L) (T := T) second
    (fun l => (right.continuousOn_nonlinear path solenoidal l).mono sub1)
  have d0 := HeatTerminal.integrableOn_of_continuous (nu := nu) (L := L) (T := T) first
    (fun l => (left.continuousOn_defect nu U T l).mono sub0)
  have d1 := HeatTerminal.integrableOn_of_continuous (nu := nu) (L := L) (T := T) second
    (fun l => (right.continuousOn_defect nu U T l).mono sub1)
  have h0 := HeatIntegral.duhamel_eq (T := T)
    (left.error_duhamel start second path solenoidal evolution)
    ⟨le_rfl, first⟩ ⟨first, le_rfl⟩ first
  have h1 := HeatIntegral.duhamel_eq (T := T)
    (right.error_duhamel s0 le_rfl path solenoidal evolution)
    ⟨le_rfl, second⟩ ⟨second, le_rfl⟩ second
  rw [integral_sub n0 d0] at h0
  rw [integral_sub n1 d1] at h1
  change S nu (T - s) L (u s - left.value s) - S nu (T - a) L (u a - left.value a) = _ at h0
  change S nu (T - T) L (u T - right.value T) - S nu (T - s) L (u s - right.value s) = _ at h1
  have final_heat : S nu (T - T) L (u T - right.value T) = u T - right.value T := by
    funext l
    simp [S, heat]
  rw [final_heat, error_seam left right s u, heat_sub] at h1
  unfold correction
  change (u T - right.value T) -
    (S nu (T - s) L (u s - left.value s) - S nu (T - s) L (seam left right s)) = _ at h1
  ext l i
  have h0i := congrArg (fun z : Coeff => z l i) h0
  have h1i := congrArg (fun z : Coeff => z l i) h1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.neg_apply] at h0i h1i ⊢
  linear_combination h0i + h1i

/-- The complete finite known carrier includes all convolution outputs. -/
def knownCarrier {L : Lengths} (force : Finset Mode) (left right : FinitePiece L) : Finset Mode :=
  let S := force ∪ left.carrier ∪ right.carrier
  S ∪ Residual.sumCarrier S S

theorem correction_onCarrier {nu a s T : ℝ} {L : Lengths} {U : Coeff} {F : Finset Mode}
    (left right : FinitePiece L) (force : OnCarrier F U) (first : a ≤ s) (second : s ≤ T) :
    OnCarrier (knownCarrier F left right) (correction nu U a s T left right) := by
  let C := F ∪ left.carrier ∪ right.carrier
  have fC : OnCarrier C U := force.mono (by intro l hl; simp [C, hl])
  have lC (t : ℝ) : OnCarrier C (left.value t) :=
    (left.finite t).mono (by intro l hl; simp [C, hl])
  have rC (t : ℝ) : OnCarrier C (right.value t) :=
    (right.finite t).mono (by intro l hl; simp [C, hl])
  have ld (t : ℝ) : OnCarrier (knownCarrier F left right) (left.defect nu U t) :=
    Residual.actual_onCarrier fC (lC t)
      ((left.finite_rate t).mono (by intro l hl; simp [C, hl])) nu L
  have rd (t : ℝ) : OnCarrier (knownCarrier F left right) (right.defect nu U t) :=
    Residual.actual_onCarrier fC (rC t)
      ((right.finite_rate t).mono (by intro l hl; simp [C, hl])) nu L
  have jC : OnCarrier (knownCarrier F left right) (seam left right s) :=
    ((rC s).sub (lC s)).mono Finset.subset_union_left
  intro l outside
  have il := HeatDefect.heatIntegral_eq_zero_off (nu := nu) (L := L) (T := T)
    first (fun t _ => ld t) outside
  have ir := HeatDefect.heatIntegral_eq_zero_off (nu := nu) (L := L) (T := T)
    second (fun t _ => rd t) outside
  simp only [correction, Pi.sub_apply, Pi.neg_apply, il, ir, S, jC l outside, smul_zero,
    neg_zero, sub_zero]

end
end Navier.Stokes3Analytic.Observation.HeatSignedCollar
