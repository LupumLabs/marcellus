import Navier.Stokes3Analytic.Observation.HeatReference
import Navier.Stokes3Analytic.Observation.Lattice

/-! Heat propagation of the frozen terminal traction row. -/

namespace Navier.Stokes3Analytic.Observation.HeatRow

open Set MeasureTheory Bilinear Mild Trace Pressure HeatIntegral HeatTerminal

/-- The projected row norm on the supported lattice. -/
noncomputable def rowWeight (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff) (l : Mode) : ℝ :=
  (Λ : Set Mode).indicator (fun j => ‖leray L j (a j)‖) l

theorem rowWeight_nonneg (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff) (l : Mode) :
    0 ≤ rowWeight Λ L a l := by
  classical
  by_cases hl : l ∈ Λ
  · simp [rowWeight, hl]
  · simp [rowWeight, hl]

/-- A bound on the damped row multiplier of order `p` over the entire lattice. -/
def MultiplierBound (Λ : AddSubgroup Mode) (L : Lengths) (a : Coeff) (ρ nu lag : ℝ)
    (p : ℕ) (M : ℝ) : Prop :=
  ∀ l ∈ Λ, l ≠ 0 → ‖leray L l (a l)‖ * ‖kappa L l‖ ^ p * heat nu lag L l ≤ M * weight ρ L l

private theorem weight_heat_le {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff} {ρ nu lag M : ℝ}
    {p : ℕ} (nonneg : 0 ≤ M) (check : MultiplierBound Λ L a ρ nu lag p M) (l : Mode) :
    rowWeight Λ L a l * ‖kappa L l‖ ^ p * heat nu lag L l ≤ M * weight ρ L l := by
  classical
  by_cases member : l ∈ Λ
  · by_cases zero : l = 0
    · subst l
      simpa [rowWeight, leray] using mul_nonneg nonneg (weight_pos ρ L 0).le
    · simpa only [rowWeight, Set.indicator_of_mem member] using check l member zero
  · simpa [rowWeight, member] using mul_nonneg nonneg (weight_pos ρ L l).le

/-- The row's weighted sum of coefficient norms. -/
noncomputable def rowMass (Λ : AddSubgroup Mode) (L : Lengths) (a z : Coeff) : ℝ :=
  ∑' l, rowWeight Λ L a l * ‖z l‖

theorem rowMass_add {Λ : AddSubgroup Mode} {L : Lengths} {a x y : Coeff}
    (fx : Summable (fun l => rowWeight Λ L a l * ‖x l‖))
    (fy : Summable (fun l => rowWeight Λ L a l * ‖y l‖)) :
    Summable (fun l => rowWeight Λ L a l * ‖(x + y) l‖) ∧
      rowMass Λ L a (x + y) ≤ rowMass Λ L a x + rowMass Λ L a y := by
  have term (l : Mode) : rowWeight Λ L a l * ‖(x + y) l‖ ≤
      rowWeight Λ L a l * ‖x l‖ + rowWeight Λ L a l * ‖y l‖ := by
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (rowWeight_nonneg Λ L a l)
  have finite := (fx.add fy).of_nonneg_of_le
    (fun l => mul_nonneg (rowWeight_nonneg Λ L a l) (norm_nonneg _)) term
  refine ⟨finite, ?_⟩
  rw [rowMass, rowMass, rowMass, ← Summable.tsum_add fx fy]
  exact Summable.tsum_le_tsum term finite (fx.add fy)

private theorem rowMass_output {Λ : AddSubgroup Mode} {L : Lengths} {a x y : Coeff} {ρ nu lag M : ℝ}
    (radius : 0 ≤ ρ) (solenoidal : Solenoidal L x) (fx : InX ρ L x) (fy : InX ρ L y)
    (nonneg : 0 ≤ M) (check : MultiplierBound Λ L a ρ nu lag 1 M) :
    let z := S nu lag L (B L x y)
    Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧ rowMass Λ L a z ≤ M * (normRho ρ L x * normRho ρ L y) := by
  let c l := rowWeight Λ L a l * heat nu lag L l / weight ρ L l
  have c₀ (l : Mode) : 0 ≤ c l := div_nonneg
    (mul_nonneg (rowWeight_nonneg Λ L a l) (heat_pos nu lag L l).le) (weight_pos ρ L l).le
  have c₁ (l : Mode) : c l * ‖kappa L l‖ ≤ M := by
    rw [show c l * ‖kappa L l‖ =
      (rowWeight Λ L a l * ‖kappa L l‖ * heat nu lag L l) / weight ρ L l by
        dsimp only [c]; ring]
    exact (div_le_iff₀ (weight_pos ρ L l)).mpr (by simpa only [pow_one] using weight_heat_le nonneg check l)
  have term (l : Mode) : weight ρ L l * (c l * ‖B L x y l‖) =
      rowWeight Λ L a l * ‖S nu lag L (B L x y) l‖ := by
    rw [norm_S]
    dsimp only [c]
    field_simp [(weight_pos ρ L l).ne']
  obtain ⟨_, finite, bound⟩ := multiplier_bound radius solenoidal fx fy c₀ c₁
  simpa only [term, rowMass] using And.intro finite bound

private theorem rowMass_input {Λ : AddSubgroup Mode} {L : Lengths} {a x y : Coeff} {ρ nu lag M : ℝ}
    (radius : 0 ≤ ρ) (fx : InX ρ L x) (fy : InH ρ L y)
    (nonneg : 0 ≤ M) (check : MultiplierBound Λ L a ρ nu lag 0 M) :
    let z := S nu lag L (B L x y)
    Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧ rowMass Λ L a z ≤ M * (normRho ρ L x * H ρ L y) := by
  obtain ⟨_, finite, bound⟩ := bilinear_estimate radius fx fy
  have term (l : Mode) : rowWeight Λ L a l * ‖S nu lag L (B L x y) l‖ ≤ M * (weight ρ L l * ‖B L x y l‖) := by
    rw [norm_S, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [pow_zero, mul_one] using weight_heat_le nonneg check l
  have majorant := finite.mul_left M
  have member := majorant.of_nonneg_of_le
    (fun l => mul_nonneg (rowWeight_nonneg Λ L a l) (norm_nonneg _)) term
  refine ⟨member, ?_⟩
  calc
    _ ≤ ∑' l, M * (weight ρ L l * ‖B L x y l‖) := Summable.tsum_le_tsum term member majorant
    _ = M * normRho ρ L (B L x y) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left bound nonneg

/-- Full-spectrum cost of the nonlinear source against the frozen row after heat propagation. -/
theorem nonlinear_rowMass {Λ : AddSubgroup Mode} {L : Lengths} {a v e : Coeff} {ρ nu lag V D R M₀ M₁ : ℝ}
    (radius : 0 ≤ ρ) (sv : Solenoidal L v) (se : Solenoidal L e) (fv : InX ρ L v) (fe : InX ρ L e)
    (mv : InH ρ L v) (velocity : normRho ρ L v ≤ V) (derivative : H ρ L v ≤ D) (error : normRho ρ L e ≤ R)
    (nonneg₀ : 0 ≤ M₀) (nonneg₁ : 0 ≤ M₁) (check₀ : MultiplierBound Λ L a ρ nu lag 0 M₀)
    (check₁ : MultiplierBound Λ L a ρ nu lag 1 M₁) :
    let z := S nu lag L (-(B L e e + B L e v + B L v e))
    Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧
      rowMass Λ L a z ≤ (V + R) * R * M₁ + D * R * M₀ := by
  obtain ⟨fee, ee⟩ := rowMass_output radius se fe fe nonneg₁ check₁
  obtain ⟨fev, ev⟩ := rowMass_input radius fe mv nonneg₀ check₀
  obtain ⟨fve, ve⟩ := rowMass_output radius sv fv fe nonneg₁ check₁
  obtain ⟨fab, ab⟩ := rowMass_add fee fev
  obtain ⟨finite, total⟩ := rowMass_add fab fve
  have identify (l : Mode) : ‖S nu lag L (-(B L e e + B L e v + B L v e)) l‖ =
      ‖(S nu lag L (B L e e) + S nu lag L (B L e v) + S nu lag L (B L v e)) l‖ := by
    simp only [S, Pi.neg_apply, Pi.add_apply, smul_neg, smul_add, norm_neg]
  have e₀ := normRho_nonneg ρ L e
  have v₀ := normRho_nonneg ρ L v
  have m₀ : 0 ≤ H ρ L v := tsum_nonneg fun l => by positivity [weight_pos ρ L l]
  have ee' := ee.trans (mul_le_mul_of_nonneg_left (mul_le_mul error error e₀ (e₀.trans error)) nonneg₁)
  have ev' := ev.trans (mul_le_mul_of_nonneg_left (mul_le_mul error derivative m₀ (e₀.trans error)) nonneg₀)
  have ve' := ve.trans (mul_le_mul_of_nonneg_left (mul_le_mul velocity error e₀ (v₀.trans velocity)) nonneg₁)
  simp only [identify, rowMass] at finite ⊢
  refine ⟨finite, ?_⟩
  change rowMass Λ L a _ ≤ _
  exact total.trans ((add_le_add ab le_rfl).trans ((add_le_add (add_le_add ee' ev') ve').trans_eq (by ring)))

/-- Freeze the multiplier at the substep endpoint. -/
theorem MultiplierBound.of_le_lag {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff} {ρ nu lag lag' M : ℝ}
    {p : ℕ} (check : MultiplierBound Λ L a ρ nu lag p M) (viscosity : 0 ≤ nu) (longer : lag ≤ lag') :
    MultiplierBound Λ L a ρ nu lag' p M := by
  intro l hl nonzero
  exact (mul_le_mul_of_nonneg_left (heat_anti viscosity longer L l) (by positivity)).trans (check l hl nonzero)

/-- A uniform nonlinear bound for one closed continuation substep. -/
theorem nonlinear_integral_rowMass {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff} {u v : ℝ → Coeff}
    {ρ nu s t T V D R M₀ M₁ : ℝ} (radius : 0 ≤ ρ) (viscosity : 0 ≤ nu) (order : s ≤ t)
    (integrable : HeatTerminal.IntegrableOn nu L T (HeatReference.nonlinear L u v) s t)
    (sv : ∀ τ ∈ Icc s t, Solenoidal L (v τ)) (su : ∀ τ ∈ Icc s t, Solenoidal L (u τ))
    (fv : ∀ τ ∈ Icc s t, InX ρ L (v τ)) (fu : ∀ τ ∈ Icc s t, InX ρ L (u τ))
    (mv : ∀ τ ∈ Icc s t, InH ρ L (v τ)) (velocity : ∀ τ ∈ Icc s t, normRho ρ L (v τ) ≤ V)
    (derivative : ∀ τ ∈ Icc s t, H ρ L (v τ) ≤ D) (error : ∀ τ ∈ Icc s t, normRho ρ L (u τ - v τ) ≤ R)
    (nonneg₀ : 0 ≤ M₀) (nonneg₁ : 0 ≤ M₁) (check₀ : MultiplierBound Λ L a ρ nu (T - t) 0 M₀)
    (check₁ : MultiplierBound Λ L a ρ nu (T - t) 1 M₁) :
    let z := heatIntegral nu L T s t (HeatReference.nonlinear L u v)
    Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧
      rowMass Λ L a z ≤ (t - s) * ((V + R) * R * M₁ + D * R * M₀) := by
  obtain ⟨finite, bound⟩ := weighted_integral_le order (rowWeight_nonneg Λ L a) integrable
    (intervalIntegrable_const (c := (V + R) * R * M₁ + D * R * M₀)) (fun τ hτ => by
      have lag := sub_le_sub_left hτ.2 T
      exact nonlinear_rowMass radius (sv τ hτ) (Mild.Solenoidal.sub (su τ hτ) (sv τ hτ))
        (fv τ hτ) ((fu τ hτ).sub (fv τ hτ)) (mv τ hτ)
        (velocity τ hτ) (derivative τ hτ) (error τ hτ) nonneg₀ nonneg₁
        (check₀.of_le_lag viscosity lag) (check₁.of_le_lag viscosity lag))
  exact ⟨finite, by simpa only [rowMass, intervalIntegral.integral_const, smul_eq_mul] using bound⟩

/-- The finite defect integral uses the actual projected row at each mode. -/
theorem defect_integral_rowMass {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff} {d : ℝ → Coeff}
    {nu s t T : ℝ} (J : Finset Mode) {lo W B E : Mode → ℝ}
    (viscosity : 0 ≤ nu) (order : s ≤ t) (terminal : t ≤ T)
    (cont : ∀ l, ContinuousOn (fun τ => d τ l) (Icc s t))
    (support : ∀ τ ∈ Icc s t, ∀ l ∉ J, d τ l = 0)
    (lower : ∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖)
    (row_bound : ∀ l ∈ J, rowWeight Λ L a l ≤ W l)
    (defect : ∀ τ ∈ Icc s t, ∀ l ∈ J, ‖d τ l‖ ≤ B l)
    (decay : ∀ l ∈ J, Real.exp (-(nu * lo l ^ 2 * (T - t))) ≤ E l) :
    let z := heatIntegral nu L T s t d
    Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧ rowMass Λ L a z ≤
      ∑ l ∈ J, W l * (B l * E l * HeatDefect.cellFactor (nu * lo l ^ 2) (t - s)) := by
  have zero (l : Mode) (hl : l ∉ J) : rowWeight Λ L a l * ‖heatIntegral nu L T s t d l‖ = 0 := by
    rw [HeatDefect.heatIntegral_eq_zero_off order support hl, norm_zero, mul_zero]
  refine ⟨(hasSum_sum_of_ne_finset_zero zero).summable, ?_⟩
  rw [rowMass, tsum_eq_sum zero]
  exact Finset.sum_le_sum fun l hl => mul_le_mul (row_bound l hl)
    (HeatDefect.coefficient_le l viscosity order terminal (lower l hl).1 (lower l hl).2
      (cont l) (fun τ hτ => defect τ hτ l hl) (decay l hl)) (norm_nonneg _)
    ((rowWeight_nonneg Λ L a l).trans (row_bound l hl))

private theorem rowMass_sum {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff} {z : ℕ → Coeff} {b : ℕ → ℝ}
    (n : ℕ) (controls : ∀ i < n, Summable (fun l => rowWeight Λ L a l * ‖z i l‖) ∧ rowMass Λ L a (z i) ≤ b i) :
    Summable (fun l => rowWeight Λ L a l * ‖(∑ i ∈ Finset.range n, z i) l‖) ∧
      rowMass Λ L a (∑ i ∈ Finset.range n, z i) ≤ ∑ i ∈ Finset.range n, b i := by
  induction n with
  | zero => simp [rowMass]
  | succ n ih =>
    obtain ⟨finite, bound⟩ := ih fun i hi => controls i (hi.trans n.lt_succ_self)
    obtain ⟨fn, bn⟩ := controls n n.lt_succ_self
    obtain ⟨sum, sum_bound⟩ := rowMass_add finite fn
    simp only [Finset.sum_range_succ]
    exact ⟨sum, sum_bound.trans (add_le_add bound bn)⟩

/-- A supported solenoidal coefficient field pairs through the projected row. -/
theorem norm_pairing_le_rowMass {Λ : AddSubgroup Mode} {L : Lengths} {a z : Coeff}
    (finite : Summable (fun l => rowWeight Λ L a l * ‖z l‖))
    (solenoidal : Solenoidal L z) (mean : MeanZero z) (support : Lattice.Supported Λ z) :
    ‖pairing a z‖ ≤ rowMass Λ L a z := by
  classical
  refine tsum_of_norm_bounded finite.hasSum fun l => ?_
  by_cases hl : l ∈ Λ
  · by_cases zero : l = 0
    · subst l
      simp [show z 0 = 0 from mean]
    · rw [rowWeight, Set.indicator_of_mem hl, ← contract_leray L zero (a l) (solenoidal l)]
      exact norm_contract_le _ _
  · simp [support l hl]

/-- Assemble the two time partitions against one frozen terminal row. -/
theorem terminal_rowMass_le {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff} {nu T : ℝ}
    {e g d : ℝ → Coeff} {n m : ℕ} (p : Partition T n) (c : Partition T m) (initial : e 0 = 0)
    (duhamel : ∀ i < n, Error.Duhamel nu L (p.node i) (p.node (i + 1)) e (g - d))
    (ig : ∀ i < n, HeatTerminal.IntegrableOn nu L T g (p.node i) (p.node (i + 1)))
    (id : ∀ i < m, HeatTerminal.IntegrableOn nu L T d (c.node i) (c.node (i + 1))) {G D : ℕ → ℝ}
    (nonlinear_control : ∀ i < n, let z := heatIntegral nu L T (p.node i) (p.node (i + 1)) g
      Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧ rowMass Λ L a z ≤ G i)
    (defect_control : ∀ i < m, let z := heatIntegral nu L T (c.node i) (c.node (i + 1)) d
      Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧ rowMass Λ L a z ≤ D i) :
    Summable (fun l => rowWeight Λ L a l * ‖e T l‖) ∧
      rowMass Λ L a (e T) ≤ (∑ i ∈ Finset.range n, G i) + ∑ i ∈ Finset.range m, D i := by
  let x i := heatIntegral nu L T (p.node i) (p.node (i + 1)) g
  let y i := heatIntegral nu L T (c.node i) (c.node (i + 1)) d
  let X := ∑ i ∈ Finset.range n, x i
  let Y := ∑ i ∈ Finset.range m, y i
  have identity : e T = X - Y := by
    rw [terminal_eq p c initial duhamel ig id, integral_eq_sum p ig, integral_eq_sum c id]
  obtain ⟨fx, bx⟩ := rowMass_sum (z := x) n nonlinear_control
  obtain ⟨fy, by'⟩ := rowMass_sum (z := y) m defect_control
  have fy' : Summable (fun l => rowWeight Λ L a l * ‖(-Y) l‖) := by
    simpa only [Pi.neg_apply, norm_neg] using fy
  obtain ⟨finite, total⟩ := rowMass_add fx fy'
  have Yneg : rowMass Λ L a (-Y) = rowMass Λ L a Y := by simp only [rowMass, Pi.neg_apply, norm_neg]
  rw [identity, sub_eq_add_neg]
  exact ⟨finite, total.trans (Yneg ▸ add_le_add bx by')⟩

/-- The row's linear pressure and viscous terms retain the diagonal pressure remainder. -/
theorem normal_le_of_rowMass {Λ : AddSubgroup Mode} {L : Lengths} {u v : Coeff} {f : Scalar}
    {nu ρ r M : ℝ} (P : Patch) (viscosity : 0 ≤ nu) (radius : 0 < ρ) (fu : InX ρ L u) (fv : InX ρ L v)
    (forcing : InS 0 L f) (su : Solenoidal L u) (sv : Solenoidal L v) (mu : MeanZero u) (mv : MeanZero v)
    (hu : Lattice.Supported Λ u) (hv : Lattice.Supported Λ v) (error : normRho ρ L (u - v) ≤ r)
    (finite : Summable (fun l => rowWeight Λ L (row nu L P v P.axis) l * ‖(u - v) l‖))
    (bound : rowMass Λ L (row nu L P v P.axis) (u - v) ≤ M) :
    ‖(traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) P.axis‖ ≤
      M + P.area * (1 / 2 * r ^ 2) := by
  have se := solenoidal_sub su sv
  have me := meanZero_sub mu mv
  have fe := fu.sub fv
  rw [traction_sub_apply P viscosity radius fu fv forcing su sv]
  have diagonal := pressure_diag_le le_rfl (inX_zero radius.le fe) se me
  have quadratic := ((PiLp.norm_apply_le _ P.axis).trans (pressure_trace_le_normS P diagonal.1)).trans
    (mul_le_mul_of_nonneg_left diagonal.2 P.area_nonneg)
  have square := pow_le_pow_left₀ (normRho_nonneg 0 L (u - v))
    ((normRho_zero_le radius.le fe).trans error) 2
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_pairing_le_rowMass finite se me (hu.sub hv)).trans bound)
    (quadratic.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left square (by norm_num)) P.area_nonneg)))

/-- Combine the two time partitions with the exact normal row and its diagonal remainder. -/
theorem terminal_normal_le {Λ : AddSubgroup Mode} {L : Lengths} {u v g d : ℝ → Coeff} {f : Scalar}
    {nu ρ r T : ℝ} {n m : ℕ} (P : Patch) (p : Partition T n) (c : Partition T m)
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (initial : u 0 = v 0)
    (duhamel : ∀ i < n, Error.Duhamel nu L (p.node i) (p.node (i + 1)) (u - v) (g - d))
    (ig : ∀ i < n, HeatTerminal.IntegrableOn nu L T g (p.node i) (p.node (i + 1)))
    (id : ∀ i < m, HeatTerminal.IntegrableOn nu L T d (c.node i) (c.node (i + 1)))
    (fu : InX ρ L (u T)) (fv : InX ρ L (v T)) (forcing : InS 0 L f)
    (su : Solenoidal L (u T)) (sv : Solenoidal L (v T)) (mu : MeanZero (u T)) (mv : MeanZero (v T))
    (hu : Lattice.Supported Λ (u T)) (hv : Lattice.Supported Λ (v T))
    (error : normRho ρ L (u T - v T) ≤ r) {G D : ℕ → ℝ} :
    let a := row nu L P (v T) P.axis
    (∀ i < n, let z := heatIntegral nu L T (p.node i) (p.node (i + 1)) g
      Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧ rowMass Λ L a z ≤ G i) →
    (∀ i < m, let z := heatIntegral nu L T (c.node i) (c.node (i + 1)) d
      Summable (fun l => rowWeight Λ L a l * ‖z l‖) ∧ rowMass Λ L a z ≤ D i) →
    ‖(traction nu L P (u T) (pressure L (u T) (u T) + f) -
      traction nu L P (v T) (pressure L (v T) (v T) + f)) P.axis‖ ≤
      ((∑ i ∈ Finset.range n, G i) + ∑ i ∈ Finset.range m, D i) + P.area * (1 / 2 * r ^ 2) := by
  intro a nonlinear_control defect_control
  obtain ⟨finite, bound⟩ := terminal_rowMass_le p c
    (show (u - v) 0 = 0 from sub_eq_zero.mpr initial) duhamel ig id nonlinear_control defect_control
  exact normal_le_of_rowMass P viscosity radius fu fv forcing su sv mu mv hu hv error finite bound

end Navier.Stokes3Analytic.Observation.HeatRow

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRow.nonlinear_rowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRow.nonlinear_rowMass

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRow.nonlinear_integral_rowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRow.nonlinear_integral_rowMass

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRow.defect_integral_rowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRow.defect_integral_rowMass

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRow.terminal_rowMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRow.terminal_rowMass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRow.normal_le_of_rowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRow.normal_le_of_rowMass

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRow.terminal_normal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRow.terminal_normal_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRow.rowMass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRow.rowMass_add
