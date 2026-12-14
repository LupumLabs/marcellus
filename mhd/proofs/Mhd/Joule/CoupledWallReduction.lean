import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coupled wall reduction under a common pressure load

The state space can be a product of velocity and gauge-fixed potential coordinates.
Bulk-wall interior coordinates must already have been eliminated or identified by a
justified common representation. Both stationary problems act on this same space.
The bilinear-form estimate includes the change in the solved velocity and potential.
Its input is a bound on the form difference over all test states and the difference
evaluated at the computed sheet state.

Regional observers measure current in the appropriate resistance norm. Comparing a
sheet observer to a bulk observer requires a regional lift and a bound on their
discrepancy at the same state. The rectangular shell, its corners and a continuum
discretization error each need their own evidence for these premises.
-/

namespace Mhd.CoupledWallReduction

open LinearMap (BilinForm)

noncomputable section

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A solution satisfies every velocity and potential test under the given load. -/
def Solves (a : BilinForm ℝ X) (load : X →ₗ[ℝ] ℝ) (x : X) : Prop :=
  ∀ v, a x v = load v

/-- The load acts on velocity coordinates and vanishes on potential tests. -/
def pressureLoad {U Φ : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Φ] [Module ℝ Φ] (pressure : U →ₗ[ℝ] ℝ) : U × Φ →ₗ[ℝ] ℝ :=
  pressure.comp (LinearMap.fst ℝ U Φ)

/-- A certified positive lower energy on a normed, gauge-fixed chart. -/
structure CoerciveForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : BilinForm ℝ E) : Prop where
  symmetric : a.IsSymm
  lower : ∃ μ : ℝ, 0 < μ ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ a v v

/-- Every load has exactly one state on a finite coercive chart. -/
theorem CoerciveForm.existsUnique_solves {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a : BilinForm ℝ E}
    (ha : CoerciveForm a) (load : E →ₗ[ℝ] ℝ) : ∃! x, Solves a load x := by
  obtain ⟨μ, hμ, lower⟩ := ha.lower
  have inj : Function.Injective a := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v zeroImage
    by_contra hv
    have pos := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have bound := lower v
    rw [zeroImage, LinearMap.zero_apply] at bound
    exact (not_lt_of_ge bound) pos
  have surj : Function.Surjective a :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm).mp inj
  obtain ⟨x, eq⟩ := surj load
  exact ⟨x, fun v ↦ LinearMap.congr_fun eq v,
    fun y hy ↦ inj ((LinearMap.ext hy).trans eq.symm)⟩

variable {bulk sheet : BilinForm ℝ X} {load : X →ₗ[ℝ] ℝ} {xb xs : X}

/-- The bulk residual of the solved sheet state, including both state components. -/
theorem residual_transfer (hb : Solves bulk load xb) (hs : Solves sheet load xs) (v : X) :
    bulk (xb - xs) v = (sheet - bulk) xs v := by
  simp only [map_sub, LinearMap.sub_apply, hb v, hs v]

/-- The drop in pressure work splits exactly into the form discrepancy at the
sheet state and the energy of its redistribution. -/
theorem pressure_work_difference (hb : Solves bulk load xb) (hs : Solves sheet load xs)
    (symmetric : bulk.IsSymm) :
    load xb - load xs = (sheet - bulk) xs xs + bulk (xb - xs) (xb - xs) := by
  have split := residual_transfer hb hs xs
  rw [← map_sub load, ← hb (xb - xs), symmetric.eq xb (xb - xs)]
  rw [map_sub (bulk (xb - xs))]
  linarith only [split]

/-- A relative difference bound must cover every test state, including those
excited only by redistribution. The defect may have a kernel. -/
structure RelativeBound (bulk sheet : BilinForm ℝ X) (θ : ℝ) : Prop where
  parameter_nonneg : 0 ≤ θ
  defect_psd : (sheet - bulk).IsPosSemidef
  upper : ∀ v, (sheet - bulk) v v ≤ θ * bulk v v

/-- Convert a relative same-trace estimate expressed using sheet energy to
one expressed using bulk energy. The lost sheet fraction must be below one. -/
theorem RelativeBound.of_sheet_fraction {κ : ℝ} (hκ : 0 ≤ κ) (small : κ < 1)
    (positive : (sheet - bulk).IsPosSemidef)
    (fraction : ∀ v, (sheet - bulk) v v ≤ κ * sheet v v) :
    RelativeBound bulk sheet (κ / (1 - κ)) := by
  refine ⟨div_nonneg hκ (sub_pos.mpr small).le, positive, fun v ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr small)]
  have h := fraction v
  simp only [LinearMap.sub_apply] at h ⊢
  linarith only [h]

/-- A common trace map and the whole trace-response estimate lift a relative
wall loss to the full coupled form. For a band-limited flat slab one may use
κ = (kMax * thickness)^2 / 3 if that estimate holds on the chosen trace chart. -/
theorem RelativeBound.of_trace_loss {T : Type*} [AddCommGroup T] [Module ℝ T]
    (trace : X →ₗ[ℝ] T) (wallBulk wallSheet : BilinForm ℝ T)
    (assemble : ∀ v w, (sheet - bulk) v w = (wallSheet - wallBulk) (trace v) (trace w))
    (ordered : (wallSheet - wallBulk).IsPosSemidef)
    (included : ∀ v, wallBulk (trace v) (trace v) ≤ bulk v v)
    {κ : ℝ} (hκ : 0 ≤ κ) (small : κ < 1)
    (loss : ∀ p, (wallSheet - wallBulk) p p ≤ κ * wallSheet p p) :
    RelativeBound bulk sheet (κ / (1 - κ)) := by
  apply RelativeBound.of_sheet_fraction hκ small
  · exact ⟨⟨fun v w ↦ (assemble v w).trans ((ordered.eq _ _).trans (assemble w v).symm)⟩,
      ⟨fun v ↦ (assemble v v) ▸ ordered.nonneg (trace v)⟩⟩
  · intro v
    have assembled := assemble v v
    simp only [LinearMap.sub_apply] at assembled
    have sheetPart : wallSheet (trace v) (trace v) ≤ sheet v v := by
      linarith only [assembled, included v]
    rw [assemble]
    exact (loss _).trans (mul_le_mul_of_nonneg_left sheetPart hκ)

/-- Cauchy–Schwarz on a possibly singular form, from its nonnegative line
quadratic. This also applies when either diagonal entry vanishes. -/
theorem defect_cauchy {d : BilinForm ℝ X} (hd : d.IsPosSemidef) (x y : X) :
    (d x y) ^ 2 ≤ d x x * d y y := by
  have line (t : ℝ) : 0 ≤ d x x * (t * t) + (2 * d x y) * t + d y y := by
    have h := hd.nonneg (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hd.eq y x] at h
    linarith only [h]
  have h := discrim_le_zero line
  unfold discrim at h
  linarith only [h]

/-- The right side uses the sheet solution and a whole-space relative bound.
No bulk solution evaluation occurs on that side. -/
theorem state_energy_le {θ : ℝ} (h : RelativeBound bulk sheet θ)
    (hb : Solves bulk load xb) (hs : Solves sheet load xs) :
    bulk (xb - xs) (xb - xs) ≤ θ * (sheet - bulk) xs xs := by
  let e := xb - xs
  have residual : bulk e e = (sheet - bulk) xs e := residual_transfer hb hs e
  have cs := defect_cauchy h.defect_psd xs e
  rw [← residual] at cs
  have lower := h.defect_psd.nonneg xs
  have bound := cs.trans (mul_le_mul_of_nonneg_left (h.upper e) lower)
  change bulk e e ≤ _
  by_cases pos : 0 < bulk e e
  · apply (le_of_mul_le_mul_right _ pos)
    linarith only [bound]
  · exact (le_of_not_gt pos).trans (mul_nonneg h.parameter_nonneg lower)

/-- Pressure work has a determined ordering, with computable lower and upper
losses. The two regional Joule outputs need separate observers. -/
theorem pressure_work_interval {θ : ℝ} (h : RelativeBound bulk sheet θ)
    (positive : bulk.IsPosSemidef) (hb : Solves bulk load xb) (hs : Solves sheet load xs) :
    load xb - load xs ∈ Set.Icc ((sheet - bulk) xs xs) ((1 + θ) * (sheet - bulk) xs xs) := by
  rw [pressure_work_difference hb hs positive.isSymm]
  exact ⟨le_add_of_nonneg_right (positive.nonneg _),
    by linarith only [state_energy_le h hb hs]⟩

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The observed current uses the declared region's resistance norm. -/
def regionalPower (observe : X →ₗ[ℝ] F) (x : X) : ℝ := ‖observe x‖ ^ 2

/-- Redistribution seen by a single regional observer, such as the same
fluid current map on both state spaces. -/
theorem observed_redistribution_le {θ C : ℝ} (h : RelativeBound bulk sheet θ)
    (hb : Solves bulk load xb) (hs : Solves sheet load xs)
    (observe : X →ₗ[ℝ] F) (hC : 0 ≤ C) (stable : ∀ v, ‖observe v‖ ^ 2 ≤ C * bulk v v) :
    ‖observe xb - observe xs‖ ≤ Real.sqrt (C * (θ * (sheet - bulk) xs xs)) := by
  rw [← map_sub]
  exact Real.le_sqrt_of_sq_le
    ((stable (xb - xs)).trans (mul_le_mul_of_nonneg_left (state_energy_le h hb hs) hC))

/-- A regional current observer is bounded in bulk energy. A regional lift
preserves the sheet current's power at the solved state, and the bulk and lifted
sheet currents at that same state agree within the certified radius η. -/
theorem regional_sqrt_power_le {θ C η : ℝ} (h : RelativeBound bulk sheet θ)
    (hb : Solves bulk load xb) (hs : Solves sheet load xs)
    (bulkRead : X →ₗ[ℝ] F) (sheetRead : X →ₗ[ℝ] G) (lift : G →ₗ[ℝ] F)
    (hC : 0 ≤ C) (stable : ∀ v, ‖bulkRead v‖ ^ 2 ≤ C * bulk v v)
    (agrees : ‖lift (sheetRead xs)‖ = ‖sheetRead xs‖)
    (gap : ‖bulkRead xs - lift (sheetRead xs)‖ ≤ η) :
    |Real.sqrt (regionalPower bulkRead xb) - Real.sqrt (regionalPower sheetRead xs)| ≤
      Real.sqrt (C * (θ * (sheet - bulk) xs xs)) + η := by
  have redistribution := observed_redistribution_le h hb hs bulkRead hC stable
  simp only [regionalPower, Real.sqrt_sq (norm_nonneg _), ← agrees]
  exact (abs_norm_sub_norm_le _ _).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ (bulkRead xs) _).trans (add_le_add redistribution gap))

/-- For wall power alone, a physical identification of the same-state wall
power difference with the assembled defect supplies a scalar alternative to
lifting the currents. The fixed-state term is then controlled by that defect. -/
theorem wall_sqrt_power_le_of_response {θ C : ℝ} (h : RelativeBound bulk sheet θ)
    (hb : Solves bulk load xb) (hs : Solves sheet load xs)
    (bulkRead : X →ₗ[ℝ] F) (sheetRead : X →ₗ[ℝ] G)
    (hC : 0 ≤ C) (stable : ∀ v, ‖bulkRead v‖ ^ 2 ≤ C * bulk v v)
    (response : regionalPower sheetRead xs - regionalPower bulkRead xs = (sheet - bulk) xs xs) :
    |Real.sqrt (regionalPower bulkRead xb) - Real.sqrt (regionalPower sheetRead xs)| ≤
      Real.sqrt (C * (θ * (sheet - bulk) xs xs)) + Real.sqrt ((sheet - bulk) xs xs) := by
  simp only [regionalPower, Real.sqrt_sq (norm_nonneg _)] at response ⊢
  have ordered : ‖bulkRead xs‖ ≤ ‖sheetRead xs‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [response, h.defect_psd.nonneg xs]
  have fixed : |‖bulkRead xs‖ - ‖sheetRead xs‖| ≤ Real.sqrt ((sheet - bulk) xs xs) := by
    apply Real.abs_le_sqrt
    nlinarith only [response, mul_nonneg (norm_nonneg (bulkRead xs)) (sub_nonneg.mpr ordered)]
  exact (abs_sub_le ‖bulkRead xb‖ ‖bulkRead xs‖ ‖sheetRead xs‖).trans
    (add_le_add ((abs_norm_sub_norm_le _ _).trans
      (observed_redistribution_le h hb hs bulkRead hC stable)) fixed)

/-- A square-root power certificate gives a regional watt interval, including
zero signals. Multiplication by a nonnegative common steady duration gives heat. -/
theorem regional_power_interval (bulkRead : X →ₗ[ℝ] F) (sheetRead : X →ₗ[ℝ] G)
    (xb xs : X) {ρ : ℝ}
    (cert : |Real.sqrt (regionalPower bulkRead xb) - Real.sqrt (regionalPower sheetRead xs)| ≤ ρ) :
    regionalPower bulkRead xb ∈ Set.Icc
      (max 0 (‖sheetRead xs‖ - ρ) ^ 2) ((‖sheetRead xs‖ + ρ) ^ 2) := by
  simp only [regionalPower, Real.sqrt_sq (norm_nonneg _), abs_le] at cert
  have lo : max 0 (‖sheetRead xs‖ - ρ) ≤ ‖bulkRead xb‖ :=
    max_le (norm_nonneg _) (by linarith only [cert.1])
  have hi : ‖bulkRead xb‖ ≤ ‖sheetRead xs‖ + ρ := by linarith only [cert.2]
  exact ⟨(sq_le_sq₀ (le_max_left _ _) (norm_nonneg _)).mpr lo,
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hi)).mpr hi⟩

namespace SingleMode

private abbrev velocity := LinearMap.fst ℝ ℝ ℝ
private abbrev potential := LinearMap.snd ℝ ℝ ℝ

/-- Viscous, fluid Joule and wall terms of a coupled two-coordinate model. -/
def form (ω : ℝ) : BilinForm ℝ (ℝ × ℝ) :=
  BilinForm.linMulLin velocity velocity +
    BilinForm.linMulLin (velocity - potential) (velocity - potential) +
    ω • BilinForm.linMulLin potential potential

theorem form_apply (ω : ℝ) (v w : ℝ × ℝ) :
    form ω v w = v.1 * w.1 + (v.1 - v.2) * (w.1 - w.2) + ω * (v.2 * w.2) := rfl

/-- The gauge-fixed example has a common strictly positive coercivity constant,
also at zero wall conductance. -/
theorem form_coercive {ω : ℝ} (hω : 0 ≤ ω) : CoerciveForm (form ω) := by
  constructor
  · exact ⟨fun x y ↦ by simp only [form_apply]; ring⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    rintro ⟨u, φ⟩
    simp only [Prod.norm_mk, Real.norm_eq_abs, form_apply]
    have wall := mul_nonneg hω (mul_self_nonneg φ)
    rcases le_total |u| |φ| with h | h
    · rw [max_eq_right h, sq_abs]
      nlinarith only [sq_nonneg (2 * u - φ), wall]
    · rw [max_eq_left h, sq_abs]
      nlinarith only [sq_nonneg u, sq_nonneg (u - φ), wall]

def unitPressure : ℝ × ℝ →ₗ[ℝ] ℝ :=
  pressureLoad (Φ := ℝ) LinearMap.id

/-- Both coordinates respond when the wall coefficient changes at fixed pressure. -/
def solution (ω : ℝ) : ℝ × ℝ := ((1 + ω) / (1 + 2 * ω), 1 / (1 + 2 * ω))

theorem solution_solves {ω : ℝ} (hω : 0 ≤ ω) : Solves (form ω) unitPressure (solution ω) := by
  intro v
  rw [form_apply]
  change (1 + ω) / (1 + 2 * ω) * v.1 +
    ((1 + ω) / (1 + 2 * ω) - 1 / (1 + 2 * ω)) * (v.1 - v.2) +
    ω * (1 / (1 + 2 * ω) * v.2) = v.1
  field_simp [show 1 + 2 * ω ≠ 0 by linarith only [hω]]
  ring

def wallPower (ω : ℝ) (v : ℝ × ℝ) : ℝ := ω * v.2 ^ 2

def fluidPower (v : ℝ × ℝ) : ℝ := (v.1 - v.2) ^ 2

/-- The scalar observer carries resistance-weighted wall current. -/
def wallRead (ω : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ := Real.sqrt ω • potential

theorem observed_wall_power {ω : ℝ} (hω : 0 ≤ ω) (v : ℝ × ℝ) :
    regionalPower (wallRead ω) v = wallPower ω v := by
  change |Real.sqrt ω * v.2| ^ 2 = ω * v.2 ^ 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hω]

theorem solved_wall_power (ω : ℝ) : wallPower ω (solution ω) = ω / (1 + 2 * ω) ^ 2 := by
  simp [wallPower, solution, div_eq_mul_inv]

theorem fixed_trace_order {ω ν : ℝ} (h : ω ≤ ν) (v : ℝ × ℝ) :
    wallPower ω v ≤ wallPower ν v := mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- At fixed trace both coefficient increases raise the wall response. At fixed
pressure the first raises the solved wall power and the second lowers it. -/
theorem solved_wall_power_reversal :
    (∀ v, wallPower (1 / 4) v ≤ wallPower (1 / 2) v ∧ wallPower (1 / 2) v ≤ wallPower 1 v) ∧
    wallPower (1 / 4) (solution (1 / 4)) = 1 / 9 ∧
    wallPower (1 / 2) (solution (1 / 2)) = 1 / 8 ∧ wallPower 1 (solution 1) = 1 / 9 ∧
    wallPower (1 / 4) (solution (1 / 4)) < wallPower (1 / 2) (solution (1 / 2)) ∧
    wallPower 1 (solution 1) < wallPower (1 / 2) (solution (1 / 2)) := by
  refine ⟨fun v ↦ ⟨fixed_trace_order (by norm_num) v, fixed_trace_order (by norm_num) v⟩, ?_⟩
  norm_num [solved_wall_power]

/-- Matching the exact solved wall power still allows different fluid powers. -/
theorem equal_wall_distinct_fluid :
    wallPower (1 / 4) (solution (1 / 4)) = wallPower 1 (solution 1) ∧
    fluidPower (solution (1 / 4)) = 1 / 36 ∧ fluidPower (solution 1) = 1 / 9 := by
  norm_num [wallPower, fluidPower, solution]

theorem defect_apply (ω t : ℝ) (v w : ℝ × ℝ) :
    (form (ω + t) - form ω) v w = t * (v.2 * w.2) := by
  simp only [LinearMap.sub_apply, form_apply]
  ring

/-- At baseline ω = 1/2, the coefficient increment t is a valid relative
bound for every velocity and potential test. -/
theorem baseline_relative_bound {t : ℝ} (ht : 0 ≤ t) :
    RelativeBound (form (1 / 2)) (form (1 / 2 + t)) t := by
  refine ⟨ht, ⟨⟨fun v w ↦ by simp only [defect_apply]; ring⟩,
    ⟨fun v ↦ by rw [defect_apply]; exact mul_nonneg ht (mul_self_nonneg _)⟩⟩, fun v ↦ ?_⟩
  rw [defect_apply, form_apply]
  nlinarith only [mul_nonneg ht (sq_nonneg (2 * v.1 - v.2))]

/-- The fixed-state discrepancy and the redistributed bulk energy are exact
rational functions of the wall increment. -/
theorem solved_defect_and_energy {t : ℝ} (ht : 0 ≤ t) :
    let b := form (1 / 2)
    let s := form (1 / 2 + t)
    let xs := solution (1 / 2 + t)
    let e := solution (1 / 2) - xs
    (s - b) xs xs = t / (4 * (1 + t) ^ 2) ∧ b e e = t ^ 2 / (4 * (1 + t) ^ 2) := by
  dsimp only
  have den : 1 + 2 * (1 / 2 + t) ≠ 0 := by linarith only [ht]
  have one : 1 + t ≠ 0 := by linarith only [ht]
  constructor
  · rw [defect_apply]
    dsimp only [solution]
    field_simp [den, one]
    ring
  · rw [form_apply]
    dsimp [solution]
    field_simp [den, one]
    ring

/-- The a posteriori inequality is attained for each positive wall increment,
on the actual solution difference under a single pressure load. -/
theorem state_bound_attained {t : ℝ} (ht : 0 ≤ t) :
    let b := form (1 / 2)
    let s := form (1 / 2 + t)
    let xs := solution (1 / 2 + t)
    let e := solution (1 / 2) - xs
    RelativeBound b s t ∧ b e e = t * (s - b) xs xs := by
  obtain ⟨gap, energy⟩ := solved_defect_and_energy ht
  dsimp only at gap energy ⊢
  refine ⟨baseline_relative_bound ht, ?_⟩
  rw [gap, energy]
  ring

/-- The response-based regional certificate specializes to the actual solved
wall powers of the coupled model. Its two error terms use only t. -/
theorem solved_wall_power_certificate {t : ℝ} (ht : 0 ≤ t) :
    let d := t / (4 * (1 + t) ^ 2)
    |Real.sqrt (wallPower (1 / 2) (solution (1 / 2))) -
      Real.sqrt (wallPower (1 / 2 + t) (solution (1 / 2 + t)))| ≤
      Real.sqrt (t * d) + Real.sqrt d := by
  have hb : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hs := add_nonneg hb ht
  have stable (v : ℝ × ℝ) : ‖wallRead (1 / 2) v‖ ^ 2 ≤ 1 * form (1 / 2) v v := by
    change regionalPower _ _ ≤ _
    rw [observed_wall_power hb, form_apply, one_mul, wallPower]
    nlinarith only [sq_nonneg v.1, sq_nonneg (v.1 - v.2)]
  have response (v : ℝ × ℝ) :
      regionalPower (wallRead (1 / 2 + t)) v - regionalPower (wallRead (1 / 2)) v =
        (form (1 / 2 + t) - form (1 / 2)) v v := by
    rw [observed_wall_power hs, observed_wall_power hb, defect_apply, wallPower, wallPower]
    ring
  have bound := wall_sqrt_power_le_of_response (baseline_relative_bound ht)
    (solution_solves hb) (solution_solves hs) _ _ zero_le_one stable (response _)
  simpa only [observed_wall_power hb, observed_wall_power hs, one_mul,
    (solved_defect_and_energy ht).1] using bound

/-- Even with a common coercive bulk model, a PSD wall increment and fixed
unit pressure, the same-state form discrepancy can be arbitrarily small while
the bulk energy of the solved-state error stays at least 1/16. -/
theorem small_fixed_state_gap_large_error {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 1 ≤ t ∧
      let b := form (1 / 2)
      let s := form (1 / 2 + t)
      let xs := solution (1 / 2 + t)
      let e := solution (1 / 2) - xs
      RelativeBound b s t ∧ (s - b) xs xs < ε ∧ 1 / 16 ≤ b e e := by
  let t := 1 + ε⁻¹
  have ht : 1 ≤ t := le_add_of_nonneg_right (inv_nonneg.mpr hε.le)
  have tp : 0 < t := zero_lt_one.trans_le ht
  have ratio : ε * t = ε + 1 := by rw [show t = 1 + ε⁻¹ from rfl, mul_add, mul_one,
    mul_inv_cancel₀ hε.ne']
  obtain ⟨gap, energy⟩ := solved_defect_and_energy tp.le
  refine ⟨t, ht, baseline_relative_bound tp.le, ?_, ?_⟩
  · rw [gap]
    have den := mul_pos (by norm_num : 0 < (4 : ℝ)) (sq_pos_of_pos (by linarith : 0 < 1 + t))
    have first : t / (4 * (1 + t) ^ 2) ≤ 1 / (4 * t) := by
      apply (div_le_div_iff₀ den (by linarith only [tp])).mpr
      nlinarith only [tp]
    apply first.trans_lt
    apply (div_lt_iff₀ (by linarith only [tp] : 0 < 4 * t)).mpr
    linarith only [ratio, hε]
  · rw [energy]
    apply (le_div_iff₀ (mul_pos (by norm_num : 0 < (4 : ℝ))
      (sq_pos_of_pos (by linarith : 0 < 1 + t)))).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (by linarith only [tp] : 0 ≤ 3 * t + 1)]

end SingleMode

/-- info: 'Mhd.CoupledWallReduction.CoerciveForm.existsUnique_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CoerciveForm.existsUnique_solves

/-- info: 'Mhd.CoupledWallReduction.residual_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_transfer

/-- info: 'Mhd.CoupledWallReduction.pressure_work_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pressure_work_difference

/-- info: 'Mhd.CoupledWallReduction.RelativeBound.of_sheet_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RelativeBound.of_sheet_fraction

/-- info: 'Mhd.CoupledWallReduction.RelativeBound.of_trace_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RelativeBound.of_trace_loss

/-- info: 'Mhd.CoupledWallReduction.defect_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_cauchy

/-- info: 'Mhd.CoupledWallReduction.state_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms state_energy_le

/-- info: 'Mhd.CoupledWallReduction.pressure_work_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pressure_work_interval

/-- info: 'Mhd.CoupledWallReduction.observed_redistribution_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observed_redistribution_le

/-- info: 'Mhd.CoupledWallReduction.regional_sqrt_power_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regional_sqrt_power_le

/-- info: 'Mhd.CoupledWallReduction.wall_sqrt_power_le_of_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wall_sqrt_power_le_of_response

/-- info: 'Mhd.CoupledWallReduction.regional_power_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regional_power_interval

/-- info: 'Mhd.CoupledWallReduction.SingleMode.form_coercive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.form_coercive

/-- info: 'Mhd.CoupledWallReduction.SingleMode.solution_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.solution_solves

/-- info: 'Mhd.CoupledWallReduction.SingleMode.solved_wall_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.solved_wall_power

/-- info: 'Mhd.CoupledWallReduction.SingleMode.solved_wall_power_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.solved_wall_power_reversal

/-- info: 'Mhd.CoupledWallReduction.SingleMode.equal_wall_distinct_fluid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.equal_wall_distinct_fluid

/-- info: 'Mhd.CoupledWallReduction.SingleMode.solved_defect_and_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.solved_defect_and_energy

/-- info: 'Mhd.CoupledWallReduction.SingleMode.state_bound_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.state_bound_attained

/-- info: 'Mhd.CoupledWallReduction.SingleMode.solved_wall_power_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.solved_wall_power_certificate

/-- info: 'Mhd.CoupledWallReduction.SingleMode.small_fixed_state_gap_large_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMode.small_fixed_state_gap_large_error

end

end Mhd.CoupledWallReduction
