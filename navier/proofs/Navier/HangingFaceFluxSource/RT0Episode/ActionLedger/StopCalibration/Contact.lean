import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Unique

/-! # An irrational optimal contact in the landed class

Two landed unit cells: amount `1` with first column `(1, 1, 1, 1)/4` (net free, form `v₁²/8`,
mass `1`), and amount `2` with second column `(-1, 1, -1, 1)/4` (unit net, form `v₂²/24`, mass
`2 - x₂`). On the unit square the landed action is `v₁²/8 + v₂²/(24 (2 - x₂))`; the coordinates
decouple. Take the
unit square, `T = 1`, `τ = 1/2`, the level `x₁ = 1/3` and endpoints `(0, 0)`, `(1, 1)`.

The first coordinate pays at least `(1/8)(2/9 + 8/9)` by Cauchy and Schwarz on each slab. With the
flattening `v = Ψ(x₂)`, `Ψ' = 1/√(2 - y)`, `Ψ(y) = 2(√2 - √(2 - y))` on `[0, 1]`, the second pays
`(1/24) ∫ v'² ≥ (√2 - 1)²/6`. Both bounds are defect identities, so a competitor at the total
price has the rates `2/3`, `4/3` and constant `v' = 2(√2 - 1)`; at `t = 1/2` this fixes
`x₂ = (5 - 2√2)/4`. The route with `x₂(t) = 2 - (√2 - (√2 - 1) t)²` attains the price. Every
minimizer therefore meets the level at `(1/3, (5 - 2√2)/4)`, an irrational ordinate.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Contact

open PotentialLower (Coord rate AC Cell action)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

noncomputable section

/-! ## The cells -/

/-- Two unit cells; see the module summary. -/
def contactCells : Fin 2 → Cell :=
  ![⟨ActiveControls.unitSquare 0, 1, ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4⟩, ⟨0, 0, 0, 0⟩⟩,
    ⟨ActiveControls.unitSquare 0, 2, ⟨0, 0, 0, 0⟩, ⟨-1 / 4, 1 / 4, -1 / 4, 1 / 4⟩⟩]

theorem contact_mass (x : Coord) :
    (contactCells 0).mass x = 1 ∧ (contactCells 1).mass x = 2 - x.2 := by
  constructor
  · simp [contactCells, Cell.mass, Cell.faces, ActiveControls.unitSquare,
      Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net]
  · simp [contactCells, Cell.mass, Cell.faces, ActiveControls.unitSquare,
      Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net]
    ring

theorem contact_wet {x : Coord} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (i : Fin 2) :
    0 < (contactCells i).mass x := by
  obtain ⟨m₀, m₁⟩ := contact_mass x
  fin_cases i
  · change 0 < (contactCells 0).mass x
    rw [m₀]
    norm_num
  · change 0 < (contactCells 1).mass x
    rw [m₁]
    linarith [hx.2.2]

theorem contact_action {x : Coord} (hx : x.2 ≠ 2) (v : Coord) :
    action contactCells x v = v.1 ^ 2 / 8 + v.2 ^ 2 / (24 * (2 - x.2)) := by
  have h : 2 - x.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  obtain ⟨m₀, m₁⟩ := contact_mass x
  simp only [action, Fin.sum_univ_two, m₀, m₁]
  simp only [contactCells, Cell.quadratic, PhaseLift.cellQuadratic, Cell.faces,
    ActiveControls.unitSquare, Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-! ## The flattening of the second coordinate -/

/-- `g(y) = 1/√(2 - y)`. -/
def flat (y : ℝ) : ℝ := 1 / Real.sqrt (2 - y)

theorem flat_continuousOn : ContinuousOn flat (Icc 0 1) :=
  continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.sub continuousOn_id)) fun y hy =>
      (Real.sqrt_pos.2 (by linarith [hy.2])).ne'

/-- `Ψ(y) = ∫₀ʸ g = 2(√2 - √(2 - y))` on `[0, 1]`. -/
theorem flat_primitive {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..y, frozen flat z = 2 * (Real.sqrt 2 - Real.sqrt (2 - y)) := by
  have sub (z : ℝ) (hz : z ∈ uIcc (0 : ℝ) y) : z ∈ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hy.1] at hz
    exact ⟨hz.1, hz.2.trans hy.2⟩
  rw [intervalIntegral.integral_congr fun z hz => frozen_eq (sub z hz)]
  have deriv (z : ℝ) (hz : z ∈ uIcc (0 : ℝ) y) :
      HasDerivAt (fun z => -2 * Real.sqrt (2 - z)) (flat z) z := by
    have pos : 0 < 2 - z := by linarith [(sub z hz).2]
    have d := (((hasDerivAt_id' z).const_sub 2).sqrt pos.ne').const_mul (-2)
    refine d.congr_deriv ?_
    have p := Real.sqrt_pos.2 pos
    unfold flat
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    ((flat_continuousOn.mono fun z hz => sub z (by rwa [uIcc_of_le hy.1]))
      |>.intervalIntegrable_of_Icc hy.1)]
  norm_num
  ring

/-- `Ψ(1) = 2(√2 - 1)`. -/
theorem flat_one : ∫ z in (0 : ℝ)..1, frozen flat z = 2 * (Real.sqrt 2 - 1) := by
  rw [flat_primitive ⟨zero_le_one, le_rfl⟩]
  norm_num

/-! ## The price and its defect identity -/

theorem rate_sq_bound {r : ℝ → Coord}
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (finite : IntegrableOn (fun t => action contactCells (r t) (rate r t)) (Ioc 0 1)) :
    IntervalIntegrable (fun t => deriv (fun u => (r u).1) t ^ 2) volume 0 1 ∧
      IntervalIntegrable (fun t => deriv (fun u => (r u).2) t ^ 2 / (2 - (r t).2)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have eq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : action contactCells (r t) (rate r t) =
      deriv (fun u => (r u).1) t ^ 2 / 8 +
        deriv (fun u => (r u).2) t ^ 2 / (24 * (2 - (r t).2)) := by
    rw [contact_action (by linarith [(states t (Ioc_subset_Icc_self ht)).2.2])]
    rfl
  have pos (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < 2 - (r t).2 := by
    linarith [(states t (Ioc_subset_Icc_self ht)).2.2]
  have m₂ : AEStronglyMeasurable (fun t => deriv (fun u => (r u).2) t ^ 2 / (2 - (r t).2))
      (volume.restrict (Ioc 0 1)) := by
    have e : (fun t => deriv (fun u => (r u).2) t ^ 2 / (2 - (r t).2)) =ᵐ[volume.restrict
        (Ioc 0 1)] fun t => 24 * action contactCells (r t) (rate r t) -
          3 * deriv (fun u => (r u).1) t ^ 2 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun t ht => ?_
      rw [eq t ht]
      have := (pos t ht).ne'
      field_simp
      ring
    exact (((finite.const_mul 24).aestronglyMeasurable).sub
      (((measurable_deriv _).pow_const 2).aestronglyMeasurable.const_mul 3)).congr e.symm
  constructor
  · refine (finite.const_mul 8).mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), eq t ht]
    have := div_nonneg (sq_nonneg (deriv (fun u => (r u).2) t))
      (mul_pos (by norm_num : (0 : ℝ) < 24) (pos t ht)).le
    nlinarith
  · refine (finite.const_mul 24).mono' m₂
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_))
    have p := pos t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) p.le), eq t ht]
    have e : deriv (fun u => (r u).2) t ^ 2 / (24 * (2 - (r t).2)) =
        deriv (fun u => (r u).2) t ^ 2 / (2 - (r t).2) / 24 := by
      field_simp
    rw [e]
    nlinarith [sq_nonneg (deriv (fun u => (r u).1) t)]

/-- Exact defect identity. With `v = Ψ(x₂)` the action is
`5/36 + (√2 - 1)²/6` plus an eighth of the squared deviations of `x₁'` from `2/3` and `4/3` on the
two slabs plus a twenty-fourth of the squared deviation of `v'` from `2(√2 - 1)`. -/
theorem contact_identity {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 2)).1 = 1 / 3)
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (finite : IntegrableOn (fun t => action contactCells (r t) (rate r t)) (Ioc 0 1)) :
    ∫ t in (0 : ℝ)..1, action contactCells (r t) (rate r t) =
      5 / 36 + (Real.sqrt 2 - 1) ^ 2 / 6 +
        ((∫ t in (0 : ℝ)..1 / 2, ((rate r t).1 - 2 / 3) ^ 2) +
          ∫ t in (1 / 2 : ℝ)..1, ((rate r t).1 - 4 / 3) ^ 2) / 8 +
        (∫ t in (0 : ℝ)..1, (deriv (fun t => ∫ z in (0 : ℝ)..(r t).2, frozen flat z) t -
          2 * (Real.sqrt 2 - 1)) ^ 2) / 24 := by
  obtain ⟨s₁, s₂⟩ := rate_sq_bound states finite
  obtain ⟨acV, dV⟩ := Route.primitive_chain flat_continuousOn hr.second
  set V := fun t => ∫ z in (0 : ℝ)..(r t).2, frozen flat z with hV
  -- `V'² = x₂'²/(2 - x₂)` almost everywhere.
  have vsq : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      deriv V t ^ 2 = deriv (fun u => (r u).2) t ^ 2 / (2 - (r t).2) := by
    have dV' := (ae_restrict_iff' measurableSet_Ioc).2 (dV.mono fun t h' hmem =>
      h' (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hmem))
    filter_upwards [dV', ae_restrict_mem measurableSet_Ioc] with t hd hmem
    have hx := (states t (Ioc_subset_Icc_self hmem)).2
    rw [(hd hx).deriv, mul_pow]
    have pos : 0 < 2 - (r t).2 := by linarith [hx.2]
    unfold flat
    rw [div_pow, Real.sq_sqrt pos.le]
    ring
  have sV : IntervalIntegrable (fun t => deriv V t ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at s₂ ⊢
    exact s₂.congr_fun_ae (vsq.mono fun t ht => ht.symm)
  have subL : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have subR : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have d₁L := integral_defect (2 / 3) (hr.first.mono subL) (s₁.mono_set subL)
  have d₁R := integral_defect (4 / 3) (hr.first.mono subR) (s₁.mono_set subR)
  have dV₀ := integral_defect (2 * (Real.sqrt 2 - 1)) acV sV
  have v0 : V 0 = 0 := by simp [hV, start]
  have v1 : V 1 = 2 * (Real.sqrt 2 - 1) := by simp only [hV, finish]; exact flat_one
  have hx₀ : (r 0).1 = 0 := by rw [start]
  have hx₁ : (r 1).1 = 1 := by rw [finish]
  simp only [hx₀, hx₁, hit] at d₁L d₁R
  rw [v0, v1] at dV₀
  have whole : ∫ t in (0 : ℝ)..1, action contactCells (r t) (rate r t) =
      ((∫ t in (0 : ℝ)..1 / 2, deriv (fun u => (r u).1) t ^ 2) +
        ∫ t in (1 / 2 : ℝ)..1, deriv (fun u => (r u).1) t ^ 2) / 8 +
      (∫ t in (0 : ℝ)..1, deriv V t ^ 2) / 24 := by
    have e : ∫ t in (0 : ℝ)..1, action contactCells (r t) (rate r t) =
        ∫ t in (0 : ℝ)..1, (deriv (fun u => (r u).1) t ^ 2 / 8 + deriv V t ^ 2 / 24) := by
      refine intervalIntegral.integral_congr_ae ?_
      have vsq' := (ae_restrict_iff' measurableSet_Ioc).1 vsq
      filter_upwards [vsq'] with t ht hmem
      rw [uIoc_of_le zero_le_one] at hmem
      have hx := (states t (Ioc_subset_Icc_self hmem)).2
      rw [contact_action (by linarith [hx.2]), ht hmem]
      have pos : 0 < 2 - (r t).2 := by linarith [hx.2]
      change deriv (fun u => (r u).1) t ^ 2 / 8 +
        deriv (fun u => (r u).2) t ^ 2 / (24 * (2 - (r t).2)) = _
      field_simp
    rw [e, intervalIntegral.integral_add (s₁.div_const 8) (sV.div_const 24),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      ← intervalIntegral.integral_add_adjacent_intervals (s₁.mono_set subL) (s₁.mono_set subR)]
  rw [whole]
  change _ = _ + ((∫ t in (0 : ℝ)..1 / 2, (deriv (fun u => (r u).1) t - 2 / 3) ^ 2) +
    ∫ t in (1 / 2 : ℝ)..1, (deriv (fun u => (r u).1) t - 4 / 3) ^ 2) / 8 + _
  rw [d₁L, d₁R, dV₀]
  ring

/-- Every admitted competitor costs at least `5/36 + (√2 - 1)²/6`. -/
theorem contact_lower {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 2)).1 = 1 / 3)
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (finite : IntegrableOn (fun t => action contactCells (r t) (rate r t)) (Ioc 0 1)) :
    5 / 36 + (Real.sqrt 2 - 1) ^ 2 / 6 ≤
      ∫ t in (0 : ℝ)..1, action contactCells (r t) (rate r t) := by
  rw [contact_identity hr start finish hit states finite]
  have a := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    fun t _ => sq_nonneg ((rate r t).1 - 2 / 3)
  have b := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    fun t _ => sq_nonneg ((rate r t).1 - 4 / 3)
  have c := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ =>
    sq_nonneg (deriv (fun t => ∫ z in (0 : ℝ)..(r t).2, frozen flat z) t -
      2 * (Real.sqrt 2 - 1))
  linarith

/-- A competitor at the price meets the level at `(1/3, (5 - 2√2)/4)`. -/
theorem contact_point {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (finish : r 1 = (1, 1)) (hit : (r (1 / 2)).1 = 1 / 3)
    (states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (finite : IntegrableOn (fun t => action contactCells (r t) (rate r t)) (Ioc 0 1))
    (minimal : ∫ t in (0 : ℝ)..1, action contactCells (r t) (rate r t) ≤
      5 / 36 + (Real.sqrt 2 - 1) ^ 2 / 6) :
    r (1 / 2) = (1 / 3, (5 - 2 * Real.sqrt 2) / 4) := by
  have id := contact_identity hr start finish hit states finite
  obtain ⟨acV, -⟩ := Route.primitive_chain flat_continuousOn hr.second
  set V := fun t => ∫ z in (0 : ℝ)..(r t).2, frozen flat z with hV
  obtain ⟨-, s₂⟩ := rate_sq_bound states finite
  have a := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    fun t _ => sq_nonneg ((rate r t).1 - 2 / 3)
  have b := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    fun t _ => sq_nonneg ((rate r t).1 - 4 / 3)
  have c := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ =>
    sq_nonneg (deriv V t - 2 * (Real.sqrt 2 - 1))
  have zero : ∫ t in (0 : ℝ)..1, (deriv V t - 2 * (Real.sqrt 2 - 1)) ^ 2 = 0 := by linarith
  -- `v' = 2(√2 - 1)` almost everywhere, so `v(1/2) = √2 - 1`.
  have sVi : IntervalIntegrable (fun t => (deriv V t - 2 * (Real.sqrt 2 - 1)) ^ 2) volume 0 1 :=
    defect_integrable _ acV (by
      obtain ⟨-, dV⟩ := Route.primitive_chain flat_continuousOn hr.second
      have vsq : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
          deriv V t ^ 2 = deriv (fun u => (r u).2) t ^ 2 / (2 - (r t).2) := by
        have dV' := (ae_restrict_iff' measurableSet_Ioc).2 (dV.mono fun t h' hmem =>
          h' (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hmem))
        filter_upwards [dV', ae_restrict_mem measurableSet_Ioc] with t hd hmem
        have hx := (states t (Ioc_subset_Icc_self hmem)).2
        rw [(hd hx).deriv, mul_pow]
        have pos : 0 < 2 - (r t).2 := by linarith [hx.2]
        unfold flat
        rw [div_pow, Real.sq_sqrt pos.le]
        ring
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at s₂ ⊢
      exact s₂.congr_fun_ae (vsq.mono fun t ht => ht.symm))
  have ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (ae_of_all _ fun t => sq_nonneg _) sVi).1 zero
  have slope : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), deriv V t = 2 * (Real.sqrt 2 - 1) := by
    filter_upwards [ae] with t ht
    simp only [Pi.zero_apply] at ht
    nlinarith [sq_nonneg (deriv V t - 2 * (Real.sqrt 2 - 1))]
  have aff := affine_of_ae_deriv zero_le_one acV slope
  have vh := aff (1 / 2) (by norm_num)
  have v0 : V 0 = 0 := by simp [hV, start]
  rw [v0] at vh
  have hy := states (1 / 2) (by norm_num)
  change ∫ z in (0 : ℝ)..(r (1 / 2)).2, frozen flat z = _ at vh
  rw [flat_primitive hy.2] at vh
  -- Solve `2(√2 - √(2 - y)) = √2 - 1`.
  set y := (r (1 / 2)).2
  have q : Real.sqrt (2 - y) = (Real.sqrt 2 + 1) / 2 := by linarith
  have q2 : 2 - y = ((Real.sqrt 2 + 1) / 2) ^ 2 := by
    rw [← q, Real.sq_sqrt (by linarith [hy.2.2])]
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine Prod.ext hit ?_
  change y = _
  nlinarith [q2, s2]

/-! ## The minimizer -/

/-- `x₂(t) = 2 - (√2 - (√2 - 1) t)²`. -/
def height (t : ℝ) : ℝ := 2 - (Real.sqrt 2 - (Real.sqrt 2 - 1) * t) ^ 2

/-- The optimal route: rates `2/3` and `4/3` for `x₁`, the height `x₂ = height t`. -/
def contactRoute : ℝ → Coord :=
  ActiveControls.glue (1 / 2) (fun t => (2 / 3 * t, height t))
    (fun t => (1 / 3 + 4 / 3 * (t - 1 / 2), height t))

theorem height_hasDerivAt (t : ℝ) :
    HasDerivAt height (2 * (Real.sqrt 2 - 1) * (Real.sqrt 2 - (Real.sqrt 2 - 1) * t)) t := by
  have d := (((hasDerivAt_id' t).const_mul (Real.sqrt 2 - 1)).const_sub (Real.sqrt 2)).pow 2
  refine (d.const_sub 2).congr_deriv ?_
  simp
  ring

theorem height_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ Real.sqrt 2 - (Real.sqrt 2 - 1) * t ∧ height t ∈ Icc (0 : ℝ) 1 := by
  have s1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have q : 1 ≤ Real.sqrt 2 - (Real.sqrt 2 - 1) * t := by nlinarith [ht.2]
  have q' : Real.sqrt 2 - (Real.sqrt 2 - 1) * t ≤ Real.sqrt 2 := by nlinarith [ht.1]
  refine ⟨q, ?_, ?_⟩ <;> unfold height <;> nlinarith

theorem contactRoute_left {t : ℝ} (h : t ≤ 1 / 2) : contactRoute t = (2 / 3 * t, height t) :=
  ActiveControls.glue_left h

theorem contactRoute_right {t : ℝ} (h : 1 / 2 ≤ t) :
    contactRoute t = (1 / 3 + 4 / 3 * (t - 1 / 2), height t) := by
  rcases h.lt_or_eq with h | h
  · exact ActiveControls.glue_right h
  · subst h
    rw [contactRoute_left le_rfl]
    ext <;> norm_num

theorem contactRoute_rate_left {t : ℝ} (h : t < 1 / 2) :
    rate contactRoute t =
      (2 / 3, 2 * (Real.sqrt 2 - 1) * (Real.sqrt 2 - (Real.sqrt 2 - 1) * t)) := by
  rw [contactRoute, ActiveControls.rate_glue_left h]
  have d : HasDerivAt (fun u : ℝ => 2 / 3 * u) (2 / 3) t :=
    ((hasDerivAt_id' t).const_mul _).congr_deriv (mul_one _)
  simp only [rate, d.deriv, (height_hasDerivAt t).deriv]

theorem contactRoute_rate_right {t : ℝ} (h : 1 / 2 < t) :
    rate contactRoute t =
      (4 / 3, 2 * (Real.sqrt 2 - 1) * (Real.sqrt 2 - (Real.sqrt 2 - 1) * t)) := by
  rw [contactRoute, ActiveControls.rate_glue_right h]
  have d : HasDerivAt (fun u : ℝ => 1 / 3 + 4 / 3 * (u - 1 / 2)) (4 / 3) t :=
    ((((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).const_mul (4 / 3 : ℝ)).const_add
      (1 / 3 : ℝ)).congr_deriv (mul_one _)
  simp only [rate, d.deriv, (height_hasDerivAt t).deriv]

private theorem const_integral {f : ℝ → ℝ} {p q c : ℝ} (hpq : p ≤ q)
    (h : ∀ t ∈ Ioo p q, f t = c) :
    IntervalIntegrable f volume p q ∧ ∫ t in p..q, f t = c * (q - p) := by
  have ae : (fun _ => c) =ᵐ[volume.restrict (Ioc p q)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne q] with t hq ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 hq⟩).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).2
    ((intervalIntegrable_const (c := c)).1.congr_fun_ae ae), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hpq (g := fun _ => c) (fun t ht => h t ht),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem height_action {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w w' : ℝ) :
    action contactCells (w, height t)
      (w', 2 * (Real.sqrt 2 - 1) * (Real.sqrt 2 - (Real.sqrt 2 - 1) * t)) =
      w' ^ 2 / 8 + (Real.sqrt 2 - 1) ^ 2 / 6 := by
  obtain ⟨q, hb⟩ := height_bounds ht
  rw [contact_action (by linarith [hb.2])]
  have e : 2 - (w, height t).2 = (Real.sqrt 2 - (Real.sqrt 2 - 1) * t) ^ 2 := by
    simp only [height]
    ring
  rw [e]
  have : (Real.sqrt 2 - (Real.sqrt 2 - 1) * t) ≠ 0 := by linarith
  field_simp
  ring

/-- The optimal route is admitted in the landed sense (unit square, forward rates, strict first
contact with `x₁ = 1/3` at `1/2`, integrable action) and costs `5/36 + (√2 - 1)²/6`. -/
theorem contactRoute_admitted :
    AC contactRoute 0 1 ∧ contactRoute 0 = (0, 0) ∧ contactRoute 1 = (1, 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, contactRoute t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        0 ≤ (rate contactRoute t).1 ∧ 0 ≤ (rate contactRoute t).2) ∧
      (contactRoute (1 / 2)).1 = 1 / 3 ∧ (∀ t ∈ Ico (0 : ℝ) (1 / 2), (contactRoute t).1 < 1 / 3) ∧
      IntegrableOn (fun t => action contactCells (contactRoute t) (rate contactRoute t))
        (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, action contactCells (contactRoute t) (rate contactRoute t) =
        5 / 36 + (Real.sqrt 2 - 1) ^ 2 / 6 := by
  have dq (t : ℝ) := height_hasDerivAt t
  have hq : Continuous fun t : ℝ =>
      2 * (Real.sqrt 2 - 1) * (Real.sqrt 2 - (Real.sqrt 2 - 1) * t) := by fun_prop
  have lip (p : ℝ → ℝ) (p' : ℝ) (hp : ∀ t, HasDerivAt p p' t) (a b : ℝ) :
      ActiveControls.Lipschitz (fun t => (p t, height t)) a b := by
    obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (f' := fun _ => p') (a := a)
      (b := b) (fun t _ => hp t) continuousOn_const
    obtain ⟨L, hL⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := a) (b := b)
      (fun t _ => dq t) hq.continuousOn
    exact ⟨max K L, hK.weaken (le_max_left _ _), hL.weaken (le_max_right _ _)⟩
  have ac : AC contactRoute 0 1 := by
    refine ActiveControls.Lipschitz.ac ?_ zero_le_one
    refine ActiveControls.Lipschitz.glue
      (lip (fun t => 2 / 3 * t) (2 / 3) (fun t => ((hasDerivAt_id' t).const_mul _).congr_deriv
        (mul_one _)) 0 (1 / 2))
      (lip (fun t => 1 / 3 + 4 / 3 * (t - 1 / 2)) (4 / 3) (fun t =>
        ((((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).const_mul (4 / 3 : ℝ)).const_add
          (1 / 3 : ℝ)).congr_deriv (mul_one _)) (1 / 2) 1) ?_
    ext <;> norm_num
  obtain ⟨iL, vL⟩ := const_integral (f := fun t =>
      action contactCells (contactRoute t) (rate contactRoute t))
    (c := (2 / 3) ^ 2 / 8 + (Real.sqrt 2 - 1) ^ 2 / 6) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    fun t ht => by
      rw [contactRoute_rate_left ht.2, contactRoute_left ht.2.le]
      exact height_action ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩ _ _
  obtain ⟨iR, vR⟩ := const_integral (f := fun t =>
      action contactCells (contactRoute t) (rate contactRoute t))
    (c := (4 / 3) ^ 2 / 8 + (Real.sqrt 2 - 1) ^ 2 / 6) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    fun t ht => by
      rw [contactRoute_rate_right ht.1, contactRoute_right ht.1.le]
      exact height_action ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2.le⟩ _ _
  refine ⟨ac, ?_, ?_, fun t ht => ?_, ?_, ?_, fun t ht => ?_,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (iL.trans iR), ?_⟩
  · rw [contactRoute_left (by norm_num)]
    ext <;> simp [height]
  · rw [contactRoute_right (by norm_num)]
    ext
    · norm_num
    · norm_num [height]
  · have hb := (height_bounds ht).2
    rcases le_total t (1 / 2) with h | h
    · rw [contactRoute_left h]
      exact ⟨⟨by linarith [ht.1], by linarith⟩, hb⟩
    · rw [contactRoute_right h]
      exact ⟨⟨by linarith, by linarith [ht.2]⟩, hb⟩
  · filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 / 2)),
      ae_restrict_mem measurableSet_Ioc] with t hne hmem
    have q := (height_bounds (Ioc_subset_Icc_self hmem)).1
    have s1 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [contactRoute_rate_left h]
      exact ⟨by norm_num, by nlinarith⟩
    · rw [contactRoute_rate_right h]
      exact ⟨by norm_num, by nlinarith⟩
  · rw [contactRoute_left le_rfl]
    norm_num
  · rw [contactRoute_left ht.2.le]
    change 2 / 3 * t < 1 / 3
    linarith [ht.2]
  · rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
    ring

theorem contact_irrational : Irrational ((5 - 2 * Real.sqrt 2) / 4) := by
  rintro ⟨q, hq⟩
  apply irrational_sqrt_two
  refine ⟨(5 - 4 * q) / 2, ?_⟩
  push_cast
  linarith [hq]

/-- Headline (decides R4 in the landed class). For the two landed cells, wet on the unit square
(`contact_wet`), with `T = 1`, `τ = 1/2`, level `x₁ = 1/3` and endpoints `(0, 0)`, `(1, 1)`: every
absolutely continuous competitor in the unit square with the contact `x₁(1/2) = 1/3` and integrable
landed action costs at least `5/36 + (√2 - 1)²/6`; the route `contactRoute` is admitted in the
landed sense and attains it; every competitor costing no more meets the level at
`(1/3, (5 - 2√2)/4)`; and that ordinate is irrational. -/
theorem irrational_contact :
    (∀ r : ℝ → Coord, AC r 0 1 → r 0 = (0, 0) → r 1 = (1, 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) → (r (1 / 2)).1 = 1 / 3 →
      IntegrableOn (fun t => action contactCells (r t) (rate r t)) (Ioc 0 1) →
      ∫ t in (0 : ℝ)..1, action contactCells (contactRoute t) (rate contactRoute t) ≤
        ∫ t in (0 : ℝ)..1, action contactCells (r t) (rate r t) ∧
      (∫ t in (0 : ℝ)..1, action contactCells (r t) (rate r t) ≤
        ∫ t in (0 : ℝ)..1, action contactCells (contactRoute t) (rate contactRoute t) →
        r (1 / 2) = (1 / 3, (5 - 2 * Real.sqrt 2) / 4))) ∧
    contactRoute (1 / 2) = (1 / 3, (5 - 2 * Real.sqrt 2) / 4) ∧
    Irrational ((5 - 2 * Real.sqrt 2) / 4) := by
  have cost := contactRoute_admitted.2.2.2.2.2.2.2.2
  refine ⟨fun r hr start finish states hit finite => ?_, ?_, contact_irrational⟩
  · rw [cost]
    exact ⟨contact_lower hr start finish hit states finite,
      contact_point hr start finish hit states finite⟩
  · obtain ⟨ac, r0, r1, mem, -, hit, -, fin, -⟩ := contactRoute_admitted
    exact contact_point ac r0 r1 hit mem fin cost.le

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Contact
