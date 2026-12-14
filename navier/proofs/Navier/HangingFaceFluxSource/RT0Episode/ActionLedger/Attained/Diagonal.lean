import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.ReadOff
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ActiveControls

/-! # Diagonal instances: exact evidence in the continuous class

One landed unit cell with amount `3/c²` and west and south face columns `3/c`: form
`(3/c²)|v|²`, mass `(3/c²)(1 + c(x₁ + x₂))`, so the landed action is `|v|²/(1 + c(x₁ + x₂))`.
States in the unit square, `T = 1`, `τ = 1/2`, guard `x₁ + x₂ = 2` at `τ`, which forces `e`.
For `c, h > 0` with `(1 + h)² = 1 + 2c` the diagonal route `x₁ = x₂ = ((1 + 2ht)² - 1)/(2c)` on
`[0, 1/2]`, constant `e` afterwards, has normalized mass `1 + c(x₁ + x₂) = (1 + 2ht)²` along the
first slab; it first reaches the guard at `τ` and stays there. Evidence read off
it (`readTest`): `z = (2hc/3)/(1 + 2ht) (1, 1)`, slope `(4h/c)/(1 + 2ht) (1, 1)`, offset
`(4h/c²)/(1 + 2ht)`, no normals; zero potential on the second slab. It satisfies the landed rule
with all rates allowed, its price is `4h²/c²`, and that is the action of the route. The state
slack of this evidence is zero at every state and time of the first slab.

Instance I is `c = 3/2`, `h = 1` (minimum `16/9`); instance I' is `c = 1/2`, `h = √2 - 1`
(minimum `48 - 32√2`).
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal

open PotentialLower (Coord dot Cell action Potential Verified rate AC)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

noncomputable section

/-! ## The cell -/

/-- One unit cell; see the module summary. -/
def cell (c : ℝ) : Cell :=
  ⟨ActiveControls.unitSquare 0, 3 / c ^ 2, ⟨3 / c, 0, 0, 0⟩, ⟨0, 0, 3 / c, 0⟩⟩

def cells (c : ℝ) : Fin 1 → Cell := fun _ => cell c

/-- The state polygon: the unit square. -/
def square : Set Coord := Icc 0 1 ×ˢ Icc 0 1

theorem mass_eq (c : ℝ) (x : Coord) : (cell c).mass x = 3 / c ^ 2 + 3 / c * (x.1 + x.2) := by
  simp only [cell, Cell.mass, Cell.faces, Faces.net, ActiveControls.unitSquare]
  ring

theorem quadratic_eq (c : ℝ) (v : Coord) :
    (cell c).quadratic v = 3 / c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
  simp only [cell, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces,
    ActiveControls.unitSquare]
  ring

theorem tangent_eq (c : ℝ) (z : Coord) :
    (cell c).tangent z = (6 / c ^ 2 * z.1, 6 / c ^ 2 * z.2) := by
  simp only [cell, Cell.tangent, Cell.twiceGram, Cell.faces, ActiveControls.unitSquare,
    Prod.mk.injEq]
  constructor <;> ring

theorem gradient_eq (c : ℝ) : gradient (cell c) = (3 / c, 3 / c) := by
  simp only [gradient, cell, Faces.net, ActiveControls.unitSquare, Prod.mk.injEq]
  constructor <;> ring

theorem wet {c : ℝ} (hc : 0 < c) {x : Coord} (hx : x ∈ square) (i : Fin 1) :
    0 < (cells c i).mass x := by
  change 0 < (cell c).mass x
  rw [mass_eq]
  have := hx.1.1
  have := hx.2.1
  positivity

theorem action_eq {c : ℝ} (hc : 0 < c) {x : Coord} (hx : 0 < 1 + c * (x.1 + x.2)) (v : Coord) :
    action (cells c) x v = (v.1 ^ 2 + v.2 ^ 2) / (1 + c * (x.1 + x.2)) := by
  simp only [action, Fin.sum_univ_one, cells, mass_eq, quadratic_eq]
  have : 3 / c ^ 2 + 3 / c * (x.1 + x.2) = 3 / c ^ 2 * (1 + c * (x.1 + x.2)) := by
    field_simp
  rw [this, mul_div_mul_left _ _ (by positivity)]

/-! ## The route -/

def progress (c h t : ℝ) : ℝ := ((1 + 2 * h * t) ^ 2 - 1) / (2 * c)

def speed (c h t : ℝ) : ℝ := 2 * h * (1 + 2 * h * t) / c

/-- The diagonal route: the first slab, then rest. -/
def route (c h t : ℝ) : Coord := (progress c h (min t (1 / 2)), progress c h (min t (1 / 2)))

def velocity (c h t : ℝ) : Coord := (speed c h t, speed c h t)

theorem progress_hasDerivAt (c h t : ℝ) : HasDerivAt (progress c h) (speed c h t) t := by
  have d := ((((hasDerivAt_id' t).const_mul (2 * h)).const_add 1).pow 2).sub_const 1
    |>.div_const (2 * c)
  refine d.congr_deriv ?_
  simp only [speed, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  ring

theorem progress_zero (c h : ℝ) : progress c h 0 = 0 := by simp [progress]

theorem progress_half {c h : ℝ} (hc : 0 < c) (hch : (1 + h) ^ 2 = 1 + 2 * c) :
    progress c h (1 / 2) = 1 := by
  simp only [progress]
  rw [div_eq_one_iff_eq (by positivity)]
  linear_combination hch

theorem progress_mem {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : progress c h t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  have a : 0 ≤ 2 * h * t := by positivity
  have b : 2 * h * t ≤ h := by nlinarith
  simp only [progress, mem_Icc]
  constructor
  · apply div_nonneg _ (by positivity)
    nlinarith
  · rw [div_le_one (by positivity)]
    nlinarith

theorem progress_interior {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : progress c h t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  have a : 0 < 2 * h * t := by positivity
  have b : 2 * h * t < h := by nlinarith
  simp only [progress, mem_Ioo]
  constructor
  · apply div_pos _ (by positivity)
    nlinarith
  · rw [div_lt_one (by positivity)]
    nlinarith

theorem route_left {c h t : ℝ} (ht : t ≤ 1 / 2) :
    route c h t = (progress c h t, progress c h t) := by
  simp only [route, min_eq_left ht]

theorem route_right {c h t : ℝ} (hc : 0 < c) (hch : (1 + h) ^ 2 = 1 + 2 * c) (ht : 1 / 2 ≤ t) :
    route c h t = (1, 1) := by
  simp only [route, min_eq_right ht, progress_half hc hch]

theorem route_mem {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c) {t : ℝ}
    (ht : 0 ≤ t) : route c h t ∈ square := by
  rcases le_total t (1 / 2) with hl | hl
  · rw [route_left hl]
    have := progress_mem hc hh hch ⟨ht, hl⟩
    exact ⟨this, this⟩
  · rw [route_right hc hch hl]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩

theorem route_ac (c h a b : ℝ) : AC (route c h) a b := by
  have m : AbsolutelyContinuousOnInterval (fun t : ℝ => min t (1 / 2)) a b :=
    (LipschitzWith.id.min_const (1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have e : (fun t => progress c h (min t (1 / 2))) =
      fun t => 2 * h / c * min t (1 / 2) + 2 * h ^ 2 / c * (min t (1 / 2) * min t (1 / 2)) := by
    funext t
    simp only [progress]
    ring
  have p : AbsolutelyContinuousOnInterval (fun t => progress c h (min t (1 / 2))) a b := by
    rw [e]
    exact (m.const_mul _).add ((m.fun_mul m).const_mul _)
  exact ⟨p, p⟩

theorem rate_left {c h t : ℝ} (ht : t < 1 / 2) : rate (route c h) t = velocity c h t := by
  have close := (gt_mem_nhds ht).mono fun u hu => route_left (c := c) (h := h) hu.le
  have h₁ : (fun u => (route c h u).1) =ᶠ[nhds t] progress c h :=
    close.mono fun _ h => congrArg Prod.fst h
  have h₂ : (fun u => (route c h u).2) =ᶠ[nhds t] progress c h :=
    close.mono fun _ h => congrArg Prod.snd h
  simp only [rate, h₁.deriv_eq, h₂.deriv_eq, (progress_hasDerivAt c h t).deriv, velocity]

theorem rate_right {c h t : ℝ} (ht : 1 / 2 < t) : rate (route c h) t = 0 := by
  have close : (route c h) =ᶠ[nhds t] fun _ => route c h (1 / 2) :=
    (lt_mem_nhds ht).mono fun u hu => by simp only [route, min_eq_right hu.le, min_self]
  have h₁ : (fun u => (route c h u).1) =ᶠ[nhds t] fun _ => (route c h (1 / 2)).1 :=
    close.mono fun _ h => congrArg Prod.fst h
  have h₂ : (fun u => (route c h u).2) =ᶠ[nhds t] fun _ => (route c h (1 / 2)).2 :=
    close.mono fun _ h => congrArg Prod.snd h
  simp only [rate, h₁.deriv_eq, h₂.deriv_eq, deriv_const, Prod.mk_zero_zero]

/-- Forward rates almost everywhere: positive on the open first slab, zero on the second. -/
theorem route_forward {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ (rate (route c h) t).1 ∧ 0 ≤ (rate (route c h) t).2 := by
  filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t hn ht
  rcases lt_or_gt_of_ne hn with hl | hl
  · rw [rate_left hl]
    have : 0 < speed c h t := by
      have := ht.1
      simp only [speed]
      positivity
    exact ⟨this.le, this.le⟩
  · rw [rate_right hl]
    exact ⟨le_rfl, le_rfl⟩

/-- The route first reaches the guard at `τ`. -/
theorem route_strict {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c) :
    (route c h (1 / 2)).1 + (route c h (1 / 2)).2 = 2 ∧
      ∀ t ∈ Ico (0 : ℝ) (1 / 2), (route c h t).1 + (route c h t).2 < 2 := by
  refine ⟨by rw [route_right hc hch le_rfl]; norm_num, fun t ht => ?_⟩
  rw [route_left ht.2.le]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, progress_zero]
    norm_num
  · have := (progress_interior hc hh hch ⟨h0, ht.2⟩).2
    simp only
    linarith

/-! ## The read-off evidence -/

def costate (c h t : ℝ) : ℝ := 4 * h / c / (1 + 2 * h * t)

/-- Offset, then the two equal slope coefficients. -/
def evidence (c h : ℝ) : Potential :=
  ⟨fun t => 4 * h / c ^ 2 / (1 + 2 * h * t), costate c h, costate c h⟩

theorem reciprocal_hasDerivAt (k h t : ℝ) (ht : 1 + 2 * h * t ≠ 0) :
    HasDerivAt (fun s => k / (1 + 2 * h * s)) (-(2 * h * k) / (1 + 2 * h * t) ^ 2) t := by
  have d := ((hasDerivAt_id' t).const_mul (2 * h)).const_add 1
  refine ((hasDerivAt_const t k).div d ht).congr_deriv ?_
  ring

theorem reciprocal_ac (k : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    AbsolutelyContinuousOnInterval (fun s => k / (1 + 2 * h * s)) 0 (1 / 2) := by
  have pos : ∀ s ∈ uIcc (0 : ℝ) (1 / 2), 1 + 2 * h * s ≠ 0 := by
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    have := hs.1
    positivity
  have smooth : ContDiffOn ℝ 1 (fun s => k / (1 + 2 * h * s)) (uIcc 0 (1 / 2)) :=
    contDiffOn_const.div (by fun_prop) pos
  obtain ⟨_, hl⟩ := smooth.exists_lipschitzOnWith one_ne_zero (convex_uIcc _ _) isCompact_uIcc
  exact hl.absolutelyContinuousOnInterval

theorem evidence_regular {c h : ℝ} (hh : 0 ≤ h) : (evidence c h).RegularOn 0 (1 / 2) :=
  ⟨reciprocal_ac _ hh, reciprocal_ac _ hh, reciprocal_ac _ hh⟩

theorem denominator_pos {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) : 0 < 1 + 2 * h * t := by positivity

theorem mass_route {c h t : ℝ} (hc : 0 < c) (ht : t ≤ 1 / 2) :
    (cell c).mass (route c h t) = 3 / c ^ 2 * (1 + 2 * h * t) ^ 2 := by
  rw [route_left ht, mass_eq]
  simp only [progress]
  field_simp
  ring

theorem test_eq {c h t : ℝ} (hc : 0 < c) (hh : 0 ≤ h) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (i : Fin 1) :
    readTest (cells c) (route c h) (velocity c h) t i =
      (2 * h * c / 3 / (1 + 2 * h * t), 2 * h * c / 3 / (1 + 2 * h * t)) := by
  have hd := denominator_pos hh ht.1
  simp only [readTest, cells, mass_route hc ht.2, velocity, speed, Prod.smul_mk, smul_eq_mul,
    Prod.mk.injEq]
  constructor <;> field_simp

theorem deriv_costate {c h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    deriv (costate c h) t = -(8 * h ^ 2 / c) / (1 + 2 * h * t) ^ 2 := by
  rw [show costate c h = fun s => 4 * h / c / (1 + 2 * h * s) from rfl,
    (reciprocal_hasDerivAt _ h t (denominator_pos hh ht).ne').deriv]
  ring

theorem deriv_offset {c h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    deriv (evidence c h).offset t = -(8 * h ^ 2 / c ^ 2) / (1 + 2 * h * t) ^ 2 := by
  rw [show (evidence c h).offset = fun s => 4 * h / c ^ 2 / (1 + 2 * h * s) from rfl,
    (reciprocal_hasDerivAt _ h t (denominator_pos hh ht).ne').deriv]
  ring

theorem momentum {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), (evidence c h).slope t =
      ∑ i, (cells c i).tangent (readTest (cells c) (route c h) (velocity c h) t i) + 0 := by
  intro t ht
  have hd := denominator_pos hh ht.1
  simp only [Fin.sum_univ_one, add_zero, test_eq hc hh ht, cells, tangent_eq, Potential.slope,
    evidence, costate, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem costate_equation {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), (deriv (evidence c h).first t, deriv (evidence c h).second t) =
      0 - ∑ i, (cells c i).quadratic (readTest (cells c) (route c h) (velocity c h) t i) •
        gradient (cells c i) := by
  intro t ht
  have hd := denominator_pos hh ht.1
  simp only [evidence, deriv_costate hh ht.1, Fin.sum_univ_one, test_eq hc hh ht, cells,
    quadratic_eq, gradient_eq, zero_sub, Prod.smul_mk, smul_eq_mul, Prod.neg_mk, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem tight {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      stateSlack (cells c) (evidence c h) (readTest (cells c) (route c h) (velocity c h)) t
        (route c h t) = 0 := by
  intro t ht
  have hd := denominator_pos hh ht.1
  have hm := mass_route (h := h) hc ht.2
  have e1 : deriv (evidence c h).first t = -(8 * h ^ 2 / c) / (1 + 2 * h * t) ^ 2 :=
    deriv_costate hh ht.1
  have e2 : deriv (evidence c h).second t = -(8 * h ^ 2 / c) / (1 + 2 * h * t) ^ 2 :=
    deriv_costate hh ht.1
  rw [stateSlack, Potential.timePart, deriv_offset hh ht.1, e1, e2, Fin.sum_univ_one]
  change -((cell c).mass (route c h t) *
    (cell c).quadratic (readTest (cells c) (route c h) (velocity c h) t 0)) - _ = 0
  rw [hm, test_eq hc hh ht, quadratic_eq, route_left ht.2]
  simp only [dot, progress]
  field_simp
  ring

/-- The read-off evidence passes the landed rule with every rate allowed. -/
theorem verified {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) :
    Verified (cells c) square univ (evidence c h) (readTest (cells c) (route c h) (velocity c h))
      0 (1 / 2) :=
  readOff_verified (n := fun _ => 0) (μ := fun _ => 0) (evidence_regular hh)
    (fun _ hx => wet hc hx) (momentum hc hh) (fun _ _ _ _ => by simp [dot])
    (costate_equation hc hh) (fun _ _ _ _ => by simp [dot]) (tight hc hh)

theorem price {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c) :
    (evidence c h).eval (1 / 2) (1, 1) - (evidence c h).eval 0 (0, 0) = 4 * h ^ 2 / c ^ 2 := by
  simp only [Potential.eval, evidence, Potential.slope, costate, dot]
  have : (1 : ℝ) + 2 * h * (1 / 2) = 1 + h := by ring
  rw [this]
  have hc' : c = h * (2 + h) / 2 := by linear_combination (-1 / 2) * hch
  subst hc'
  field_simp
  ring

/-- The first slab of the route costs the price of its read-off evidence. -/
theorem first_slab {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c) :
    IntegrableOn (fun t => action (cells c) (route c h t) (rate (route c h) t)) (Ioc 0 (1 / 2)) ∧
      ∫ t in (0 : ℝ)..1 / 2, action (cells c) (route c h t) (rate (route c h) t) =
        4 * h ^ 2 / c ^ 2 := by
  have vel : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (1 / 2)), rate (route c h) t = velocity c h t := by
    filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2)),
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1 / 2))] with t hn ht
    exact rate_left (lt_of_le_of_ne ht.2 hn)
  obtain ⟨hi, he⟩ := readOff_exact (n := fun _ => 0) (evidence_regular hh.le)
    (fun _ hx => wet hc hx) (momentum hc hh.le) (fun _ _ => by simp [dot]) (tight hc hh.le)
    (fun t ht => route_mem hc hh hch ht.1) (by norm_num) (route_ac c h 0 (1 / 2)) vel
  refine ⟨hi, ?_⟩
  rw [← he, route_right hc hch le_rfl, route_left (by norm_num), progress_zero]
  exact price hc hh hch

/-- The second slab of the route is at rest. -/
theorem second_slab {c h : ℝ} :
    IntegrableOn (fun t => action (cells c) (route c h t) (rate (route c h) t)) (Ioc (1 / 2) 1) ∧
      ∫ t in (1 / 2 : ℝ)..1, action (cells c) (route c h t) (rate (route c h) t) = 0 := by
  have zero : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, action (cells c) (route c h t) (rate (route c h) t) = 0 := by
    intro t ht
    simp [rate_right ht.1, action, quadratic_zero]
  have ae : ∀ᵐ t ∂volume.restrict (Ioc (1 / 2 : ℝ) 1),
      action (cells c) (route c h t) (rate (route c h) t) = 0 := by
    filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne 1),
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (1 / 2 : ℝ)) (b := 1))] with t hn ht
    exact zero t ⟨ht.1, lt_of_le_of_ne ht.2 hn⟩
  refine ⟨(integrableOn_zero).congr_fun_ae (ae.mono fun _ h => h.symm), ?_⟩
  rw [intervalIntegral.integral_of_le (by norm_num), integral_congr_ae ae, integral_zero]

/-- The diagonal route costs `4h²/c²`. -/
theorem attained {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c) :
    IntegrableOn (fun t => action (cells c) (route c h t) (rate (route c h) t)) (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, action (cells c) (route c h t) (rate (route c h) t) =
        4 * h ^ 2 / c ^ 2 := by
  obtain ⟨i₁, e₁⟩ := first_slab hc hh hch
  obtain ⟨i₂, e₂⟩ := second_slab (c := c) (h := h)
  have hu : Ioc (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioc (1 / 2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  refine ⟨hu ▸ i₁.union i₂, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 i₁)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 i₂), e₁, e₂, add_zero]

/-- A zero potential with zero tests passes the landed rule on any wet set. -/
theorem zero_verified {ι : Type*} [Fintype ι] (cells : ι → Cell) {states : Set Coord}
    (wet : ∀ x ∈ states, ∀ i, 0 < (cells i).mass x) (a b : ℝ) :
    Verified cells states univ (Potential.linear (0, 0) 0) (fun _ _ => 0) a b where
  regular := Potential.linear_regular _ _ _ _
  wet := wet
  rate_test t _ v _ := by simp [Potential.linear, Potential.slope, dot, tangent_zero]
  state_test t _ x _ := by
    rw [Potential.linear_timePart]
    simp [quadratic_zero]

/-- Every absolutely continuous route in the square with the endpoints, the contact equation
at `τ = 1/2` and integrable action costs at least `4h²/c²`. Rates are arbitrary. -/
theorem lower {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (hch : (1 + h) ^ 2 = 1 + 2 * c)
    {r : ℝ → Coord} (hr : AC r 0 1) (inside : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ square)
    (start : r 0 = (0, 0)) (guard : (r (1 / 2)).1 + (r (1 / 2)).2 = 2) (finish : r 1 = (1, 1))
    (finite : IntegrableOn (fun t => action (cells c) (r t) (rate r t)) (Ioc 0 1)) :
    4 * h ^ 2 / c ^ 2 ≤ ∫ t in (0 : ℝ)..1, action (cells c) (r t) (rate r t) := by
  let contact : Set Coord := {x | x ∈ square ∧ x.1 + x.2 = 2}
  have adm (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
      ∀ᵐ t ∂volume.restrict (Ioc a b), r t ∈ square ∧ rate r t ∈ (univ : Set Coord) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    exact ⟨inside t ⟨ha.trans ht.1.le, ht.2.trans hb⟩, mem_univ _⟩
  have seam : ∀ x ∈ contact, (evidence c h).eval (1 / 2) (1, 1) ≤
      (evidence c h).eval (1 / 2) x - (Potential.linear (0, 0) 0).eval (1 / 2) x := by
    rintro x ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hs⟩
    have e : x = (1, 1) := Prod.ext (by simp only; linarith) (by simp only; linarith)
    subst e
    simp [Potential.linear, Potential.eval, Potential.slope, dot]
  have bound := PotentialLower.twoSlab_lower (verified hc hh.le)
    (zero_verified (cells c) (fun _ hx => wet hc hx) (1 / 2) 1) (by norm_num) (by norm_num) hr
    (adm _ _ le_rfl (by norm_num)) (adm _ _ (by norm_num) le_rfl)
    (show r (1 / 2) ∈ contact from ⟨inside _ ⟨by norm_num, by norm_num⟩, guard⟩) seam finite
  have hp := price hc hh hch
  simp only [Potential.linear, Potential.eval, Potential.slope, dot, start, finish] at bound hp ⊢
  linarith

/-- Face-free: the state slack of the read-off evidence vanishes at every state. -/
theorem flat {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (x : Coord) :
    stateSlack (cells c) (evidence c h) (readTest (cells c) (route c h) (velocity c h)) t x = 0 :=
  readOff_flat (by simpa only [zero_sub] using costate_equation hc hh t ht) (tight hc hh t ht) x

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal
