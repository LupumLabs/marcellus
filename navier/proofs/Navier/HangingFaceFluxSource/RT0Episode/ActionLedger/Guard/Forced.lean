import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard.Dual

/-! # A forced jump at the contact time (G7)

Unit square, `G = I`, `T = 1`, `τ = 1/4`, guard `x₁ + x₂ = 1`, endpoints `(0, 0)` and `(1, 1)`.
One throughflow unit cell of constant amount `1/4` displays `G = I` as the landed action. The
landed two-slab rule with the constant covectors `(4, 4)` and `(4/3, 4/3)` and seam price `8/9`
gives the lower bound `8/3` for every absolutely continuous path from `(0, 0)` to `(1, 1)` with
`x₁ + x₂ = 1` at `τ` and integrable action, and the two chords through `(1/2, 1/2)` with
velocities `(2, 2)` and `(2/3, 2/3)` cost `8/3`. Both rates are positive on both slabs, so every
costate system of the chords with `M = 2r'` is `(4, 4)` before and `(4/3, 4/3)` after the
contact. A landed certificate with equal
covectors at `τ` has a seam price independent of the contact point, so it also bounds the
straight diagonal, which costs `2`: no such certificate reaches `8/3`. The same holds in the
almost-everywhere feasible class of the dual (`FeasibleAE`): the jump pair is feasible with
value `8/3`, the greatest, and a feasible pair without jump has value at most `2`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard

open PotentialLower (Coord dot rate AC Cell action Potential Verified twoSlab_lower)

noncomputable section

/-! ## Two chords from the origin -/

/-- Velocity `v` up to `τ`, then `w`, from the origin. -/
def twoChord (τ : ℝ) (v w : Coord) : ℝ → Coord :=
  ActiveControls.glue τ (fun t => t • v) (fun t => τ • v + (t - τ) • w)

theorem twoChord_left {τ t : ℝ} {v w : Coord} (h : t ≤ τ) : twoChord τ v w t = t • v :=
  ActiveControls.glue_left h

theorem twoChord_right {τ t : ℝ} {v w : Coord} (h : τ ≤ t) :
    twoChord τ v w t = τ • v + (t - τ) • w := by
  rcases h.lt_or_eq with h | h
  · exact ActiveControls.glue_right h
  · subst h
    rw [twoChord_left le_rfl, sub_self, zero_smul, add_zero]

private theorem line_hasDerivAt (v : Coord) (t : ℝ) :
    HasDerivAt (fun u => (u • v).1) v.1 t ∧ HasDerivAt (fun u => (u • v).2) v.2 t :=
  ⟨hasDerivAt_mul_const v.1, hasDerivAt_mul_const v.2⟩

private theorem tail_hasDerivAt (τ : ℝ) (v w : Coord) (t : ℝ) :
    HasDerivAt (fun u => (τ • v + (u - τ) • w).1) w.1 t ∧
      HasDerivAt (fun u => (τ • v + (u - τ) • w).2) w.2 t := by
  constructor
  · change HasDerivAt (fun u => τ * v.1 + (u - τ) * w.1) w.1 t
    simpa using (((hasDerivAt_id t).sub_const τ).mul_const w.1).const_add (τ * v.1)
  · change HasDerivAt (fun u => τ * v.2 + (u - τ) * w.2) w.2 t
    simpa using (((hasDerivAt_id t).sub_const τ).mul_const w.2).const_add (τ * v.2)

theorem twoChord_rate_left {τ t : ℝ} {v w : Coord} (h : t < τ) : rate (twoChord τ v w) t = v := by
  rw [twoChord, ActiveControls.rate_glue_left h]
  exact Prod.ext (line_hasDerivAt v t).1.deriv (line_hasDerivAt v t).2.deriv

theorem twoChord_rate_right {τ t : ℝ} {v w : Coord} (h : τ < t) :
    rate (twoChord τ v w) t = w := by
  rw [twoChord, ActiveControls.rate_glue_right h]
  exact Prod.ext (tail_hasDerivAt τ v w t).1.deriv (tail_hasDerivAt τ v w t).2.deriv

private theorem lipschitz_of_const_deriv {f : ℝ → Coord} {a b c₁ c₂ : ℝ}
    (h₁ : ∀ t, HasDerivAt (fun u => (f u).1) c₁ t)
    (h₂ : ∀ t, HasDerivAt (fun u => (f u).2) c₂ t) : ActiveControls.Lipschitz f a b := by
  obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (f' := fun _ => c₁) (a := a) (b := b)
    (fun t _ => h₁ t) continuousOn_const
  obtain ⟨L, hL⟩ := CornerDominance.lipschitz_of_hasDerivAt (f' := fun _ => c₂) (a := a) (b := b)
    (fun t _ => h₂ t) continuousOn_const
  exact ⟨max K L, hK.weaken (le_max_left _ _), hL.weaken (le_max_right _ _)⟩

theorem twoChord_ac {τ a b : ℝ} {v w : Coord} (hab : a ≤ b) : AC (twoChord τ v w) a b :=
  (ActiveControls.Lipschitz.glue (lipschitz_of_const_deriv (fun t => (line_hasDerivAt v t).1)
      (fun t => (line_hasDerivAt v t).2))
    (lipschitz_of_const_deriv (fun t => (tail_hasDerivAt τ v w t).1)
      (fun t => (tail_hasDerivAt τ v w t).2))
    (by rw [sub_self, zero_smul, add_zero])).ac hab

/-- An integrand equal to `c` on the open interval integrates to `c (b - a)`. -/
theorem const_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = c * (b - a) := by
  have ae : (fun _ => c) =ᵐ[volume.restrict (Ioc a b)] f := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(volume : Measure ℝ).ae_ne b] with t hb ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 hb⟩).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((intervalIntegrable_const (c := c)).1.congr_fun_ae ae), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => c) (fun t ht => h t ht),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The action `∫₀¹ g(r')` of two chords for an integrand of the rate alone: `τ g(v) +
(1 - τ) g(w)`. -/
theorem twoChord_integral {g : Coord → ℝ} {τ : ℝ} {v w : Coord} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) :
    IntegrableOn (fun t => g (rate (twoChord τ v w) t)) (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, g (rate (twoChord τ v w) t) = τ * g v + (1 - τ) * g w := by
  obtain ⟨iL, vL⟩ := const_integral (f := fun t => g (rate (twoChord τ v w) t)) (c := g v) h₀
    fun t ht => by rw [twoChord_rate_left ht.2]
  obtain ⟨iR, vR⟩ := const_integral (f := fun t => g (rate (twoChord τ v w) t)) (c := g w) h₁
    fun t ht => by rw [twoChord_rate_right ht.1]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (iL.trans iR), ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals iL iR, vL, vR]
  ring

/-- Two chords have rates `v` then `w` almost everywhere. -/
theorem twoChord_rate_ae {τ : ℝ} {v w : Coord} {S : Set Coord} (hv : v ∈ S) (hw : w ∈ S)
    (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc a b), rate (twoChord τ v w) t ∈ S := by
  filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne τ)] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · rw [twoChord_rate_left h]
    exact hv
  · rw [twoChord_rate_right h]
    exact hw

/-! ## The unit metric as a landed cell -/

/-- One throughflow unit cell of constant amount `1/4`. -/
def unitCells : Fin 1 → Cell :=
  fun _ => ⟨ActiveControls.unitSquare 0, 1 / 4, ⟨1 / 2, 1 / 2, 0, 0⟩, ⟨0, 0, 1 / 2, 1 / 2⟩⟩

theorem unitCells_mass (i : Fin 1) (x : Coord) : (unitCells i).mass x = 1 / 4 := by
  simp only [unitCells, Cell.mass, Cell.faces, ActiveControls.unitSquare,
    Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.net]
  ring

theorem unitCells_quadratic (i : Fin 1) (v : Coord) :
    (unitCells i).quadratic v = (v.1 ^ 2 + v.2 ^ 2) / 4 := by
  simp only [unitCells, Cell.quadratic, PhaseLift.cellQuadratic, Cell.faces,
    ActiveControls.unitSquare, Navier.HangingFaceFlux.RepairContract.OldOptimum.Faces.meanSq]
  ring

theorem unitCells_tangent (i : Fin 1) (z : Coord) :
    (unitCells i).tangent z = (z.1 / 2, z.2 / 2) := by
  simp only [unitCells, Cell.tangent, Cell.twiceGram, Cell.faces, ActiveControls.unitSquare]
  ext <;> dsimp <;> ring

/-- The landed action of the cell is `G = I`. -/
theorem unitCells_action (x v : Coord) : action unitCells x v = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [action, Fin.sum_univ_one, unitCells_mass, unitCells_quadratic]
  ring

theorem verified_mono {ι : Type*} [Fintype ι] {cells : ι → Cell} {S S' R R' : Set Coord}
    {P : Potential} {z : ℝ → ι → Coord} {a b : ℝ} (V : Verified cells S R P z a b)
    (hS : S' ⊆ S) (hR : R' ⊆ R) : Verified cells S' R' P z a b :=
  ⟨V.regular, fun x hx => V.wet x (hS hx), fun t ht v hv => V.rate_test t ht v (hR hv),
    fun t ht x hx => V.state_test t ht x (hS hx)⟩

/-- The constant covector `p` with tests `2p` is verified for the unit cell on all states and
rates when the time slope is `-|p|²/4`. -/
theorem unit_verified (p : Coord) (a b : ℝ) :
    Verified unitCells univ univ (Potential.linear p (-(p.1 ^ 2 + p.2 ^ 2) / 4))
      (fun _ _ => (2 * p.1, 2 * p.2)) a b where
  regular := Potential.linear_regular _ _ _ _
  wet x _ i := by rw [unitCells_mass]; norm_num
  rate_test t _ v _ := by
    simp [Potential.linear, Potential.slope, unitCells_tangent, dot]
  state_test t _ x _ := by
    rw [Potential.linear_timePart]
    simp only [Fin.sum_univ_one, unitCells_mass, unitCells_quadratic]
    linarith

/-- The unit square. -/
def square : Set Coord := Icc 0 1 ×ˢ Icc 0 1

namespace Forced

/-- States of the first slab: the square below the guard line. -/
def prefixStates : Set Coord := {x | x ∈ square ∧ x.1 + x.2 ≤ 1}

/-- The guard segment. -/
def guard : Set Coord := {x | x ∈ square ∧ x.1 + x.2 = 1}

/-- The two chords through `(1/2, 1/2)`. -/
def route : ℝ → Coord := twoChord (1 / 4) (2, 2) (2 / 3, 2 / 3)

/-- Covector `(4, 4)` before the contact. -/
def before : Potential := Potential.linear (4, 4) (-8)

/-- Covector `(4/3, 4/3)` after the contact. -/
def after : Potential := Potential.linear (4 / 3, 4 / 3) (-8 / 9)

def beforeTest : ℝ → Fin 1 → Coord := fun _ _ => (8, 8)

def afterTest : ℝ → Fin 1 → Coord := fun _ _ => (8 / 3, 8 / 3)

theorem before_verified (a b : ℝ) : Verified unitCells univ univ before beforeTest a b := by
  have h := unit_verified (4, 4) a b
  norm_num at h
  exact h

theorem after_verified (a b : ℝ) : Verified unitCells univ univ after afterTest a b := by
  have h := unit_verified (4 / 3, 4 / 3) a b
  norm_num at h
  convert h using 2
  · simp only [after]
    norm_num
  · rfl

/-- Every absolutely continuous path from `(0, 0)` to `(1, 1)` on `[0, 1]` with
`x₁ + x₂ = 1` at `1/4` and integrable action costs at least `8/3` in the metric `I`. The landed
two-slab rule with covectors `(4, 4)`, `(4/3, 4/3)` and seam price `8/9`. -/
theorem lower {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0)) (finish : r 1 = (1, 1))
    (hit : (r (1 / 4)).1 + (r (1 / 4)).2 = 1)
    (finite : IntegrableOn (fun t => action unitCells (r t) (rate r t)) (Ioc 0 1)) :
    8 / 3 ≤ ∫ t in (0 : ℝ)..1, action unitCells (r t) (rate r t) := by
  have all (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Ioc a b),
      r t ∈ (univ : Set Coord) ∧ rate r t ∈ (univ : Set Coord) :=
    Eventually.of_forall fun _ => ⟨mem_univ _, mem_univ _⟩
  have h := twoSlab_lower (before_verified 0 (1 / 4)) (after_verified (1 / 4) 1) (by norm_num)
    (by norm_num) hr (all _ _) (all _ _) (contact := {x | x.1 + x.2 = 1}) hit (jump := 8 / 9)
    (fun x hx => by
      simp only [mem_setOf_eq] at hx
      simp only [before, after, Potential.eval, Potential.linear, Potential.slope, dot]
      linarith) finite
  simp only [before, after, Potential.eval, Potential.linear, Potential.slope, dot, start,
    finish] at h
  linarith

/-- The two chords are admitted: absolutely continuous, in the square, below the guard line up
to `1/4`, on the guard at `1/4`, with forward rates, and cost `8/3`. -/
theorem route_admitted :
    AC route 0 1 ∧ route 0 = (0, 0) ∧ route 1 = (1, 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, route t ∈ square) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4), route t ∈ prefixStates) ∧ route (1 / 4) ∈ guard ∧
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), rate route t ∈ quadrant) ∧
      IntegrableOn (fun t => action unitCells (route t) (rate route t)) (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, action unitCells (route t) (rate route t) = 8 / 3 := by
  obtain ⟨fin, val⟩ := twoChord_integral (g := fun v => v.1 ^ 2 + v.2 ^ 2) (τ := 1 / 4)
    (v := ((2 : ℝ), (2 : ℝ))) (w := ((2 : ℝ) / 3, (2 : ℝ) / 3)) (by norm_num) (by norm_num)
  have left (t : ℝ) (h : t ≤ 1 / 4) : route t = (2 * t, 2 * t) := by
    rw [route, twoChord_left h]
    ext <;> simp [mul_comm]
  have right (t : ℝ) (h : 1 / 4 ≤ t) : route t = (1 / 2 + 2 / 3 * (t - 1 / 4),
      1 / 2 + 2 / 3 * (t - 1 / 4)) := by
    rw [route, twoChord_right h]
    ext <;> simp <;> ring
  simp only [unitCells_action]
  refine ⟨twoChord_ac zero_le_one, by rw [left 0 (by norm_num)]; norm_num,
    by rw [right 1 (by norm_num)]; norm_num, fun t ht => ?_, fun t ht => ?_, ?_,
    twoChord_rate_ae (by norm_num [quadrant]) (by norm_num [quadrant]) _ _, fin, ?_⟩
  · rcases le_total t (1 / 4) with h | h
    · rw [left t h]
      exact ⟨⟨by linarith [ht.1], by linarith⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    · rw [right t h]
      exact ⟨⟨by linarith, by linarith [ht.2]⟩, ⟨by linarith, by linarith [ht.2]⟩⟩
  · rw [left t ht.2]
    exact ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
      by linarith [ht.2]⟩
  · rw [left _ le_rfl]
    norm_num [guard, square]
  · change ∫ t in (0 : ℝ)..1, (rate (twoChord (1 / 4) ((2 : ℝ), (2 : ℝ))
      ((2 : ℝ) / 3, (2 : ℝ) / 3)) t).1 ^ 2 + (rate (twoChord (1 / 4) ((2 : ℝ), (2 : ℝ))
      ((2 : ℝ) / 3, (2 : ℝ) / 3)) t).2 ^ 2 = 8 / 3
    rw [val]
    norm_num

/-- G7, the value: the minimum over admitted paths is `8/3`. -/
theorem minimum :
    IsLeast {c | ∃ r : ℝ → Coord, AC r 0 1 ∧ r 0 = (0, 0) ∧ r 1 = (1, 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, r t ∈ square) ∧ (∀ t ∈ Icc (0 : ℝ) (1 / 4), r t ∈ prefixStates) ∧
      r (1 / 4) ∈ guard ∧ (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), rate r t ∈ quadrant) ∧
      IntegrableOn (fun t => action unitCells (r t) (rate r t)) (Ioc 0 1) ∧
      c = ∫ t in (0 : ℝ)..1, action unitCells (r t) (rate r t)} (8 / 3) := by
  obtain ⟨ac, s, f, sq, pre, g, rates, fin, val⟩ := route_admitted
  refine ⟨⟨route, ac, s, f, sq, pre, g, rates, fin, val.symm⟩, ?_⟩
  rintro c ⟨r, hr, hs, hf, -, -, hg, -, hfin, rfl⟩
  exact lower hr hs hf hg.2 hfin

private theorem forced_value {P M : Coord}
    (hM : ∀ w ∈ quadrant, dot (P - M) (w - (M.1 / 2, M.2 / 2)) ≤ 0)
    (h₁ : 0 < M.1) (h₂ : 0 < M.2) : P = M := by
  have a := hM (0, M.2 / 2) ⟨le_rfl, by linarith⟩
  have b := hM (M.1, M.2 / 2) ⟨by linarith, by linarith⟩
  have c := hM (M.1 / 2, 0) ⟨by linarith, le_rfl⟩
  have d := hM (M.1 / 2, M.2) ⟨by linarith, by linarith⟩
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at a b c d
  ext
  · nlinarith
  · nlinarith

private theorem const_of_ae {P : ℝ → Coord} {a b : ℝ} {p : Coord} (hab : a < b) (hP : AC P a b)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), P t = p) : ∀ t ∈ Icc a b, P t = p := by
  have cont : ContinuousOn P (Icc a b) := by
    have c := hP.first.continuousOn.prodMk hP.second.continuousOn
    rwa [uIcc_of_le hab.le] at c
  have h' : P =ᵐ[volume.restrict (Icc a b)] fun _ => p := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact h
  exact fun t ht => Measure.eqOn_Icc_of_ae_eq volume hab.ne h' cont continuousOn_const ht

/-- Every costate system of the chords on the first slab is `(4, 4)` on `[0, 1/4]`, with the
velocity gradient `M = 2r'` of `G = I`. -/
theorem costate_before {f P : ℝ → Coord}
    (h : CostateSystem prefixStates quadrant route f (fun t => (2 : ℝ) • rate route t) P 0
      (1 / 4)) :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4), P t = (4, 4) := by
  refine const_of_ae (by norm_num) h.ac ?_
  filter_upwards [h.cone, ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 / 4))] with t hc ht hne
  have hr : rate route t = (2, 2) := twoChord_rate_left (lt_of_le_of_ne ht.2 hne)
  rw [hr] at hc
  refine forced_value (M := (4, 4)) (fun w hw => ?_) (by norm_num) (by norm_num)
  have := hc w hw
  norm_num at this ⊢
  exact this

/-- Every costate system of the chords on the second slab is `(4/3, 4/3)` on `[1/4, 1]`. -/
theorem costate_after {f P : ℝ → Coord}
    (h : CostateSystem square quadrant route f (fun t => (2 : ℝ) • rate route t) P (1 / 4) 1) :
    ∀ t ∈ Icc (1 / 4 : ℝ) 1, P t = (4 / 3, 4 / 3) := by
  refine const_of_ae (by norm_num) h.ac ?_
  filter_upwards [h.cone, ae_restrict_mem measurableSet_Ioc] with t hc ht
  have hr : rate route t = (2 / 3, 2 / 3) := twoChord_rate_right ht.1
  rw [hr] at hc
  refine forced_value (M := (4 / 3, 4 / 3)) (fun w hw => ?_) (by norm_num) (by norm_num)
  have := hc w hw
  norm_num at this ⊢
  exact this

/-- G7, abstract form: every pair of costate systems of the chords with `M = 2r'` jumps by
`(-8/3, -8/3)` at the contact time. -/
theorem forced_jump {f₁ f₂ P₁ P₂ : ℝ → Coord}
    (h₁ : CostateSystem prefixStates quadrant route f₁ (fun t => (2 : ℝ) • rate route t) P₁ 0
      (1 / 4))
    (h₂ : CostateSystem square quadrant route f₂ (fun t => (2 : ℝ) • rate route t) P₂ (1 / 4) 1) :
    P₂ (1 / 4) - P₁ (1 / 4) = (-8 / 3, -8 / 3) := by
  rw [costate_before h₁ _ ⟨by norm_num, le_rfl⟩, costate_after h₂ _ ⟨le_rfl, by norm_num⟩]
  ext <;> norm_num

/-- A landed certificate of the lower bound `ℓ` for the forced instance: potentials verified on
the two slabs with the natural state and rate sets, a seam price on the guard segment, and
`Q(1, (1, 1)) - P(0, (0, 0)) + jump = ℓ`. `twoSlab_lower` then bounds every path admitted on the
two slabs that meets the guard segment at `1/4`. -/
structure Certifies (P Q : Potential) (z w : ℝ → Fin 1 → Coord) (jump ℓ : ℝ) : Prop where
  pre : Verified unitCells prefixStates quadrant P z 0 (1 / 4)
  post : Verified unitCells square quadrant Q w (1 / 4) 1
  seam : ∀ x ∈ guard, jump ≤ P.eval (1 / 4) x - Q.eval (1 / 4) x
  bound : Q.eval 1 (1, 1) - P.eval 0 (0, 0) + jump = ℓ

/-- The jump certificate reaches `8/3` with covectors `(4, 4) ≠ (4/3, 4/3)` at the contact. -/
theorem certified :
    Certifies before after beforeTest afterTest (8 / 9) (8 / 3) ∧
      before.slope (1 / 4) ≠ after.slope (1 / 4) := by
  refine ⟨⟨verified_mono (before_verified _ _) (subset_univ _) (subset_univ _),
    verified_mono (after_verified _ _) (subset_univ _) (subset_univ _), fun x hx => ?_, ?_⟩, ?_⟩
  · simp only [before, after, Potential.eval, Potential.linear, Potential.slope, dot]
    linarith [hx.2]
  · simp only [before, after, Potential.eval, Potential.linear, Potential.slope, dot]
    norm_num
  · simp only [before, after, Potential.linear, Potential.slope, ne_eq, Prod.mk.injEq]
    norm_num

/-- The straight diagonal is absolutely continuous with rate `(1, 1)`. -/
private theorem diagonal :
    AC (fun t : ℝ => ((t, t) : Coord)) 0 1 ∧
      (∀ t, rate (fun t : ℝ => ((t, t) : Coord)) t = (1, 1)) := by
  have d (t : ℝ) : rate (fun t : ℝ => ((t, t) : Coord)) t = (1, 1) := by
    simp [rate]
  refine ⟨⟨?_, ?_⟩, d⟩ <;>
    exact (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval

/-- G7, landed form: a certificate whose covectors agree at the contact time bounds at most `2`,
so no such certificate reaches the minimum `8/3`. -/
theorem no_continuous {P Q : Potential} {z w : ℝ → Fin 1 → Coord} {jump ℓ : ℝ}
    (h : Certifies P Q z w jump ℓ) (cont : P.slope (1 / 4) = Q.slope (1 / 4)) : ℓ ≤ 2 := by
  have seam : ∀ x ∈ (univ : Set Coord), jump ≤ P.eval (1 / 4) x - Q.eval (1 / 4) x := by
    intro x _
    have h₀ := h.seam (1 / 2, 1 / 2) ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    have e (y : Coord) : P.eval (1 / 4) y - Q.eval (1 / 4) y =
        P.offset (1 / 4) - Q.offset (1 / 4) := by
      simp only [Potential.eval, cont]
      ring
    rw [e] at h₀ ⊢
    exact h₀
  obtain ⟨ac, d⟩ := diagonal
  have adm (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (S : Set Coord)
      (hS : ∀ t ∈ Ioc a b, ((t, t) : Coord) ∈ S) :
      ∀ᵐ t ∂volume.restrict (Ioc a b), ((t, t) : Coord) ∈ S ∧
        rate (fun t : ℝ => ((t, t) : Coord)) t ∈ quadrant := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ⟨hS t ht, by rw [d]; norm_num [quadrant]⟩
  have fin : IntegrableOn (fun t => action unitCells ((t, t) : Coord)
      (rate (fun t : ℝ => ((t, t) : Coord)) t)) (Ioc 0 1) := by
    simp only [d, unitCells_action]
    exact integrableOn_const (by simp) (by simp)
  have bound := twoSlab_lower h.pre h.post (by norm_num) (by norm_num) ac
    (adm 0 (1 / 4) le_rfl (by norm_num) _ fun t ht =>
      ⟨⟨⟨ht.1.le, by linarith [ht.2]⟩, ⟨ht.1.le, by linarith [ht.2]⟩⟩, by linarith [ht.2]⟩)
    (adm (1 / 4) 1 (by norm_num) le_rfl _ fun t ht =>
      ⟨⟨by linarith [ht.1], ht.2⟩, ⟨by linarith [ht.1], ht.2⟩⟩)
    (mem_univ _) seam fin
  simp only [d, unitCells_action] at bound
  rw [← h.bound]
  norm_num at bound
  linarith

/-! ## The forced jump in the feasible class of the dual -/

private theorem const_rate (p : Coord) (t : ℝ) : rate (fun _ : ℝ => p) t = 0 := by
  simp [rate]

private theorem const_ac (p : Coord) (a b : ℝ) : AC (fun _ : ℝ => p) a b :=
  ⟨(LipschitzWith.const p.1).lipschitzOnWith.absolutelyContinuousOnInterval,
    (LipschitzWith.const p.2).lipschitzOnWith.absolutelyContinuousOnInterval⟩

/-- `G = I` has the subgradient `(0, 2v)` everywhere. -/
private theorem unit_supports (K : Set Coord) (r : ℝ → Coord) (a b : ℝ) :
    Supports (action unitCells) K quadrant r (fun _ => 0) (fun t => (2 : ℝ) • rate r t) a b := by
  refine Eventually.of_forall fun t y _ w _ => ?_
  simp only [unitCells_action, dot, Prod.fst_zero, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  nlinarith [sq_nonneg (w.1 - (rate r t).1), sq_nonneg (w.2 - (rate r t).2)]

private theorem route_at : route (1 / 4) = (1 / 2, 1 / 2) := by
  rw [route, twoChord_left le_rfl]
  ext <;> norm_num

private theorem slab_before :
    Admissible (action unitCells) prefixStates quadrant 0 (1 / 4) (0, 0) (1 / 2, 1 / 2) route ∧
      CostateSystem prefixStates quadrant route (fun _ => 0) (fun t => (2 : ℝ) • rate route t)
        (fun _ => (4, 4)) 0 (1 / 4) := by
  obtain ⟨ac, s, -, -, pre, -, -, fin, -⟩ := route_admitted
  refine ⟨⟨by norm_num, twoChord_ac (by norm_num), s, route_at, pre,
    twoChord_rate_ae (by norm_num [quadrant]) (by norm_num [quadrant]) _ _,
    fin.mono_set (Ioc_subset_Ioc le_rfl (by norm_num))⟩, const_ac _ _ _, ?_, ?_⟩
  · refine Eventually.of_forall fun t y _ => ?_
    rw [const_rate]
    simp [dot]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (1 / 4))] with t ht hne w _
    rw [show rate route t = (2, 2) from twoChord_rate_left (lt_of_le_of_ne ht.2 hne)]
    norm_num [dot]

private theorem slab_after :
    Admissible (action unitCells) square quadrant (1 / 4) 1 (1 / 2, 1 / 2) (1, 1) route ∧
      CostateSystem square quadrant route (fun _ => 0) (fun t => (2 : ℝ) • rate route t)
        (fun _ => (4 / 3, 4 / 3)) (1 / 4) 1 := by
  obtain ⟨ac, -, f, sq, -, -, -, fin, -⟩ := route_admitted
  refine ⟨⟨by norm_num, twoChord_ac (by norm_num), route_at, f,
    fun t ht => sq t ⟨by linarith [ht.1], ht.2⟩,
    twoChord_rate_ae (by norm_num [quadrant]) (by norm_num [quadrant]) _ _,
    fin.mono_set (Ioc_subset_Ioc (by norm_num) le_rfl)⟩, const_ac _ _ _, ?_, ?_⟩
  · refine Eventually.of_forall fun t y _ => ?_
    rw [const_rate]
    simp [dot]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w _
    rw [show rate route t = (2 / 3, 2 / 3) from twoChord_rate_right ht.1]
    norm_num [dot]

/-- G7 in the feasible class of the dual (`FeasibleAE`): the constant covectors `(4, 4)` and
`(4/3, 4/3)` form an almost-everywhere feasible pair on the guard segment whose dual formula is
`8/3`, the greatest value among such pairs. -/
theorem feasible_jump :
    FeasibleAE (action unitCells) quadrant prefixStates square guard 0 (1 / 4) 1
        (fun _ => (4, 4)) (fun _ => (4 / 3, 4 / 3)) ∧
      dualValue (action unitCells) quadrant prefixStates square guard (0, 0) (1, 1) 0 (1 / 4) 1
        (fun _ => (4, 4)) (fun _ => (4 / 3, 4 / 3)) = 8 / 3 ∧
      ∀ P₁ P₂ : ℝ → Coord, FeasibleAE (action unitCells) quadrant prefixStates square guard 0
        (1 / 4) 1 P₁ P₂ →
        dualValue (action unitCells) quadrant prefixStates square guard (0, 0) (1, 1) 0 (1 / 4) 1
          P₁ P₂ ≤ 8 / 3 := by
  obtain ⟨r₁, c₁⟩ := slab_before
  obtain ⟨r₂, c₂⟩ := slab_after
  have hz : ((1 / 2, 1 / 2) : Coord) ∈ guard := by norm_num [guard, square]
  have hJ : ∀ x ∈ guard, dot ((fun _ : ℝ => ((4 / 3, 4 / 3) : Coord)) (1 / 4) -
      (fun _ : ℝ => ((4, 4) : Coord)) (1 / 4)) (x - (1 / 2, 1 / 2)) ≤ 0 := by
    intro x hx
    have := hx.2
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    nlinarith
  have costs : cost (action unitCells) route 0 (1 / 4) + cost (action unitCells) route (1 / 4) 1 =
      8 / 3 := by
    obtain ⟨-, v₁⟩ := const_integral (f := fun t => action unitCells (route t) (rate route t))
      (c := 8) (by norm_num : (0 : ℝ) ≤ 1 / 4) fun t ht => by
        rw [unitCells_action, show rate route t = (2, 2) from twoChord_rate_left ht.2]
        norm_num
    obtain ⟨-, v₂⟩ := const_integral (f := fun t => action unitCells (route t) (rate route t))
      (c := 8 / 9) (by norm_num : (1 / 4 : ℝ) ≤ 1) fun t ht => by
        rw [unitCells_action, show rate route t = (2 / 3, 2 / 3) from twoChord_rate_right ht.1]
        norm_num
    unfold cost
    rw [v₁, v₂]
    norm_num
  have eq := dual_eq_cost (by norm_num) (by norm_num) r₁ (unit_supports _ _ _ _) c₁ r₂
    (unit_supports _ _ _ _) c₂ hz hJ
  refine ⟨certified_feasible (by norm_num) (by norm_num) r₁ (unit_supports _ _ _ _) c₁ r₂
    (unit_supports _ _ _ _) c₂ hz hJ, eq.trans costs, fun P₁ P₂ h => ?_⟩
  exact (h.le_cost r₁ r₂ hz).trans_eq costs

/-- G7 in the feasible class of the dual: every `FeasibleAE` pair on the guard segment with
`P₁(1/4) = P₂(1/4)` has dual formula at most `2`, below the minimum `8/3`. -/
theorem no_continuous_feasible {P₁ P₂ : ℝ → Coord}
    (h : FeasibleAE (action unitCells) quadrant prefixStates square guard 0 (1 / 4) 1 P₁ P₂)
    (cont : P₁ (1 / 4) = P₂ (1 / 4)) :
    dualValue (action unitCells) quadrant prefixStates square guard (0, 0) (1, 1) 0 (1 / 4) 1
      P₁ P₂ ≤ 2 := by
  obtain ⟨ac, d⟩ := diagonal
  have rates (a b : ℝ) : ∀ᵐ s ∂volume.restrict (Ioc a b),
      rate (fun t : ℝ => ((t, t) : Coord)) s ∈ quadrant :=
    Eventually.of_forall fun s => by rw [d]; norm_num [quadrant]
  have fin : IntegrableOn (fun t => action unitCells ((t, t) : Coord)
      (rate (fun t : ℝ => ((t, t) : Coord)) t)) (Ioc 0 1) := by
    simp only [d, unitCells_action]
    exact integrableOn_const (by simp) (by simp)
  have k := h.continuous_lower (by norm_num) (by norm_num)
    ⟨(1 / 2, 1 / 2), by norm_num [guard, square]⟩ cont ac
    (fun t ht => ⟨⟨⟨ht.1, by linarith [ht.2]⟩, ⟨ht.1, by linarith [ht.2]⟩⟩, by linarith [ht.2]⟩)
    (fun t ht => ⟨⟨by linarith [ht.1], ht.2⟩, ⟨by linarith [ht.1], ht.2⟩⟩) (rates _ _)
    (rates _ _) fin
  simp only [d, unitCells_action] at k
  unfold dualValue
  norm_num at k ⊢
  linarith

end Forced

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Guard
