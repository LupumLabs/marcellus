import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal

/-! # The sign of the rate normal is load-bearing

A throughflow unit cell with form `|v|²` and mass `1`. Unit square, `T = 1`, `τ = 1/2`, guard
`x₁ + x₂ = 1` at `τ`, endpoints `(0, 0)` and `(1, 1)`. The staircase runs `x₁` from `0` to `1` on
the first slab and `x₂` on the second, each at constant rate `2`; each piece solves the free
Euler equation (straight, constant speed) in its moving coordinate and rests in the other. It
passes `(1, 0)` at `τ`, strictly below the guard before. The constant costate `(4, 4)` with the
rate normals `(0, 4)` and `(4, 0)` and the offset `-4t` satisfies every hypothesis of the
read-off rule except the sign of the normal, which is positive on the stopped coordinate. The
price of this evidence is `4`, the staircase action; but every allowed route costs at least `2`
and the diagonal costs `2`. The evidence fails the rate test at the allowed test rate `(0, 1)`,
which moves the stopped coordinate.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.ClampSign

open PotentialLower (Coord dot Cell action Potential Verified rate AC)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

noncomputable section

/-- A throughflow unit cell: equal west and east, equal south and north columns. -/
def cell : Cell := ⟨ActiveControls.unitSquare 0, 1, ⟨1, 1, 0, 0⟩, ⟨0, 0, 1, 1⟩⟩

def cells : Fin 1 → Cell := fun _ => cell

theorem mass_eq (x : Coord) : cell.mass x = 1 := by
  simp only [cell, Cell.mass, Cell.faces, Faces.net, ActiveControls.unitSquare]
  ring

theorem quadratic_eq (v : Coord) : cell.quadratic v = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [cell, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces,
    ActiveControls.unitSquare]
  ring

theorem tangent_eq (z : Coord) : cell.tangent z = (2 * z.1, 2 * z.2) := by
  simp only [cell, Cell.tangent, Cell.twiceGram, Cell.faces, ActiveControls.unitSquare,
    Prod.mk.injEq]
  constructor <;> ring

theorem gradient_eq : gradient cell = 0 := by
  simp only [gradient, cell, Faces.net, ActiveControls.unitSquare, Prod.mk_eq_zero]
  constructor <;> ring

theorem action_eq (x v : Coord) : action cells x v = v.1 ^ 2 + v.2 ^ 2 := by
  simp [action, cells, mass_eq, quadratic_eq]

/-- Forward rates. -/
def forward : Set Coord := {v | 0 ≤ v.1 ∧ 0 ≤ v.2}

/-! ## Routes -/

/-- The staircase: first coordinate on the first slab, second on the second. -/
def stair (t : ℝ) : Coord := (2 * min t (1 / 2), 2 * (max t (1 / 2) - 1 / 2))

def stairVelocity (t : ℝ) : Coord := if t ≤ 1 / 2 then (2, 0) else (0, 2)

/-- The rate normal of the staircase: positive on the stopped coordinate. -/
def stairNormal (t : ℝ) : Coord := if t ≤ 1 / 2 then (0, 4) else (4, 0)

/-- Constant costate `(4, 4)`, offset `-4t`. -/
def stairEvidence : Potential := Potential.linear (4, 4) (-4)

def diagonal (t : ℝ) : Coord := (t, t)

theorem stair_ac : AC stair 0 1 := by
  refine ⟨?_, ?_⟩
  · exact (LipschitzWith.id.min_const (1 / 2 : ℝ)).lipschitzOnWith
      |>.absolutelyContinuousOnInterval.const_mul 2
  · have hm := (LipschitzWith.id.max_const (1 / 2 : ℝ)).lipschitzOnWith (s := uIcc 0 1)
    exact (hm.absolutelyContinuousOnInterval.sub
      (LipschitzWith.const (1 / 2 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).const_mul 2

theorem stair_left {t : ℝ} (ht : t ≤ 1 / 2) : stair t = (2 * t, 0) := by
  simp only [stair, min_eq_left ht, max_eq_right ht, sub_self, mul_zero]

theorem stair_right {t : ℝ} (ht : 1 / 2 ≤ t) : stair t = (1, 2 * t - 1) := by
  simp only [stair, min_eq_right ht, max_eq_left ht, Prod.mk.injEq]
  constructor <;> ring

theorem rate_stair {t : ℝ} (ht : t ≠ 1 / 2) : rate stair t = stairVelocity t := by
  rcases lt_or_gt_of_ne ht with hl | hl
  · have close := (gt_mem_nhds hl).mono fun u hu => stair_left hu.le
    have h₁ : (fun u => (stair u).1) =ᶠ[nhds t] fun u => 2 * u :=
      close.mono fun _ h => congrArg Prod.fst h
    have h₂ : (fun u => (stair u).2) =ᶠ[nhds t] fun _ => 0 :=
      close.mono fun _ h => congrArg Prod.snd h
    have d := ((hasDerivAt_id' t).const_mul (2 : ℝ)).deriv
    simp only [rate, h₁.deriv_eq, h₂.deriv_eq, deriv_const, stairVelocity, if_pos hl.le]
    rw [d, mul_one]
  · have close := (lt_mem_nhds hl).mono fun u hu => stair_right hu.le
    have h₁ : (fun u => (stair u).1) =ᶠ[nhds t] fun _ => 1 :=
      close.mono fun _ h => congrArg Prod.fst h
    have h₂ : (fun u => (stair u).2) =ᶠ[nhds t] fun u => 2 * u - 1 :=
      close.mono fun _ h => congrArg Prod.snd h
    have d := (((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1).deriv
    simp only [rate, h₁.deriv_eq, h₂.deriv_eq, deriv_const, stairVelocity, if_neg (not_le.mpr hl)]
    rw [d, mul_one]

theorem stair_allowed :
    (∀ t ∈ Icc (0 : ℝ) 1, stair t ∈ Diagonal.square) ∧ stair 0 = (0, 0) ∧ stair 1 = (1, 1) ∧
      (stair (1 / 2)).1 + (stair (1 / 2)).2 = 1 ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 2), (stair t).1 + (stair t).2 < 1) ∧
      ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), rate stair t ∈ forward := by
  refine ⟨fun t ht => ?_, by norm_num [stair], by norm_num [stair], by norm_num [stair],
    fun t ht => ?_, ?_⟩
  · rcases le_total t (1 / 2) with hl | hl
    · rw [stair_left hl]
      exact ⟨⟨by linarith [ht.1], by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
    · rw [stair_right hl]
      exact ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith, by linarith [ht.2]⟩⟩
  · rw [stair_left ht.2.le]
    simp only
    linarith [ht.2]
  · filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2))] with t hn
    rw [rate_stair hn, stairVelocity]
    split_ifs <;> norm_num [forward]

theorem stair_cost :
    IntegrableOn (fun t => action cells (stair t) (rate stair t)) (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, action cells (stair t) (rate stair t) = 4 := by
  have ae : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), action cells (stair t) (rate stair t) = 4 := by
    filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2))] with t hn
    rw [rate_stair hn, action_eq, stairVelocity]
    split_ifs <;> norm_num
  refine ⟨(integrableOn_const (by simp)).congr_fun_ae (ae.mono fun _ h => h.symm), ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae ae]
  simp

theorem diagonal_cost :
    AC diagonal 0 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, diagonal t ∈ Diagonal.square) ∧
      (diagonal (1 / 2)).1 + (diagonal (1 / 2)).2 = 1 ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 2), (diagonal t).1 + (diagonal t).2 < 1) ∧
      (∀ t, rate diagonal t ∈ forward) ∧
      IntegrableOn (fun t => action cells (diagonal t) (rate diagonal t)) (Ioc 0 1) ∧
      ∫ t in (0 : ℝ)..1, action cells (diagonal t) (rate diagonal t) = 2 := by
  have hr (t : ℝ) : rate diagonal t = (1, 1) := by simp [rate, diagonal]
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨⟨hid, hid⟩, fun t ht => ⟨ht, ht⟩, by norm_num [diagonal], fun t ht => ?_,
    fun t => by rw [hr]; norm_num [forward], ?_, ?_⟩
  · simp only [diagonal]
    linarith [ht.2]
  · simp only [hr, action_eq]
    exact integrableOn_const (by simp)
  · simp [hr, action_eq]
    norm_num

/-- Every absolutely continuous route from `(0, 0)` to `(1, 1)` with integrable action costs at
least `2`, whatever its states, rates and contact. -/
theorem lower {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0)) (finish : r 1 = (1, 1))
    (finite : IntegrableOn (fun t => action cells (r t) (rate r t)) (Ioc 0 1)) :
    2 ≤ ∫ t in (0 : ℝ)..1, action cells (r t) (rate r t) := by
  have V : Verified cells univ univ (Potential.linear (2, 2) (-2)) (fun _ _ => (1, 1)) 0 1 :=
    { regular := Potential.linear_regular _ _ _ _
      wet := fun x _ i => by simp [cells, mass_eq]
      rate_test := fun t _ v _ => by
        simp [Potential.linear, Potential.slope, dot, cells, tangent_eq]
      state_test := fun t _ x _ => by
        rw [Potential.linear_timePart]
        simp [cells, mass_eq, quadratic_eq]
        norm_num }
  have h := V.lower zero_le_one hr (.of_forall fun _ => ⟨mem_univ _, mem_univ _⟩) finite
  simp only [Potential.linear, Potential.eval, Potential.slope, dot, start, finish] at h
  linarith

/-! ## The wrong-sign evidence -/

theorem stair_test (t : ℝ) (i : Fin 1) :
    readTest cells stair stairVelocity t i = stairVelocity t := by
  simp [readTest, cells, mass_eq]

/-- Every hypothesis of the read-off rule except the sign of the rate normal holds for the
staircase on `[0, 1]`, with no state normal. -/
theorem stair_readOff :
    stairEvidence.RegularOn 0 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, stairEvidence.slope t =
      ∑ i, (cells i).tangent (readTest cells stair stairVelocity t i) + stairNormal t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, dot (stairNormal t) (stairVelocity t) = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (deriv stairEvidence.first t, deriv stairEvidence.second t) =
      0 - ∑ i, (cells i).quadratic (readTest cells stair stairVelocity t i) • gradient (cells i)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, stateSlack cells stairEvidence (readTest cells stair stairVelocity) t
      (stair t) = 0) := by
  refine ⟨Potential.linear_regular _ _ _ _, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_,
    fun t _ => ?_⟩
  · simp only [Fin.sum_univ_one, stair_test, cells, tangent_eq, stairEvidence, Potential.linear,
      Potential.slope, stairVelocity, stairNormal]
    split_ifs <;> norm_num
  · simp only [stairNormal, stairVelocity, dot]
    split_ifs <;> norm_num
  · simp [stairEvidence, Potential.linear, cells, gradient_eq]
  · simp only [stateSlack, stairEvidence, Potential.linear_timePart, Fin.sum_univ_one, cells,
      mass_eq, stair_test, quadratic_eq, stairVelocity]
    split_ifs <;> norm_num

/-- The rate normal points out of the polar cone: it pairs positively with the allowed rate
`(0, 1)`, which moves the stopped coordinate. -/
theorem stair_normal_wrong : dot (stairNormal (1 / 4)) (0, 1) = 4 ∧ ((0, 1) : Coord) ∈ forward := by
  norm_num [stairNormal, dot, forward]

/-- E7. The staircase passes the read-off rule except for the normal sign; its evidence prices
`4`, its own action; every allowed route costs at least `2` and the diagonal costs `2`; and
the evidence fails the landed rule. -/
theorem clamp_sign_matters :
    stairEvidence.eval 1 (1, 1) - stairEvidence.eval 0 (0, 0) = 4 ∧
    ∫ t in (0 : ℝ)..1, action cells (stair t) (rate stair t) = 4 ∧
    ∫ t in (0 : ℝ)..1, action cells (diagonal t) (rate diagonal t) = 2 ∧
    ¬ Verified cells Diagonal.square forward stairEvidence
      (readTest cells stair stairVelocity) 0 1 := by
  refine ⟨by norm_num [stairEvidence, Potential.linear, Potential.eval, Potential.slope, dot],
    stair_cost.2, diagonal_cost.2.2.2.2.2.2, fun V => ?_⟩
  have h := V.rate_test (1 / 4) ⟨by norm_num, by norm_num⟩ (0, 1) stair_normal_wrong.2
  simp [stairEvidence, Potential.linear, Potential.slope, dot, cells, stair_test, tangent_eq,
    stairVelocity] at h
  norm_num at h

/-- The zero-gap identity holds for the staircase evidence, so the read-off rule without the
sign condition would certify `4` as a lower bound, above the minimum `2`. -/
theorem stair_price_eq_action :
    stairEvidence.eval 1 (stair 1) - stairEvidence.eval 0 (stair 0) =
      ∫ t in (0 : ℝ)..1, action cells (stair t) (rate stair t) := by
  obtain ⟨reg, mom, comp, -, tight⟩ := stair_readOff
  refine (readOff_exact (states := univ) reg (fun x _ i => by simp [cells, mass_eq]) mom comp tight
    (fun _ _ => mem_univ _) zero_le_one stair_ac ?_).2
  filter_upwards [ae_restrict_of_ae (μ := volume) ((volume : Measure ℝ).ae_ne (1 / 2))] with t hn
  exact rate_stair hn

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.ClampSign
