import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Diagonal

/-! # A face ride: the state normal enters the costate

The landed triangle `0 ≤ x₂ ≤ x₁ ≤ 1` and one unit cell with amount `3` and columns
`(-1, 1, 0, 0)`, `(0, 0, 1, -1)`: form `|v|²/3`, mass `3 + 2(x₂ - x₁)`, largest on the face
`x₁ = x₂`. From `(0, 0)` at time `0` to `(1, 1)` at time `1` the diagonal rides that face at unit
rates. Read off it: `z = (1, 1)/3`, constant slope `(2/9, 2/9)`, no rate normal, state normal
`μ = (4/27)(-1, 1)` (outward at the face), offset `-2t/9`. The read-off rule gives a price `2/9`,
the action of the diagonal, so the face ride is a minimizer among competitors in the triangle
with integrable action. Without the state normal there is
no read-off costate along this route: the rate normal at an interior rate is zero, so the slope
is the constant momentum, while the face-free costate equation demands slope derivative
`(4/27)(1, -1)`. The state slack is `(4/27)(x₁ - x₂)`: zero exactly on the face, so here the inner
state maximizer is the face that the route rides, unlike the face-free case.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Face

open PotentialLower (Coord dot Cell action Potential Verified rate AC)
open PotentialLower.Staged (domain)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces)

noncomputable section

def cell : Cell := ⟨ActiveControls.unitSquare 0, 3, ⟨-1, 1, 0, 0⟩, ⟨0, 0, 1, -1⟩⟩

def cells : Fin 1 → Cell := fun _ => cell

theorem mass_eq (x : Coord) : cell.mass x = 3 + 2 * (x.2 - x.1) := by
  simp only [cell, Cell.mass, Cell.faces, Faces.net, ActiveControls.unitSquare]
  ring

theorem quadratic_eq (v : Coord) : cell.quadratic v = (v.1 ^ 2 + v.2 ^ 2) / 3 := by
  simp only [cell, Cell.quadratic, PhaseLift.cellQuadratic, Faces.meanSq, Cell.faces,
    ActiveControls.unitSquare]
  ring

theorem tangent_eq (z : Coord) : cell.tangent z = (2 / 3 * z.1, 2 / 3 * z.2) := by
  simp only [cell, Cell.tangent, Cell.twiceGram, Cell.faces, ActiveControls.unitSquare,
    Prod.mk.injEq]
  constructor <;> ring

theorem gradient_eq : gradient cell = (-2, 2) := by
  simp only [gradient, cell, Faces.net, ActiveControls.unitSquare, Prod.mk.injEq]
  constructor <;> ring

theorem wet {x : Coord} (hx : x ∈ domain) (i : Fin 1) : 0 < (cells i).mass x := by
  change 0 < cell.mass x
  rw [mass_eq]
  obtain ⟨h0, h1, h2⟩ := hx
  linarith

def ride (t : ℝ) : Coord := (t, t)

def rideVelocity (_ : ℝ) : Coord := (1, 1)

/-- Constant slope `(2/9, 2/9)`, offset `-2t/9`. -/
def rideEvidence : Potential := Potential.linear (2 / 9, 2 / 9) (-2 / 9)

/-- The state normal: outward at the face `x₁ = x₂`. -/
def stateNormal (_ : ℝ) : Coord := (-4 / 27, 4 / 27)

theorem ride_test (t : ℝ) (i : Fin 1) :
    readTest cells ride rideVelocity t i = (1 / 3, 1 / 3) := by
  simp only [readTest, cells, mass_eq, ride, rideVelocity, sub_self, mul_zero, add_zero,
    Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  norm_num

theorem ride_momentum : ∀ t ∈ Icc (0 : ℝ) 1, rideEvidence.slope t =
    ∑ i, (cells i).tangent (readTest cells ride rideVelocity t i) + (fun _ => (0 : Coord)) t := by
  intro t _
  simp only [Fin.sum_univ_one, ride_test, cells, tangent_eq, rideEvidence, Potential.linear,
    Potential.slope, add_zero, Prod.mk.injEq]
  norm_num

theorem ride_costate : ∀ t ∈ Icc (0 : ℝ) 1,
    (deriv rideEvidence.first t, deriv rideEvidence.second t) = stateNormal t -
      ∑ i, (cells i).quadratic (readTest cells ride rideVelocity t i) • gradient (cells i) := by
  intro t _
  simp only [rideEvidence, Potential.linear, deriv_const, Fin.sum_univ_one, ride_test, cells,
    quadratic_eq, gradient_eq, stateNormal, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk,
    Prod.mk.injEq]
  norm_num

theorem ride_face : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ domain, dot (stateNormal t) (y - ride t) ≤ 0 := by
  rintro t _ y ⟨h0, h1, h2⟩
  simp only [stateNormal, dot, ride, Prod.fst_sub, Prod.snd_sub]
  linarith

theorem ride_tight : ∀ t ∈ Icc (0 : ℝ) 1,
    stateSlack cells rideEvidence (readTest cells ride rideVelocity) t (ride t) = 0 := by
  intro t _
  simp only [stateSlack, rideEvidence, Potential.linear_timePart, Fin.sum_univ_one, cells,
    mass_eq, ride_test, quadratic_eq, ride, sub_self]
  norm_num

theorem ride_ac : AC ride 0 1 :=
  ⟨LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval,
   LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval⟩

theorem ride_rate (t : ℝ) : rate ride t = rideVelocity t := by
  simp [rate, ride, rideVelocity]

/-- The face-ride evidence passes the landed rule on the triangle with every rate allowed. -/
theorem ride_verified :
    Verified cells domain univ rideEvidence (readTest cells ride rideVelocity) 0 1 :=
  readOff_verified (n := fun _ => 0) (Potential.linear_regular _ _ _ _) (fun _ hx => wet hx)
    ride_momentum (fun _ _ _ _ => by simp [dot]) ride_costate ride_face ride_tight

/-- The face ride costs `2/9`, and every absolutely continuous competitor in the triangle from
`(0, 0)` to `(1, 1)` with integrable action costs at least that. -/
theorem ride_minimizer :
    ∫ t in (0 : ℝ)..1, action cells (ride t) (rate ride t) = 2 / 9 ∧
    ∀ s : ℝ → Coord, AC s 0 1 → (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), s t ∈ domain) →
      IntegrableOn (fun t => action cells (s t) (rate s t)) (Ioc 0 1) →
      s 0 = (0, 0) → s 1 = (1, 1) →
      ∫ t in (0 : ℝ)..1, action cells (ride t) (rate ride t) ≤
        ∫ t in (0 : ℝ)..1, action cells (s t) (rate s t) := by
  have inside : ∀ t ∈ Icc (0 : ℝ) 1, ride t ∈ domain := fun t ht =>
    ⟨ht.1, le_rfl, ht.2⟩
  have vel : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), rate ride t = rideVelocity t :=
    .of_forall ride_rate
  refine ⟨?_, fun s hs adm fin start finish => ?_⟩
  · rw [← (readOff_exact (Potential.linear_regular _ _ _ _) (fun _ hx => wet hx) ride_momentum
      (fun _ _ => by simp [dot]) ride_tight inside zero_le_one ride_ac vel).2]
    norm_num [rideEvidence, Potential.linear, Potential.eval, Potential.slope, dot, ride]
  · exact (readOff_minimizer (Potential.linear_regular _ _ _ _) (fun _ hx => wet hx)
      ride_momentum (fun _ _ _ _ => by simp [dot]) (fun _ _ => by simp [dot]) ride_costate
      ride_face ride_tight inside zero_le_one ride_ac vel (.of_forall fun _ => mem_univ _) hs
      (adm.mono fun t ht => ⟨ht, mem_univ _⟩) fin (by rw [start]; rfl) (by rw [finish]; rfl)).2.2

/-- Without a state normal there is no read-off costate along the face ride: a rate normal in
the normal cone of the forward cone at the interior rate `(1, 1)` vanishes, and then the
face-free costate equation fails at `t = 1/2`. -/
theorem face_normal_needed :
    ¬ ∃ (P : Potential) (n : ℝ → Coord),
      (∀ t ∈ Icc (0 : ℝ) 1, P.slope t =
        ∑ i, (cells i).tangent (readTest cells ride rideVelocity t i) + n t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Coord, 0 ≤ v.1 → 0 ≤ v.2 → dot (n t) v ≤ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, dot (n t) (rideVelocity t) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (deriv P.first t, deriv P.second t) =
        -∑ i, (cells i).quadratic (readTest cells ride rideVelocity t i) • gradient (cells i)) := by
  rintro ⟨P, n, mom, polar, comp, costate⟩
  have const : ∀ t ∈ Icc (0 : ℝ) 1, P.first t = 2 / 9 := by
    intro t ht
    have h1 := polar t ht (1, 0) zero_le_one le_rfl
    have h2 := polar t ht (0, 1) le_rfl zero_le_one
    have h3 := comp t ht
    have hm := congrArg Prod.fst (mom t ht)
    simp only [dot, rideVelocity] at h1 h2 h3
    simp only [Potential.slope, Fin.sum_univ_one, ride_test, cells, tangent_eq, Prod.fst_add] at hm
    rw [hm]
    norm_num
    linarith
  have near : P.first =ᶠ[nhds (1 / 2)] fun _ => 2 / 9 :=
    Filter.mem_of_superset (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)) fun t ht => const t ht
  have h := congrArg Prod.fst (costate (1 / 2) ⟨by norm_num, by norm_num⟩)
  simp only [near.deriv_eq, deriv_const, Fin.sum_univ_one, ride_test, cells, quadratic_eq,
    gradient_eq, Prod.fst_neg, Prod.smul_fst, smul_eq_mul] at h
  norm_num at h

/-- The state slack of the face-ride evidence is `(4/27)(x₁ - x₂)`: its zero set in the
triangle, the set of maximizers of the state-test expression, is exactly the face. -/
theorem ride_slack (t : ℝ) (x : Coord) :
    stateSlack cells rideEvidence (readTest cells ride rideVelocity) t x =
      4 / 27 * (x.1 - x.2) := by
  simp only [stateSlack, rideEvidence, Potential.linear_timePart, Fin.sum_univ_one, cells,
    mass_eq, ride_test, quadratic_eq]
  ring

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Attained.Face
