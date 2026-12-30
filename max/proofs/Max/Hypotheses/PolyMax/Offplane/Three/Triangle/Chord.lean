import Max.Hypotheses.PolyMax.Lone.Dual.Chord
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Own

/-! # The triangle of three like charges: chords

Three sites s of space, not on one line. A path γ of parameters on
[0, 1], continuous, with γ t in the region for 0 < t < 1, is a chord of
a chart when the vector of the inverse distances of its points from the
sites is O + σ t (A + t B), with σ positive and continuous and no
coordinate of O positive, or A + t B + φ t D, with φ continuous, no
coordinate of D negative and one positive. Then the inequality of
`Triangle.Edge` holds for the ends: the power of γ 0 is at most the sum
of its weights times the cubed distances of its point from the sites,
divided by the distances of the point of γ 1 (`Triangle.central`,
`Triangle.parallel`). For the centre O it is enough that the charges of
γ t, 0 < t < 1, pair with O to less than 1 (`Triangle.centred`).

These are `Dual.Chord.central` and `Dual.Chord.parallel` for the points
and the charges of the parameters. In the region a point is a local
minimum of the potential of its own charges (`Triangle.own`), the
charges are positive, so they pair with O to at most 0 and with D to a
positive number, and they are continuous on the closure of the region,
where the ends lie.

The library exhibits such a chord for no pair of parameters.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Lone Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {v : Space} {b : ℝ} {γ : ℝ → ℝ × ℝ} {A B : Fin 3 → ℝ}

/-- A continuous path on [0, 1] whose points at 0 < t < 1 are in the region stays in the
closure of the region. -/
private theorem closed (path : ContinuousOn γ (Icc 0 1))
    (inside : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ region s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t ∈ closure (region s) := by
  have h : t ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ht
  have sub : γ '' Ioo (0 : ℝ) 1 ⊆ region s := by
    rintro _ ⟨r,hr,rfl⟩
    exact inside r hr
  exact closure_mono sub (((path t ht).mono Ioo_subset_Icc_self).mem_closure_image h)

/-- The charges are continuous along such a path. -/
private theorem charges (line : ¬Collinear ℝ (Set.range s)) (path : ContinuousOn γ (Icc 0 1))
    (inside : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ region s) (i : Fin 3) :
    ContinuousOn (fun t => charge s (γ t) i) (Icc 0 1) :=
  (cont_charge (S := closure (region s)) (fun _ hx => (power_pos line hx).ne') i).comp path
    fun _ ht => closed path inside ht

/-- In the region the charges are positive. -/
private theorem charge_pos (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ region s) (i : Fin 3) : 0 < charge s x i :=
  div_pos (mul_pos (hx.1 i) (pow_pos (dist_pos.mpr (away line hx.1 i)) 3))
    (power_pos_of_pos line hx.1)

/-- Let γ be a continuous path of parameters on [0, 1] with γ t in the region for 0 < t < 1,
along which the inverse distances of the point from the sites are of the form
O + σ t (A + t B), with σ positive and continuous. If the charges of γ t, 0 < t < 1, pair
with O to less than 1, then the power of γ 0 is at most the sum of the weights of γ 0 times
the cubed distances of its point from the sites, divided by the distances of the point of
γ 1. -/
theorem centred {σ : ℝ → ℝ} {O : Fin 3 → ℝ} (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (path : ContinuousOn γ (Icc 0 1))
    (inside : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ region s)
    (scale : ContinuousOn σ (Icc 0 1)) (pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t)
    (below : ∀ t ∈ Ioo (0 : ℝ) 1, ∑ i, charge s (γ t) i * O i < 1)
    (chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      (dist (point s (γ t)) (s i))⁻¹ = O i + σ t * (A i + t * B i)) :
    power s (γ 0) ≤
      ∑ i, weights (γ 0) i * dist (point s (γ 0)) (s i) ^ 3 / dist (point s (γ 1)) (s i) := by
  have h := Dual.Chord.central (y := fun t => point s (γ t)) (q := fun t => charge s (γ t))
    (fun t ht => unit (power_pos_of_pos line (inside t ht).1).ne')
    (fun t ht => (path.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually
      (own hv level line (inside t ht)))
    (charges line path inside) scale pos below chart
  rwa [potential_charge,
    le_div_iff₀ (power_pos line (closed path inside (left_mem_Icc.mpr zero_le_one))),
    one_mul] at h

/-- Let γ be a continuous path of parameters on [0, 1] with γ t in the region for 0 < t < 1,
along which the inverse distances of the point from the sites are of the form
O + σ t (A + t B), with σ positive and continuous and no coordinate of O positive. Then the
power of γ 0 is at most the sum of the weights of γ 0 times the cubed distances of its point
from the sites, divided by the distances of the point of γ 1. -/
theorem central {σ : ℝ → ℝ} {O : Fin 3 → ℝ} (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (path : ContinuousOn γ (Icc 0 1))
    (inside : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ region s)
    (scale : ContinuousOn σ (Icc 0 1)) (pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t)
    (centre : ∀ i, O i ≤ 0)
    (chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      (dist (point s (γ t)) (s i))⁻¹ = O i + σ t * (A i + t * B i)) :
    power s (γ 0) ≤
      ∑ i, weights (γ 0) i * dist (point s (γ 0)) (s i) ^ 3 / dist (point s (γ 1)) (s i) :=
  centred hv level line path inside scale pos (fun t ht => lt_of_le_of_lt
    (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (charge_pos line (inside t ht) i).le (centre i))
    zero_lt_one) chart

/-- Let γ be a continuous path of parameters on [0, 1] with γ t in the region for 0 < t < 1,
along which the inverse distances of the point from the sites are of the form
A + t B + φ t D, with φ continuous, no coordinate of D negative and one positive. Then the
power of γ 0 is at most the sum of the weights of γ 0 times the cubed distances of its point
from the sites, divided by the distances of the point of γ 1. -/
theorem parallel {φ : ℝ → ℝ} {D : Fin 3 → ℝ} (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (path : ContinuousOn γ (Icc 0 1))
    (inside : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ region s)
    (height : ContinuousOn φ (Icc 0 1)) (direction : ∀ i, 0 ≤ D i) (some : ∃ i, 0 < D i)
    (chart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      (dist (point s (γ t)) (s i))⁻¹ = A i + t * B i + φ t * D i) :
    power s (γ 0) ≤
      ∑ i, weights (γ 0) i * dist (point s (γ 0)) (s i) ^ 3 / dist (point s (γ 1)) (s i) := by
  obtain ⟨j,hj⟩ := some
  have h := Dual.Chord.parallel (y := fun t => point s (γ t)) (q := fun t => charge s (γ t))
    (fun t ht => unit (power_pos_of_pos line (inside t ht).1).ne')
    (fun t ht => (path.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually
      (own hv level line (inside t ht)))
    (charges line path inside) height
    (fun t ht => Finset.sum_pos' (fun i _ =>
      mul_nonneg (charge_pos line (inside t ht) i).le (direction i))
      ⟨j,Finset.mem_univ j,mul_pos (charge_pos line (inside t ht) j) hj⟩) chart
  rwa [potential_charge,
    le_div_iff₀ (power_pos line (closed path inside (left_mem_Icc.mpr zero_le_one))),
    one_mul] at h

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
