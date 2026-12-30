import Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Push

/-! # From a swept point to the entire configuration

A scalar function of the source is reproduced by the sweep if its product
with the Poisson density is integrable and has the prescribed integral. This
property is linear. Apply it to the potential, field and second derivative
and then sum over the unmarked sites.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The density on the coordinates σ of the wall of the sweep of the configuration: the sum
over the sites of the charge with zero at sites k and l times the density of the sweep of the
site. -/
def cloud (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e v : Space) (σ : ℝ × ℝ) : ℝ :=
  ∑ j, charges q k l 0 j * poisson p k l e v (p j) σ

/-- With every site other than k and l carrying a positive charge and lying strictly on the
side of -e of the line through sites k and l, the density of the sweep of the configuration
is nonnegative. -/
theorem cloud_nonneg (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) (σ : ℝ × ℝ) :
    0 ≤ cloud p q k l e v σ := by
  apply sum_nonneg
  intro j _
  by_cases jl : j = l
  · simp [jl, charges_right]
  by_cases jk : j = k
  · subst j
    simp [charges_left jl]
  rw [charges_other jk jl]
  exact mul_nonneg (pos j jk jl).le (poisson_nonneg (below j jk jl).le σ)

/-- The wall integral against the density at s is defined and reproduces f at s. -/
def Sweeps (p : Fin n → Space) (k l : Fin n) (e v s : Space) (f : Space → ℝ) : Prop :=
  Integrable (fun σ => poisson p k l e v s σ * f (wall p k l v σ)) ∧
    (∫ σ, poisson p k l e v s σ * f (wall p k l v σ)) = f s

section Point

variable {s x x' : Space} {f g : Space → ℝ}

private theorem Sweeps.add (hf : Sweeps p k l e v s f) (hg : Sweeps p k l e v s g) :
    Sweeps p k l e v s (fun w => f w + g w) := by
  simp only [Sweeps, mul_add, integral_add hf.1 hg.1, hf.2, hg.2, and_true]
  exact hf.1.add hg.1

private theorem Sweeps.sub (hf : Sweeps p k l e v s f) (hg : Sweeps p k l e v s g) :
    Sweeps p k l e v s (fun w => f w - g w) := by
  simp only [Sweeps, mul_sub, integral_sub hf.1 hg.1, hf.2, hg.2, and_true]
  exact hf.1.sub hg.1

private theorem Sweeps.mul (hf : Sweeps p k l e v s f) (c : ℝ) :
    Sweeps p k l e v s (fun w => f w * c) := by
  simp only [Sweeps, ← mul_assoc, integral_mul_const, hf.2, and_true]
  exact hf.1.mul_const c

private theorem Sweeps.div (hf : Sweeps p k l e v s f) (c : ℝ) :
    Sweeps p k l e v s (fun w => f w / c) := by
  simpa only [div_eq_mul_inv] using hf.mul c⁻¹

private theorem swept_balance (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) :
    Sweeps p k l e v s (fun w => (balance p k l w x).1) ∧
      Sweeps p k l e v s (fun w => (balance p k l w x).2) := by
  have hp (ξ : Space) : Sweeps p k l e v s (fun w => push w x ξ) :=
    ⟨push_integrable hv level kl hve perp e0 below above ξ,
      swept_push hv level kl hve perp e0 below above ξ⟩
  simp only [balance_eq]
  exact ⟨((((hp _).mul _).sub ((hp _).mul _)).div _).mul _,
    ((((hp _).mul _).sub ((hp _).mul _)).div _).mul _⟩

/-- Sweep the defect of an individual source. Both test points may lie outside
the plane of the sites, provided they are strictly above the wall. -/
theorem swept_unit_defect (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (above' : 0 < ⟪e, x' - p k⟫) :
    Sweeps p k l e v s (fun w => defect p k l w x x') := by
  have hn (y : Space) (hy : 0 < ⟪e, y - p k⟫) : Sweeps p k l e v s (fun w => newton w y) :=
    ⟨newton_integrable hv level kl hve perp e0 below hy, swept_newton hv level kl hve perp e0
      below hy⟩
  obtain ⟨ha, hb⟩ := swept_balance hv level kl hve perp e0 below above
  exact ((hn x above).add ((ha.mul _).add (hb.mul _))).sub (hn x' above')

/-- Sweep the balanced curvature of an individual source in any spatial direction. -/
theorem swept_unit_curve (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    Sweeps p k l e v s (fun w => curve p k l w x ξ) := by
  have hc : Sweeps p k l e v s (fun w => bend w x ξ) :=
    ⟨bend_integrable hv level kl hve perp e0 below above ξ,
      swept_bend hv level kl hve perp e0 below above ξ⟩
  obtain ⟨ha, hb⟩ := swept_balance hv level kl hve perp e0 below above
  exact (hc.sub (ha.mul _)).sub (hb.mul _)

end Point

private theorem cloud_product (ne : k ≠ l) (g : ℝ × ℝ → ℝ)
    (hg : ∀ j, j ≠ k → j ≠ l → Integrable (fun σ => poisson p k l e v (p j) σ * g σ)) :
    Integrable (fun σ => cloud p q k l e v σ * g σ) ∧
      (∫ σ, cloud p q k l e v σ * g σ) =
        ∑ j, charges q k l 0 j * ∫ σ, poisson p k l e v (p j) σ * g σ := by
  have hi (j : Fin n) :
      Integrable (fun σ => charges q k l 0 j * (poisson p k l e v (p j) σ * g σ)) := by
    by_cases jk : j = k
    · simp [jk, charges_left ne]
    by_cases jl : j = l
    · simp [jl, charges_right]
    exact (hg j jk jl).const_mul _
  simp only [cloud, sum_mul, mul_assoc]
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

private theorem cloud_sweeps (ne : k ≠ l) (f : Space → ℝ)
    (hf : ∀ j, j ≠ k → j ≠ l → Sweeps p k l e v (p j) f) :
    Integrable (fun σ => cloud p q k l e v σ * f (wall p k l v σ)) ∧
      (∫ σ, cloud p q k l e v σ * f (wall p k l v σ)) =
        ∑ j, charges q k l 0 j * f (p j) := by
  obtain ⟨hi, he⟩ := cloud_product (q := q) ne (fun σ => f (wall p k l v σ))
    (fun j jk jl => (hf j jk jl).1)
  refine ⟨hi, he.trans (sum_congr rfl fun j _ => ?_)⟩
  by_cases jk : j = k
  · simp [jk, charges_left ne]
  by_cases jl : j = l
  · simp [jl, charges_right]
  rw [(hf j jk jl).2]

private theorem place_above (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) : 0 < ⟪e, place p k l e z - p k⟫ := by
  rw [place_side perp]
  exact mul_pos hz (by positivity)

/-- The sweep of the defect. Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b,
sites k and l be distinct, e be nonzero and orthogonal to v and to p l - p k, and every other
site lie strictly on the side of -e of the line through sites k and l. For z, z' in the upper
half-plane the density of the sweep times the defect of a unit charge at the point of the
wall, from the point of z to the point of z', is integrable, and its integral is the background
potential at z, plus the product of the charge map at z with the difference of the chart at
z' and z, minus the background potential at z'. -/
theorem swept_defect (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) {z z' : ℝ × ℝ}
    (hz : z ∈ upperHalf) (hz' : z' ∈ upperHalf) :
    Integrable (fun σ => cloud p q k l e v σ *
        defect p k l (wall p k l v σ) (place p k l e z) (place p k l e z')) ∧
      ∫ σ, cloud p q k l e v σ *
          defect p k l (wall p k l v σ) (place p k l e z) (place p k l e z') =
        pot p q k l e z + dot (charge p q k l e z) (chart p k l e z' - chart p k l e z) -
          pot p q k l e z' := by
  rw [defect_sum]
  exact cloud_sweeps (index_ne kl)
    (fun w => defect p k l w (place p k l e z) (place p k l e z')) fun j jk jl =>
      swept_unit_defect hv level kl hve perp e0 (below j jk jl)
        (place_above perp e0 hz) (place_above perp e0 hz')

/-- The sweep of the second derivative. Let v be a unit vector, the sites lie in the plane
⟪v, ·⟫ = b, sites k and l be distinct, e be nonzero and orthogonal to v and to p l - p k,
and every other site lie strictly on the side of -e of the line through sites k and l. For z
in the upper half-plane and a direction ξ the density of the sweep times `curve` at the
point of z along ξ of a unit charge at the point of the wall is integrable, and its integral
is the second derivative along ξ, at the point of z, of the potential of the charges with
the opposite of the charge map of z at sites k and l. -/
theorem swept_curve (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (ξ : Space) :
    Integrable (fun σ => cloud p q k l e v σ *
        curve p k l (wall p k l v σ) (place p k l e z) ξ) ∧
      ∫ σ, cloud p q k l e v σ * curve p k l (wall p k l v σ) (place p k l e z) ξ =
        iteratedFDeriv ℝ 2 (potential (charges q k l (charge p q k l e z)) p)
          (place p k l e z) ![ξ, ξ] := by
  have above := place_above perp e0 hz
  have away (j : Fin n) : place p k l e z ≠ p j := by
    by_cases jk : j = k
    · exact jk.symm ▸ (place_ne_marked perp e0 hz).1
    by_cases jl : j = l
    · exact jl.symm ▸ (place_ne_marked perp e0 hz).2
    intro h
    rw [h] at above
    exact lt_asymm above (below j jk jl)
  rw [charge, curve_sum (index_ne kl) away]
  exact cloud_sweeps (index_ne kl) (fun w => curve p k l w (place p k l e z) ξ)
    fun j jk jl => swept_unit_curve hv level kl hve perp e0 (below j jk jl) above ξ

/-- Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct,
e be nonzero and orthogonal to v and to p l - p k, and every other site lie strictly on the
side of -e of the line through sites k and l. For z in the upper half-plane the density of
the sweep times each edge weight at the point of z is integrable over the wall. -/
theorem swept_edge (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (i j : Fin 3) :
    Integrable (fun σ => cloud p q k l e v σ * edge p k l v (place p k l e z) σ i j) := by
  obtain ⟨C, hC⟩ := edge_bound hv level kl hve perp e0 hz i j
  exact (cloud_product (q := q) (index_ne kl) (fun σ => edge p k l v (place p k l e z) σ i j)
    (fun a ak al => poisson_mul_integrable hv level kl hve perp e0 (below a ak al)
      (edge_continuous hve perp e0 hz i j) hC)).1

end
end Max.Hypotheses.PolyMax.Offplane.Side
