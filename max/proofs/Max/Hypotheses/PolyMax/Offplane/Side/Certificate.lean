import Max.Hypotheses.PolyMax.Offplane.Side.Unit
import Max.Hypotheses.PolyMax.Offplane.Side.Wall
import Max.Hypotheses.PolyMax.Offplane.Side.Source

/-! # Support and curvature for a single wall source

Projecting the field of a source on the wall gives the two balancing coefficients.
The same three signed atoms determine the defect and the whole planar Hessian.
The graph form tests every direction modulo constants, by a Gram system.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The three numbers of a direction ξ at a point x: the inner product of x - p k with ξ over
the squared distance from x to site k, the same for site l, and 0. -/
def tilt (p : Fin n → Space) (k l : Fin n) (x ξ : Space) : Fin 3 → ℝ :=
  ![⟪x - p k, ξ⟫ / dist x (p k) ^ 2, ⟪x - p l, ξ⟫ / dist x (p l) ^ 2, 0]

private theorem inner_wall {x ξ : Space} (p : Fin n → Space) (k l : Fin n)
    (hξ : ⟪v, ξ⟫ = 0) (σ : ℝ × ℝ) :
    ⟪x - wall p k l v σ, ξ⟫ =
      (1 - σ.1) / 2 * ⟪x - p k, ξ⟫ + (1 + σ.1) / 2 * ⟪x - p l, ξ⟫ := by
  rw [show x - wall p k l v σ =
      ((1 - σ.1) / 2) • (x - p k) + ((1 + σ.1) / 2) • (x - p l) - σ.2 • v by
        unfold wall
        module]
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hξ, mul_zero, sub_zero]

private theorem wall_dist_pos (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (σ : ℝ × ℝ) :
    0 < dist (place p k l e z) (wall p k l v σ) := by
  apply dist_pos.mpr (ne_wall hve perp _ σ)
  rw [place_side perp]
  exact (mul_pos hz (by positivity)).ne'

/-- For distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, e nonzero and
orthogonal to v and to p l - p k, and z in the upper half-plane, the charge map at the point
of z of a unit charge at the point of the wall of coordinates σ. -/
theorem balance_wall (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ} (hz : z ∈ upperHalf)
    (σ : ℝ × ℝ) :
    balance p k l (wall p k l v σ) (place p k l e z) =
      ((1 - σ.1) / 2 * dist (place p k l e z) (p k) ^ 3 /
          dist (place p k l e z) (wall p k l v σ) ^ 3,
        (1 + σ.1) / 2 * dist (place p k l e z) (p l) ^ 3 /
          dist (place p k l e z) (wall p k l v σ) ^ 3) := by
  have vs (j : Fin n) : ⟪v, place p k l e z - p j⟫ = 0 := by
    rw [inner_sub_right, place_level level hve, level, sub_self]
  have hg := (gram_pos kl perp e0 hz).ne'
  have hd := (wall_dist_pos hve perp e0 hz σ).ne'
  rw [balance_eq]
  simp only [push, inner_wall p k l (vs k) σ, inner_wall p k l (vs l) σ,
    real_inner_self_eq_norm_sq, real_inner_comm (place p k l e z - p k) (place p k l e z - p l)]
  have hdiv {a b c d : ℝ} (h : b ≠ 0) (he : a * c = d * b) : a / b * c = d := by
    rw [div_mul_eq_mul_div, div_eq_iff h]
    exact he
  apply Prod.ext <;> dsimp only <;> apply hdiv hg <;> field_simp <;> ring

private theorem defect_formula {D rk rl lk ll a : ℝ}
    (hD : D ≠ 0) (hk : rk ≠ 0) (hl : rl ≠ 0)
    (st : lk * rk ^ 2 + ll * rl ^ 2 + a = D ^ 2) (D' rk' rl' : ℝ) :
    1 / D + (lk * rk ^ 3 / D ^ 3 * (1 / rk' - 1 / rk) +
        ll * rl ^ 3 / D ^ 3 * (1 / rl' - 1 / rl)) - 1 / D' =
      (lk * rk ^ 2 * (rk / rk') + ll * rl ^ 2 * (rl / rl') + a * 1) / D ^ 3 - 1 / D' := by
  have hd : 1 / D = D ^ 2 / D ^ 3 := by field_simp
  rw [hd, ← st]
  field_simp
  ring

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, e
nonzero and orthogonal to v and to p l - p k, z in the upper half-plane and any z', the
defect of a unit charge at the point of the wall of coordinates σ from the point of z to the
point of z' is the sum of the atoms at z times the ratios, over the cubed distance from the
point of z, minus the inverse distance from the point of z'. -/
theorem defect_wall (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (z' σ : ℝ × ℝ) :
    defect p k l (wall p k l v σ) (place p k l e z) (place p k l e z') =
      (∑ i, atoms p k l (place p k l e z) σ i *
          ratio p k l (place p k l e z) (place p k l e z') i) /
          dist (place p k l e z) (wall p k l v σ) ^ 3 -
        1 / dist (place p k l e z') (wall p k l v σ) := by
  obtain ⟨hk, hl⟩ := place_ne_marked perp e0 hz
  have st := stewart hv level hve perp z σ
  rw [Fin.sum_univ_three] at st
  rw [defect, balance_wall level kl hve perp e0 hz, Fin.sum_univ_three]
  exact defect_formula (wall_dist_pos hve perp e0 hz σ).ne' (dist_pos.mpr hk).ne'
    (dist_pos.mpr hl).ne' st _ _ _

private theorem edge_sum (x : Space) (σ : ℝ × ℝ) (K : Fin 3 → Fin 3 → ℝ) :
    (1 / 2) * ∑ i, ∑ j, edge p k l v x σ i j * K i j =
      (1 / 2) * (∑ i, ∑ j, atoms p k l x σ i * atoms p k l x σ j * K i j) /
        dist x (wall p k l v σ) ^ 5 := by
  simp only [edge, div_mul_eq_mul_div, ← Finset.sum_div]
  ring

/-- The certificate of one point of the wall. For a unit vector v, distinct sites k, l in the
plane ⟪v, ·⟫ = b of all the sites, e nonzero and orthogonal to v and to p l - p k, and z, z'
in the upper half-plane: half the sum of the edge weights at the point of z times the base
kernel at the ratios, plus half the sum of the edge weights at the point of z' times the tip
kernel at the ratios, is at most the defect of a unit charge at the point of the wall of
coordinates σ from the point of z to the point of z'. -/
theorem wall_certificate (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z z' : ℝ × ℝ}
    (hz : z ∈ upperHalf) (hz' : z' ∈ upperHalf) (σ : ℝ × ℝ) :
    1 / 2 * ∑ i, ∑ j, edge p k l v (place p k l e z) σ i j *
          baseKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) +
        1 / 2 * ∑ i, ∑ j, edge p k l v (place p k l e z') σ i j *
          tipKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) ≤
      defect p k l (wall p k l v σ) (place p k l e z) (place p k l e z') := by
  let x := place p k l e z
  let y := place p k l e z'
  let ρ := ratio p k l x y
  let c := atoms p k l x σ
  have st₁ : ∑ i, c i = dist x (wall p k l v σ) ^ 2 := stewart hv level hve perp z σ
  have st₂ : ∑ i, c i * (ρ i)⁻¹ ^ 2 = dist y (wall p k l v σ) ^ 2 := by
    rw [← stewart hv level hve perp]
    exact sum_congr rfl (fun i _ => atoms_ratio perp e0 hz z' σ i)
  have h₁ : 0 < ∑ i, c i := by
    rw [st₁]
    exact pow_pos (wall_dist_pos hve perp e0 hz σ) _
  have h₂ : 0 < ∑ i, c i * (ρ i)⁻¹ ^ 2 := by
    rw [st₂]
    exact pow_pos (wall_dist_pos hve perp e0 hz' σ) _
  have cert := source_certificate ρ c (ratio_pos perp e0 hz hz') h₁ h₂
  have factor : (∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * tipKernel (ρ i) (ρ j))) =
      ∑ i, ∑ j, atoms p k l y σ i * atoms p k l y σ j * tipKernel (ρ i) (ρ j) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have ha (u) : atoms p k l y σ u = c u * (ρ u)⁻¹ ^ 2 := (atoms_ratio perp e0 hz z' σ u).symm
    rw [ha, ha]
    ring
  rw [factor, st₁, st₂, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at cert
  rw [defect_wall hv level kl hve perp e0 hz]
  rw [edge_sum _ _ (fun i j => baseKernel (ρ i) (ρ j)),
    edge_sum _ _ (fun i j => tipKernel (ρ i) (ρ j))]
  exact cert

private theorem graph_three (c t : Fin 3 → ℝ) (D : ℝ) :
    -(3 / 2) * ∑ i, ∑ j, c i * c j / D ^ 5 * (t i - t j) ^ 2 =
      3 * ((∑ i, c i * t i) ^ 2 - (∑ i, c i) * ∑ i, c i * t i ^ 2) / D ^ 5 := by
  simp only [Fin.sum_univ_three]
  ring

private theorem curve_formula {D rk rl lk ll a : ℝ}
    (hD : D ≠ 0) (hk : rk ≠ 0) (hl : rl ≠ 0)
    (st : lk * rk ^ 2 + ll * rl ^ 2 + a = D ^ 2) (hs : lk + ll = 1) (u w N : ℝ) :
    3 * (lk * u + ll * w) ^ 2 / D ^ 5 - N / D ^ 3 -
      lk * rk ^ 3 / D ^ 3 * (3 * u ^ 2 / rk ^ 5 - N / rk ^ 3) -
      ll * rl ^ 3 / D ^ 3 * (3 * w ^ 2 / rl ^ 5 - N / rl ^ 3) =
    3 * ((lk * rk ^ 2 * (u / rk ^ 2) + ll * rl ^ 2 * (w / rl ^ 2) + a * 0) ^ 2 -
      (lk * rk ^ 2 + ll * rl ^ 2 + a) *
        (lk * rk ^ 2 * (u / rk ^ 2) ^ 2 + ll * rl ^ 2 * (w / rl ^ 2) ^ 2 + a * 0 ^ 2)) /
      D ^ 5 := by
  rw [st, show ll = 1 - lk by linarith]
  field_simp
  ring

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, e
nonzero and orthogonal to v and to p l - p k, z in the upper half-plane and a direction ξ
orthogonal to v: `curve` at the point of z along ξ of a unit charge at the point of the wall
of coordinates σ is -3/2 times the graph form of the edge weights at the three numbers of
ξ. -/
theorem wall_curve (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (σ : ℝ × ℝ) {ξ : Space} (hξ : ⟪v, ξ⟫ = 0) :
    curve p k l (wall p k l v σ) (place p k l e z) ξ =
      -(3 / 2) * ∑ i, ∑ j, edge p k l v (place p k l e z) σ i j *
        (tilt p k l (place p k l e z) ξ i - tilt p k l (place p k l e z) ξ j) ^ 2 := by
  obtain ⟨hk, hl⟩ := place_ne_marked perp e0 hz
  have st := stewart hv level hve perp z σ
  rw [Fin.sum_univ_three] at st
  rw [curve, balance_wall level kl hve perp e0 hz]
  unfold edge bend
  rw [inner_wall p k l hξ σ, graph_three]
  simp only [Fin.sum_univ_three]
  exact curve_formula (wall_dist_pos hve perp e0 hz σ).ne' (dist_pos.mpr hk).ne'
    (dist_pos.mpr hl).ne' st (by ring) _ _ _

private theorem gram_direction {A B : Space} (vA : ⟪v, A⟫ = 0) (vB : ⟪v, B⟫ = 0)
    (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) (a c : ℝ) :
    ∃ ξ : Space, ⟪v, ξ⟫ = 0 ∧ ⟪A, ξ⟫ = a ∧ ⟪B, ξ⟫ = c := by
  let Δ := ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2
  let α := (a * ‖B‖ ^ 2 - c * ⟪A, B⟫) / Δ
  let β := (c * ‖A‖ ^ 2 - a * ⟪A, B⟫) / Δ
  refine ⟨α • A + β • B, ?_, ?_, ?_⟩
  · simp [inner_add_right, real_inner_smul_right, vA, vB]
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    unfold α β
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff gram]
    ring
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm A B]
    unfold α β
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff gram]
    ring

/-- For the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero and orthogonal to
v and to p l - p k, and z in the upper half-plane: for any three reals d there is a
direction ξ orthogonal to v whose three numbers at the point of z have the differences of
d. -/
theorem tilt_surj (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ} (hz : z ∈ upperHalf)
    (d : Fin 3 → ℝ) :
    ∃ ξ : Space, ⟪v, ξ⟫ = 0 ∧ ∀ i j,
      tilt p k l (place p k l e z) ξ i - tilt p k l (place p k l e z) ξ j = d i - d j := by
  let x := place p k l e z
  have hs (j : Fin n) : ⟪v, x - p j⟫ = 0 := by
    rw [inner_sub_right, place_level level hve, level, sub_self]
  obtain ⟨ξ, hξ, ha, hc⟩ := gram_direction (hs k) (hs l) (gram_pos kl perp e0 hz).ne'
    ((d 0 - d 2) * dist x (p k) ^ 2) ((d 1 - d 2) * dist x (p l) ^ 2)
  obtain ⟨hk, hl⟩ := place_ne_marked perp e0 hz
  have ht (i : Fin 3) : tilt p k l x ξ i = d i - d 2 := by
    fin_cases i
    · change ⟪x - p k, ξ⟫ / dist x (p k) ^ 2 = d 0 - d 2
      rw [ha, mul_div_cancel_right₀ _ (pow_ne_zero _ (dist_pos.mpr hk).ne')]
    · change ⟪x - p l, ξ⟫ / dist x (p l) ^ 2 = d 1 - d 2
      rw [hc, mul_div_cancel_right₀ _ (pow_ne_zero _ (dist_pos.mpr hl).ne')]
    · exact (sub_self (d 2)).symm
  exact ⟨ξ, hξ, fun i j => by rw [ht, ht, sub_sub_sub_cancel_right]⟩

end
end Max.Hypotheses.PolyMax.Offplane.Side
