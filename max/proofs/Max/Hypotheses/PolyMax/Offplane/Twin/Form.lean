import Max.Hypotheses.PolyMax.Offplane.Twin.Support

/-! # The Hessian at an equilibrium, with marked sites

Mark a set of sites and let every charge outside it be nonnegative. At
an equilibrium whose weights have nonpositive sum the Hessian of the
potential is nonnegative on the directions orthogonal to the
displacements from all marked sites (`Twin.transverse`). If the charges
outside the marked set are positive, it is positive on every such
direction but zero, provided the weights have negative sum or the
equilibrium is not coplanar with the sites (`Twin.transverse_pos`).
The proofs read `Hidden.transverse` and `Hidden.transverse_pos`, which
are for sites of any real inner product space, with the Hessian written
by `Offplane.hessian_self`.

Some nonzero direction is orthogonal to two given vectors
(`Twin.exists_perp`). So with every charge but two positive, under the
same condition on the weights, the Hessian is positive on some
direction orthogonal to the displacements from the two sites
(`Twin.twin_up`). At a point that is not a site, for charges of any
signs, a Hessian that is positive on some direction is negative on
another (`Twin.down`). These statements do not decide whether the
Hessian is negative on a plane of directions: `Twin.Peaks` has two
equilibria of that kind on one side of the plane of five sites.

At a point that is not a site, a Hessian that is negative on every
nonzero direction orthogonal to a given vector and positive on some
direction is nondegenerate (`Twin.regular`). With every charge but two
nonnegative, at an equilibrium whose weights have nonpositive sum, if
the Hessian is negative on every combination of two given vectors with
coefficients not both zero, then the potential there is positive
(`Twin.plane_pos`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin

open Electrostatics Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {S : Finset (Fin n)}

/-- With every charge outside the marked set S nonnegative, at an equilibrium whose weights
have nonpositive sum the Hessian of the potential is nonnegative on the directions
orthogonal to the displacements from all marked sites. -/
theorem transverse (pos : ∀ j ∉ S, 0 ≤ q j) (hx : x ∈ light p q) {z : Space}
    (hz : ∀ k ∈ S, ⟪x - p k, z⟫ = 0) :
    0 ≤ iteratedFDeriv ℝ 2 (potential q p) x ![z, z] := by
  have away := (mem_iff.mp hx.1).1
  rw [hessian_self away]
  simpa only [div_mul_eq_mul_div] using Hidden.transverse pos away hx.2 hz

/-- With every charge outside the marked set S positive, let x be an equilibrium whose
weights have negative sum, or zero sum with x not coplanar with the sites. The Hessian of
the potential at x is positive on every nonzero direction orthogonal to the displacements
from all marked sites. -/
theorem transverse_pos (pos : ∀ j ∉ S, 0 < q j) (hx : x ∈ light p q)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p))) {z : Space}
    (ne : z ≠ 0) (hz : ∀ k ∈ S, ⟪x - p k, z⟫ = 0) :
    0 < iteratedFDeriv ℝ 2 (potential q p) x ![z, z] := by
  have away := (mem_iff.mp hx.1).1
  have some : ∑ j, weight p q x j < 0 ∨ ∃ i, ⟪x - p i, z⟫ ≠ 0 := off.imp_right fun space => by
    by_contra! flat
    refine space (Planar.coplanar_of_level (v := ‖z‖⁻¹ • z) (b := ‖z‖⁻¹ * ⟪z, x⟫) ?_ ?_)
    · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
    · rintro _ (rfl | ⟨j,rfl⟩)
      · rw [real_inner_smul_left]
      · have h := flat j
        rw [inner_sub_left,sub_eq_zero] at h
        rw [real_inner_smul_left,real_inner_comm,← h,real_inner_comm]
  rw [hessian_self away]
  simpa only [div_mul_eq_mul_div] using Hidden.transverse_pos pos away hx.2 ne hz some

/-- Some nonzero vector is orthogonal to two given vectors. -/
theorem exists_perp (u w : Space) : ∃ z : Space, z ≠ 0 ∧ ⟪u, z⟫ = 0 ∧ ⟪w, z⟫ = 0 := by
  obtain ⟨v,hv,b,hb⟩ := Planar.normal (coplanar_triple ℝ (0 : Space) u w)
  have zero : b = 0 := by rw [← hb 0 (by simp),inner_zero_right]
  refine ⟨v,fun e => ?_,?_,?_⟩
  · rw [e,norm_zero] at hv
    exact zero_ne_one hv
  · rw [real_inner_comm,hb u (by simp),zero]
  · rw [real_inner_comm,hb w (by simp),zero]

/-- With every charge but those of sites k and l positive, let x be an equilibrium whose
weights have negative sum, or zero sum with x not coplanar with the sites. The Hessian of
the potential at x is positive on some direction, orthogonal to the displacements from
sites k and l. -/
theorem twin_up {k l : Fin n} (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (hx : x ∈ light p q)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p))) :
    ∃ z : Space, ⟪x - p k, z⟫ = 0 ∧ ⟪x - p l, z⟫ = 0 ∧
      0 < iteratedFDeriv ℝ 2 (potential q p) x ![z, z] := by
  obtain ⟨z,ne,hk,hl⟩ := exists_perp (x - p k) (x - p l)
  refine ⟨z,hk,hl,transverse_pos (S := {k, l}) (fun j hj => ?_) hx off ne fun i hi => ?_⟩
  · rw [mem_insert,mem_singleton,not_or] at hj
    exact pos j hj.1 hj.2
  · rcases mem_insert.mp hi with rfl | hi
    · exact hk
    · rw [mem_singleton.mp hi]
      exact hl

/-- At a point that is not a site, for charges of any signs, a Hessian of the potential that
is positive on some direction is negative on another. -/
theorem down (hy : ∀ j, y ≠ p j) {z : Space}
    (up : 0 < iteratedFDeriv ℝ 2 (potential q p) y ![z, z]) :
    ∃ a : Space, iteratedFDeriv ℝ 2 (potential q p) y ![a, a] < 0 := by
  by_contra! none
  have par (a c : Space) : iteratedFDeriv ℝ 2 (potential q p) y ![a + c, a + c] +
      iteratedFDeriv ℝ 2 (potential q p) y ![a - c, a - c] =
        2 * iteratedFDeriv ℝ 2 (potential q p) y ![a, a] +
          2 * iteratedFDeriv ℝ 2 (potential q p) y ![c, c] := by
    simp only [hessian_apply hy,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right]
    ring
  have hom (t : ℝ) (a : Space) : iteratedFDeriv ℝ 2 (potential q p) y ![t • a, t • a] =
      t ^ 2 * iteratedFDeriv ℝ 2 (potential q p) y ![a, a] := by
    simp only [hessian_apply hy,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  have sub (a c : Space) : iteratedFDeriv ℝ 2 (potential q p) y ![a + c, a + c] ≤
      2 * iteratedFDeriv ℝ 2 (potential q p) y ![a, a] +
        2 * iteratedFDeriv ℝ 2 (potential q p) y ![c, c] := by
    linarith [par a c,none (a - c)]
  have axis (i : Fin 3) : iteratedFDeriv ℝ 2 (potential q p) y
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i _ => none _).mp (trace hy) i (mem_univ i)
  have split : z = z 0 • EuclideanSpace.single 0 (1:ℝ) +
      (z 1 • EuclideanSpace.single 1 (1:ℝ) + z 2 • EuclideanSpace.single 2 (1:ℝ)) := by
    ext i
    fin_cases i <;> simp
  have h₁ := sub (z 0 • EuclideanSpace.single 0 (1:ℝ))
    (z 1 • EuclideanSpace.single 1 (1:ℝ) + z 2 • EuclideanSpace.single 2 (1:ℝ))
  have h₂ := sub (z 1 • EuclideanSpace.single 1 (1:ℝ)) (z 2 • EuclideanSpace.single 2 (1:ℝ))
  rw [← split,hom,axis] at h₁
  rw [hom,hom,axis,axis] at h₂
  linarith

/-- At a point that is not a site, for charges of any signs, a Hessian of the potential that
is negative on every nonzero direction orthogonal to u and positive on some direction is
nondegenerate. -/
theorem regular (hy : ∀ j, y ≠ p j) {u z : Space}
    (neg : ∀ a : Space, a ≠ 0 → ⟪u, a⟫ = 0 →
      iteratedFDeriv ℝ 2 (potential q p) y ![a, a] < 0)
    (up : 0 < iteratedFDeriv ℝ 2 (potential q p) y ![z, z]) :
    HasNondegenerateHessianAt (potential q p) y := by
  intro a ne
  by_contra! flat
  have null : fderiv ℝ (field p q) y a = 0 := by
    have h := flat (fderiv ℝ (field p q) y a)
    rwa [hessian_apply hy,neg_eq_zero,inner_self_eq_zero] at h
  have hz : ⟪u, z⟫ ≠ 0 := fun e => by
    refine (neg z (fun e0 => ?_) e).not_gt up
    rw [e0,hessian_apply hy,map_zero,inner_zero_left,neg_zero] at up
    exact lt_irrefl _ up
  have perp : ⟪u, a - (⟪u, a⟫ / ⟪u, z⟫) • z⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hz,sub_self]
  have eq : iteratedFDeriv ℝ 2 (potential q p) y
      ![a - (⟪u, a⟫ / ⟪u, z⟫) • z, a - (⟪u, a⟫ / ⟪u, z⟫) • z] =
        (⟪u, a⟫ / ⟪u, z⟫) ^ 2 * iteratedFDeriv ℝ 2 (potential q p) y ![z, z] := by
    simp only [hessian_apply hy,map_sub,map_smul,null,zero_sub,inner_neg_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,
      symmetric_fderiv_field hy q z a,inner_zero_right]
    ring
  have zero : a - (⟪u, a⟫ / ⟪u, z⟫) • z = 0 := by
    by_contra part
    have h := neg _ part perp
    rw [eq] at h
    exact h.not_ge (mul_nonneg (sq_nonneg _) up.le)
  rw [zero,hessian_apply hy,map_zero,inner_zero_left,neg_zero] at eq
  have t : ⟪u, a⟫ / ⟪u, z⟫ = 0 := by
    rcases mul_eq_zero.mp eq.symm with h | h
    · exact (pow_eq_zero_iff two_ne_zero).mp h
    · exact absurd h up.ne'
  rw [t,zero_smul,sub_zero] at zero
  exact ne zero

/-- The inner product with a vector given by its coordinates. -/
private theorem dot (u₀ u₁ u₂ : ℝ) (z : Space) :
    ⟪(!₂[u₀,u₁,u₂] : Space), z⟫ = u₀ * z 0 + u₁ * z 1 + u₂ * z 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

/-- With every charge but those of sites k and l nonnegative, let x be an equilibrium whose
weights have nonpositive sum. If the Hessian of the potential at x is negative on every
combination of two vectors a and b with coefficients not both zero, then the potential at
x is positive. -/
theorem plane_pos {k l : Fin n} (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j) (hx : x ∈ light p q)
    {a b : Space} (neg : ∀ c d : ℝ, c ≠ 0 ∨ d ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![c • a + d • b, c • a + d • b] < 0) :
    0 < potential q p x := by
  have away := (mem_iff.mp hx.1).1
  have r (j : Fin n) := dist_pos.mpr (away j)
  obtain ⟨z,ne,hk,hl⟩ := exists_perp
    !₂[⟪x - p k, a⟫,⟪x - p k, b⟫,dist x (p k) ^ 2] !₂[⟪x - p l, a⟫,⟪x - p l, b⟫,dist x (p l) ^ 2]
  rw [dot] at hk hl
  have lin (j : Fin n) : ⟪x - p j, z 0 • a + z 1 • b⟫ =
      ⟪x - p j, a⟫ * z 0 + ⟪x - p j, b⟫ * z 1 := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    ring
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ q j / dist x (p j) ^ 5 *
      (⟪x - p j, z 0 • a + z 1 • b⟫ + z 2 * dist x (p j) ^ 2) ^ 2 := by
    by_cases jk : j = k
    · rw [jk,lin,mul_comm (z 2),hk,zero_pow two_ne_zero,mul_zero]
    by_cases jl : j = l
    · rw [jl,lin,mul_comm (z 2),hl,zero_pow two_ne_zero,mul_zero]
    exact mul_nonneg (div_nonneg (pos j jk jl) (pow_pos (r j) 5).le) (sq_nonneg _)
  have cross : ∑ j, weight p q x j * ⟪x - p j, z 0 • a + z 1 • b⟫ = 0 := by
    have h := congrArg (fun y => ⟪y, z 0 • a + z 1 • b⟫) (mem_iff.mp hx.1).2
    simpa only [field,sum_inner,real_inner_smul_left,inner_zero_left] using h
  have eq : ∑ j, q j / dist x (p j) ^ 5 *
      (⟪x - p j, z 0 • a + z 1 • b⟫ + z 2 * dist x (p j) ^ 2) ^ 2 =
        ∑ j, q j / dist x (p j) ^ 5 * ⟪x - p j, z 0 • a + z 1 • b⟫ ^ 2 +
          z 2 ^ 2 * potential q p x := by
    have each (j : Fin n) : q j / dist x (p j) ^ 5 *
        (⟪x - p j, z 0 • a + z 1 • b⟫ + z 2 * dist x (p j) ^ 2) ^ 2 =
          q j / dist x (p j) ^ 5 * ⟪x - p j, z 0 • a + z 1 • b⟫ ^ 2 +
            2 * z 2 * (weight p q x j * ⟪x - p j, z 0 • a + z 1 • b⟫) +
              z 2 ^ 2 * (q j / dist x (p j)) := by
      have h := (r j).ne'
      rw [weight]
      field_simp
      ring
    rw [sum_congr rfl fun j _ => each j,sum_add_distrib,sum_add_distrib,← mul_sum,cross,
      mul_zero,add_zero,← mul_sum]
    rfl
  have sum := sum_nonneg term
  rw [eq] at sum
  have form := hessian_self (q := q) away (z 0 • a + z 1 • b)
  have mass := mul_nonpos_of_nonpos_of_nonneg hx.2 (sq_nonneg ‖z 0 • a + z 1 • b‖)
  by_cases flat : z 0 ≠ 0 ∨ z 1 ≠ 0
  · have down := neg (z 0) (z 1) flat
    by_contra le
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (z 2)) (not_lt.mp le)
    linarith
  · rw [not_or,not_not,not_not] at flat
    rw [flat.1,flat.2,mul_zero,mul_zero,zero_add,zero_add] at hk
    have z₂ : z 2 = 0 := by
      rcases mul_eq_zero.mp hk with h | h
      · exact absurd h (pow_pos (r k) 2).ne'
      · exact h
    refine absurd ?_ ne
    ext i
    fin_cases i
    · exact flat.1
    · exact flat.2
    · exact z₂

end
end Max.Hypotheses.PolyMax.Offplane.Twin
