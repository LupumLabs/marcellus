import Max.Hypotheses.PolyMax.Offplane.Position
import Max.Hypotheses.PolyMax.Offplane.Twin.Form

/-! # The Hessian where the potential is negative

Let every charge but those of sites k and l be nonnegative and x an
equilibrium whose weights have nonpositive sum. If the inner products
of a direction with the displacements of x from sites k and l are one
number c times the squared distances, the Hessian of the potential on
that direction is at least minus 3 c² times the potential at x
(`Count.tangent`).

So if the other charges are positive and the potential at x is
negative, the Hessian is positive on every nonzero direction orthogonal
to `Count.normal`, provided the weights have negative sum or x is not
coplanar with the sites (`Count.tangent_pos`). It is negative on some
direction not orthogonal to the normal (`Count.low_down`) and it is
nondegenerate (`Count.low_regular`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin.Count

open Electrostatics Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ} {k l : Fin n}

/-- The displacement of x from site k times the squared distance to site l, minus the
displacement from site l times the squared distance to site k. -/
def normal (p : Fin n → Space) (k l : Fin n) (x : Space) : Space :=
  dist x (p l) ^ 2 • (x - p k) - dist x (p k) ^ 2 • (x - p l)

/-- With every charge but those of sites k and l nonnegative, let x be an equilibrium whose
weights have nonpositive sum, and z a direction whose inner products with the displacements
of x from sites k and l are c times the squared distances. The Hessian of the potential at
x on z is at least minus 3 c² times the potential at x. -/
theorem tangent (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j) (hx : x ∈ light p q) {z : Space} {c : ℝ}
    (hk : ⟪x - p k, z⟫ = c * dist x (p k) ^ 2) (hl : ⟪x - p l, z⟫ = c * dist x (p l) ^ 2) :
    -(3 * c ^ 2 * potential q p x) ≤ iteratedFDeriv ℝ 2 (potential q p) x ![z, z] := by
  have away := (mem_iff.mp hx.1).1
  have r (j : Fin n) := dist_pos.mpr (away j)
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ q j / dist x (p j) ^ 5 *
      (⟪x - p j, z⟫ - c * dist x (p j) ^ 2) ^ 2 := by
    by_cases jk : j = k
    · rw [jk,hk,sub_self,zero_pow two_ne_zero,mul_zero]
    by_cases jl : j = l
    · rw [jl,hl,sub_self,zero_pow two_ne_zero,mul_zero]
    exact mul_nonneg (div_nonneg (pos j jk jl) (pow_pos (r j) 5).le) (sq_nonneg _)
  have cross : ∑ j, weight p q x j * ⟪x - p j, z⟫ = 0 := by
    have h := congrArg (fun y => ⟪y, z⟫) (mem_iff.mp hx.1).2
    simpa only [field,sum_inner,real_inner_smul_left,inner_zero_left] using h
  have eq : ∑ j, q j / dist x (p j) ^ 5 * (⟪x - p j, z⟫ - c * dist x (p j) ^ 2) ^ 2 =
      ∑ j, q j / dist x (p j) ^ 5 * ⟪x - p j, z⟫ ^ 2 + c ^ 2 * potential q p x := by
    have each (j : Fin n) : q j / dist x (p j) ^ 5 *
        (⟪x - p j, z⟫ - c * dist x (p j) ^ 2) ^ 2 =
          q j / dist x (p j) ^ 5 * ⟪x - p j, z⟫ ^ 2 -
            2 * c * (weight p q x j * ⟪x - p j, z⟫) + c ^ 2 * (q j / dist x (p j)) := by
      have h := (r j).ne'
      rw [weight]
      field_simp
      ring
    rw [sum_congr rfl fun j _ => each j,sum_add_distrib,sum_sub_distrib,← mul_sum,cross,
      mul_zero,sub_zero,← mul_sum]
    rfl
  have sum := sum_nonneg term
  rw [eq] at sum
  have mass := mul_nonpos_of_nonpos_of_nonneg hx.2 (sq_nonneg ‖z‖)
  rw [hessian_self away]
  linarith

/-- With every charge but those of sites k and l positive, let x be an equilibrium of
negative potential whose weights have negative sum, or zero sum with x not coplanar with
the sites. The Hessian of the potential at x is positive on every nonzero direction
orthogonal to the normal. -/
theorem tangent_pos (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (hx : x ∈ light p q)
    (low : potential q p x < 0)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p))) {z : Space}
    (ne : z ≠ 0) (hz : ⟪normal p k l x, z⟫ = 0) :
    0 < iteratedFDeriv ℝ 2 (potential q p) x ![z, z] := by
  have away := (mem_iff.mp hx.1).1
  have rk := (pow_pos (dist_pos.mpr (away k)) 2).ne'
  have rl := (pow_pos (dist_pos.mpr (away l)) 2).ne'
  have hk : ⟪x - p k, z⟫ = ⟪x - p k, z⟫ / dist x (p k) ^ 2 * dist x (p k) ^ 2 :=
    (div_mul_cancel₀ _ rk).symm
  have hl : ⟪x - p l, z⟫ = ⟪x - p k, z⟫ / dist x (p k) ^ 2 * dist x (p l) ^ 2 := by
    have dk := (dist_pos.mpr (away k)).ne'
    rw [normal,inner_sub_left,real_inner_smul_left,real_inner_smul_left,sub_eq_zero] at hz
    field_simp
    linarith
  by_cases zero : ⟪x - p k, z⟫ / dist x (p k) ^ 2 = 0
  · rw [zero,zero_mul] at hk hl
    refine transverse_pos (S := {k, l}) (fun j hj => ?_) hx off ne fun i hi => ?_
    · rw [mem_insert,mem_singleton,not_or] at hj
      exact pos j hj.1 hj.2
    · rcases mem_insert.mp hi with e | e
      · rw [e]
        exact hk
      · rw [mem_singleton.mp e]
        exact hl
  · have h := tangent (fun j jk jl => (pos j jk jl).le) hx hk hl
    have c := mul_pos (pow_pos (lt_of_le_of_ne (sq_nonneg _)
      (Ne.symm (pow_ne_zero 2 zero))) 1) (neg_pos.mpr low)
    nlinarith

/-- With every charge but those of sites k and l positive, let x be an equilibrium of
negative potential whose weights have negative sum, or zero sum with x not coplanar with
the sites. The Hessian of the potential at x is negative on some direction that is not
orthogonal to the normal. -/
theorem low_down (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (hx : x ∈ light p q)
    (low : potential q p x < 0)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p))) :
    ∃ a : Space, ⟪normal p k l x, a⟫ ≠ 0 ∧
      iteratedFDeriv ℝ 2 (potential q p) x ![a, a] < 0 := by
  have away := (mem_iff.mp hx.1).1
  obtain ⟨z,ne,hz,-⟩ := exists_perp (normal p k l x) (normal p k l x)
  obtain ⟨a,dn⟩ := down away (tangent_pos pos hx low off ne hz)
  refine ⟨a,fun flat => ?_,dn⟩
  have nz : a ≠ 0 := fun e => by
    rw [e,hessian_apply away,map_zero,inner_zero_left,neg_zero] at dn
    exact lt_irrefl _ dn
  exact dn.not_gt (tangent_pos pos hx low off nz flat)

/-- With every charge but those of sites k and l positive, an equilibrium of negative
potential whose weights have negative sum, or zero sum with the equilibrium not coplanar
with the sites, is nondegenerate. -/
theorem low_regular (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (hx : x ∈ light p q)
    (low : potential q p x < 0)
    (off : ∑ j, weight p q x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p))) :
    HasNondegenerateHessianAt (potential q p) x := by
  have away := (mem_iff.mp hx.1).1
  obtain ⟨a,-,dn⟩ := low_down pos hx low off (k := k) (l := l)
  have flip (c : Space) : iteratedFDeriv ℝ 2 (potential (-q) p) x ![c, c] =
      -iteratedFDeriv ℝ 2 (potential q p) x ![c, c] := by
    rw [potential_neg,iteratedFDeriv_neg,Pi.neg_apply,ContinuousMultilinearMap.neg_apply]
  have h := regular (q := -q) away (u := normal p k l x) (z := a)
    (fun c ne hc => by
      rw [flip,neg_lt_zero]
      exact tangent_pos pos hx low off ne hc)
    (by
      rw [flip,neg_pos]
      exact dn)
  intro c ne
  obtain ⟨w,hw⟩ := h c ne
  rw [potential_neg,iteratedFDeriv_neg,Pi.neg_apply,ContinuousMultilinearMap.neg_apply,
    neg_ne_zero] at hw
  exact ⟨w,hw⟩

end
end Max.Hypotheses.PolyMax.Offplane.Twin.Count
