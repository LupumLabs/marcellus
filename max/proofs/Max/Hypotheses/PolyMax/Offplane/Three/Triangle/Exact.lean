import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.One

/-!
# Three positive charges: exactly four or exactly two equilibria

Three positive charges q at sites p of space not on one line, with every equilibrium
nondegenerate. Say that q is over the region when q = k • `Triangle.charge p x` for a
parameter x of the region of the sites (`Triangle.region p`) and a real k > 0.

* `Offplane.three_four`: if q is over the region, there are exactly four equilibria.
* `Offplane.three_two`: if q is not over the region, there are exactly two equilibria.

Proofs. The sites lie in a plane ⟪v, x⟫ = b with v a unit vector (`Offplane.three_level`).
Call an equilibrium a minimum in the plane when the second derivative of the potential there
is positive on the nonzero vectors orthogonal to v. The number of equilibria plus 1 is 3 plus
twice the number of minima in the plane (`Offplane.like_card`). There is at most one minimum
in the plane (`Triangle.sheet_subsingleton` with `Triangle.sheet`). There is one exactly when
q is over the region: a minimum in the plane is the point of a parameter x of the region with
q a positive multiple of the charges of x (`Triangle.cover`); conversely the point of x is an
equilibrium of the charges of x (`Triangle.equilibrium`) with second derivative positive on
the plane (`Triangle.hessian_pos`), and both facts pass to positive multiples of the charges.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ} {v : Space} {b : ℝ}

/-- For three positive charges at sites not on one line, in the plane where the inner product
with the unit vector v is b: there is an equilibrium at which the second derivative of the
potential is positive on the nonzero vectors orthogonal to v if and only if the charges are a
positive multiple of the charges of a parameter of the region. -/
private theorem minimum_iff (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ i, 0 < q i) :
    {x | Equilibrium p q x ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a]}.Nonempty ↔
      ∃ x ∈ Triangle.region p, ∃ k : ℝ, 0 < k ∧ q = k • Triangle.charge p x := by
  constructor
  · rintro ⟨z,eq,hess⟩
    obtain ⟨x,hx,-,k,hk,e⟩ := Triangle.cover hv level line pos eq hess
    exact ⟨x,hx,k,hk,e⟩
  · rintro ⟨x,hx,k,hk,rfl⟩
    have eq := Triangle.equilibrium line hx.1
    refine ⟨Triangle.point p x,⟨eq.1,?_⟩,fun a ha a0 => ?_⟩
    · have f : field p (k • Triangle.charge p x) (Triangle.point p x) =
          k • field p (Triangle.charge p x) (Triangle.point p x) := by
        simp only [field,weight,Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_smul,
          Finset.smul_sum]
      rw [f,eq.2,smul_zero]
    · have fn : Kelvin.potential p (k • Triangle.charge p x) =
          k • Kelvin.potential p (Triangle.charge p x) :=
        funext fun y => Frontier.potential_smul p k (Triangle.charge p x) y
      have sm : ContDiffAt ℝ 2 (Kelvin.potential p (Triangle.charge p x))
          (Triangle.point p x) := smooth (q := Triangle.charge p x) eq.1
      rw [fn,iteratedFDeriv_const_smul_apply sm,ContinuousMultilinearMap.smul_apply,
        smul_eq_mul]
      exact mul_pos hk (Triangle.hessian_pos hv level line hx a
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha) a0)

/-- Three positive charges at sites not on one line, with every equilibrium nondegenerate:
the number of equilibria is 4 if the charges are a positive multiple of the charges of a
parameter of the region, and 2 otherwise. -/
private theorem count (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    ((∃ x ∈ Triangle.region p, ∃ k : ℝ, 0 < k ∧ q = k • Triangle.charge p x) →
      (equilibria q p).encard = 4) ∧
    ((¬∃ x ∈ Triangle.region p, ∃ k : ℝ, 0 < k ∧ q = k • Triangle.charge p x) →
      (equilibria q p).encard = 2) := by
  obtain ⟨v,hv,b,level⟩ := three_level p
  obtain ⟨fin,card⟩ := like_card hv level (by norm_num) (three_injective line) pos reg
  have sub := Triangle.sheet_subsingleton hv level line (Triangle.sheet line) pos
  have iff := minimum_iff hv level line pos
  rw [← fin.cast_ncard_eq]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := iff.mpr h
    have one : {x | Equilibrium p q x ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
        0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a]}.ncard = 1 :=
      Set.ncard_eq_one.mpr ⟨z,Set.eq_singleton_iff_unique_mem.mpr ⟨hz,fun y hy => sub hy hz⟩⟩
    rw [one] at card
    have e : (equilibria q p).ncard = 4 := by omega
    rw [e]
    rfl
  · intro h
    have zero : {x | Equilibrium p q x ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
        0 < iteratedFDeriv ℝ 2 (Kelvin.potential p q) x ![a, a]}.ncard = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp fun ne => h (iff.mp ne),Set.ncard_empty]
    rw [zero] at card
    have e : (equilibria q p).ncard = 2 := by omega
    rw [e]
    rfl

/-- Three positive charges at sites not on one line, with every equilibrium nondegenerate: if
the charges are a positive multiple of the charges of a parameter of the region, there are
exactly four equilibria. -/
theorem three_four (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (h : ∃ x ∈ Triangle.region p, ∃ k : ℝ, 0 < k ∧ q = k • Triangle.charge p x) :
    (equilibria q p).encard = 4 :=
  (count line pos reg).1 h

/-- Three positive charges at sites not on one line, with every equilibrium nondegenerate: if
the charges are a positive multiple of the charges of no parameter of the region, there are
exactly two equilibria. -/
theorem three_two (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (h : ¬∃ x ∈ Triangle.region p, ∃ k : ℝ, 0 < k ∧ q = k • Triangle.charge p x) :
    (equilibria q p).encard = 2 :=
  (count line pos reg).2 h

end

end Max.Hypotheses.PolyMax.Offplane
