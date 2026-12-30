import Max.Hypotheses.PolyMax.Offplane.Like
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Rigid

/-! # The triangle of three like charges: one sheet

Three sites s of space, not on one line. Each parameter x of the region
has its charges (`Triangle.charge`), of which its point is an equilibrium
with second derivative of the potential positive on the plane of the
sites. The region is one sheet (`Triangle.Sheet`) when these charges tell
the parameters apart: two parameters of the region whose charges are
positive multiples of each other are equal.

Every equilibrium of positive charges with second derivative positive on
the plane is the point of a parameter of the region, with charges a
positive multiple of the given ones (`Triangle.cover`). So if the region
is one sheet, positive charges have at most one such equilibrium
(`Triangle.sheet_subsingleton`), and three positive charges with every
equilibrium nondegenerate have at most four equilibria
(`Offplane.three_sheet`, by the count `Offplane.like_card`).

The inequality on the frontier makes the region one sheet
(`Triangle.sheet_of_edge`): it makes the sites rigid (`Triangle.rigid`),
and rigidity compares the points of two parameters under the charges of
each, which for proportional charges gives two contradictory
inequalities. One sheet is the weaker statement: it compares no
potentials, and it says nothing on charges of mixed signs.

`Triangle.sheet`, in `Triangle/One.lean`, proves `Sheet` for every three
sites not on one line.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {v : Space} {b : ℝ}

/-- The region is one sheet when two parameters of the region whose charges are positive
multiples of each other are equal. -/
def Sheet (s : Fin 3 → Space) : Prop :=
  ∀ x ∈ region s, ∀ y ∈ region s, ∀ k : ℝ, 0 < k → charge s x = k • charge s y → x = y

/-- The charges of a parameter of the region are positive. -/
private theorem charge_pos (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ region s) (i : Fin 3) : 0 < charge s x i :=
  div_pos (mul_pos (hx.1 i) (pow_pos (dist_pos.mpr (away line hx.1 i)) 3))
    (power_pos_of_pos line hx.1)

/-- Three sites not on one line, in the plane where the inner product with the unit vector v
is b, whose region is one sheet: positive charges have at most one equilibrium at which the
second derivative of the potential is positive on the nonzero vectors orthogonal to v. -/
theorem sheet_subsingleton (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, s i⟫ = b)
    (line : ¬Collinear ℝ (Set.range s)) (sheet : Sheet s) {t : Fin 3 → ℝ}
    (pos : ∀ i, 0 < t i) :
    {z | Equilibrium s t z ∧ ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]}.Subsingleton := by
  intro z hz y hy
  obtain ⟨x,hx,rfl,k,hk,e⟩ := cover hv level line pos hz.1 hz.2
  obtain ⟨x',hx',rfl,k',-,e'⟩ := cover hv level line pos hy.1 hy.2
  have ee : k' • charge s x' = k • charge s x := e'.symm.trans e
  have z0 := congrFun ee 0
  simp only [Pi.smul_apply,smul_eq_mul] at z0
  have k'pos : 0 < k' := by
    by_contra neg
    nlinarith [mul_pos hk (charge_pos line hx 0),
      mul_nonneg (neg_nonneg.mpr (not_lt.mp neg)) (charge_pos line hx' 0).le]
  have h : charge s x' = (k'⁻¹ * k) • charge s x := by
    rw [mul_smul,← ee,smul_smul,inv_mul_cancel₀ k'pos.ne',one_smul]
  rw [sheet x' hx' x hx _ (mul_pos (inv_pos.mpr k'pos) hk) h]

/-- For sites not on one line the inequality on the frontier makes the region one sheet. -/
theorem sheet_of_edge (line : ¬Collinear ℝ (Set.range s)) (edge : Edge s) : Sheet s := by
  intro x hx y hy k hk e
  by_contra ne
  obtain ⟨v,hv,b,level⟩ := three_level s
  have rig := rigid hv level line edge
  have ne' : point s x ≠ point s y := fun h => ne (point_injective line h)
  have hess (z : ℝ × ℝ) (hz : z ∈ region s) : ∀ a ∈ (ℝ ∙ v)ᗮ, a ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (Kelvin.potential s (charge s z)) (point s z) ![a, a] :=
    fun a ha a0 => hessian_pos hv level line hz a
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha) a0
  have ux := unit (s := s) (power_pos_of_pos line hx.1).ne'
  have uy := unit (s := s) (power_pos_of_pos line hy.1).ne'
  have h1 := rig (charge s x) (charge s y) (point s x) (point s y) (charge_pos line hx)
    (charge_pos line hy) (equilibrium line hx.1) (equilibrium line hy.1) (hess x hx)
    (hess y hy) ne'
  have h2 := rig (charge s y) (charge s x) (point s y) (point s x) (charge_pos line hy)
    (charge_pos line hx) (equilibrium line hy.1) (equilibrium line hx.1) (hess y hy)
    (hess x hx) (Ne.symm ne')
  have e2 : k * Kelvin.potential s (charge s y) (point s x) = 1 := by
    rw [← Frontier.potential_smul,← e,ux]
  rw [ux,e,Frontier.potential_smul,uy,mul_one] at h1
  rw [uy] at h2
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

end

end Max.Hypotheses.PolyMax.Offplane.Triangle

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Challenge

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ}

/-- Three positive charges at sites not on one line whose region is one sheet, with every
equilibrium nondegenerate, have at most four equilibria. -/
theorem three_sheet (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ i, 0 < q i)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (sheet : Triangle.Sheet p) : (equilibria q p).encard ≤ 4 := by
  obtain ⟨v,hv,b,level⟩ := three_level p
  obtain ⟨fin,card⟩ := like_card hv level (by norm_num) (three_injective line) pos reg
  have sub := Triangle.sheet_subsingleton hv level line sheet pos
  have one := (Set.ncard_le_one sub.finite).mpr fun a ha c hc => sub ha hc
  have le : (equilibria q p).ncard ≤ 4 := by omega
  rw [← fin.cast_ncard_eq]
  exact_mod_cast le

end

end Max.Hypotheses.PolyMax.Offplane
