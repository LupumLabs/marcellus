import Max.Hypotheses.PolyMax.Lone.Hidden.Flip
import Max.Hypotheses.PolyMax.Offplane.Lone.Count

/-! # The exact count off the plane for one negative charge

Sites of space lie in a plane ⟪v, x⟫ = b, with v a unit vector, and not
on one line. One charge is negative and every other charge positive.

The mirror image `Hidden.flip` in the plane keeps the equilibria
(`Offplane.flip_mem`). An equilibrium is not coplanar with the sites
exactly when it is off the plane (`Offplane.outside_iff`).

Let the charges have positive sum and no other site be at the place of
the negative charge. By `Hidden.plane_nonempty` some equilibrium has
weights of nonpositive sum. If one of these lies in the plane, it is
the only one and no equilibrium is off the plane. Otherwise there are
two, mirror images of each other, and they are all the equilibria off
the plane (`Offplane.lone_exact`). So the equilibria off the plane
number none or two (`Offplane.lone_outside_exact`), and two exactly
when no equilibrium in the plane has weights of nonpositive sum
(`Offplane.lone_outside_two_iff`).

If the charges have nonpositive sum, no equilibrium is off the plane
(`Offplane.lone_outside_empty`).
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge
open Lone.Hidden (flip flip_height flip_dist flip_ne mass_height flip_equilibrium)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ} {k : Fin n}

/-- For sites of the plane ⟪v, x⟫ = b, with v a unit vector, the mirror image of an
equilibrium is an equilibrium. -/
theorem flip_mem (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hx : x ∈ equilibria q p) :
    flip v b x ∈ equilibria q p :=
  mem_iff.mpr (flip_equilibrium hv level (mem_iff.mp hx))

/-- For sites of the plane ⟪v, x⟫ = b that are not on one line, with v a unit vector, an
equilibrium is not coplanar with the sites exactly when it is off the plane. -/
theorem outside_iff (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) :
    x ∈ outside p q ↔ x ∈ equilibria q p ∧ ⟪v, x⟫ ≠ b := by
  refine ⟨fun hx => ⟨hx.1,fun eq => hx.2 (Planar.coplanar_of_level hv (b := b) fun y hy => ?_)⟩,
    fun hx => ⟨hx.1,off_plane hv level line hx.2⟩⟩
  rcases hy with rfl | ⟨j,rfl⟩
  · exact eq
  · exact level j

/-- Let the sites lie in the plane ⟪v, x⟫ = b, with v a unit vector, and not on one line.
Let the charge of site k be negative, every other charge positive, the charges of positive
sum and no other site at the place of site k. Then one of two cases holds. Either some
equilibrium in the plane has weights of nonpositive sum, it is the only equilibrium with
such weights and no equilibrium is off the plane. Or some equilibrium x is off the plane, x
and its mirror image are the equilibria whose weights have nonpositive sum, and they are
the equilibria that are not coplanar with the sites. -/
theorem lone_exact (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j)
    (total : 0 < ∑ j, q j) (apart : ∀ j, j ≠ k → p j ≠ p k) :
    (∃ x, ⟪v, x⟫ = b ∧ Lone.light p q = {x} ∧ outside p q = ∅) ∨
      ∃ x, ⟪v, x⟫ ≠ b ∧ Lone.light p q = {x, flip v b x} ∧
        outside p q = {x, flip v b x} := by
  obtain ⟨x,hx⟩ := Lone.Hidden.plane_nonempty hv level pos neg total apart
  have lit {y : Space} (hy : y ∈ equilibria q p) (off : ⟪v, y⟫ ≠ b) : y ∈ Lone.light p q :=
    ⟨hy,((mul_eq_zero.mp (mass_height level (mem_iff.mp hy))).resolve_right
      (sub_ne_zero.mpr off)).le⟩
  by_cases on : ⟪v, x⟫ = b
  · refine Or.inl ⟨x,on,?_,?_⟩
    · exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨hx,fun y hy => Lone.light_plane hv level line pos hx on hy⟩
    · refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨eq,off⟩ := (outside_iff hv level line).mp hy
      refine off ?_
      rw [Lone.light_plane hv level line pos hx on (lit eq off)]
      exact on
  · have mem := flip_mem hv level hx.1
    have off' : ⟪v, flip v b x⟫ ≠ b := fun e => on (by
      have h := flip_height (b := b) hv x
      rw [e,sub_self] at h
      linarith)
    have same (j : Fin n) : dist x (p j) = dist (flip v b x) (p j) :=
      (flip_dist hv (level j) x).symm
    have light_eq : Lone.light p q = {x, flip v b x} := by
      refine Set.Subset.antisymm (fun y hy => ?_) ?_
      · exact Lone.mirror line (flip_ne hv on) same (Lone.light_dist line pos hx hy)
      · rintro y (rfl | rfl)
        · exact hx
        · exact lit mem off'
    refine Or.inr ⟨x,on,light_eq,Set.Subset.antisymm (fun y hy => ?_) ?_⟩
    · obtain ⟨eq,off⟩ := (outside_iff hv level line).mp hy
      rw [← light_eq]
      exact lit eq off
    · rintro y (rfl | rfl)
      · exact (outside_iff hv level line).mpr ⟨hx.1,on⟩
      · exact (outside_iff hv level line).mpr ⟨mem,off'⟩

/-- Under the hypotheses of `lone_exact`, the equilibria that are not coplanar with the
sites number none or two. -/
theorem lone_outside_exact (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j)
    (total : 0 < ∑ j, q j) (apart : ∀ j, j ≠ k → p j ≠ p k) :
    (outside p q).encard = 0 ∨ (outside p q).encard = 2 := by
  rcases lone_exact hv level line neg pos total apart with ⟨x,-,-,none⟩ | ⟨x,off,-,two⟩
  · exact Or.inl (by rw [none,Set.encard_empty])
  · exact Or.inr (by rw [two,Set.encard_pair (flip_ne hv off)])

/-- Under the hypotheses of `lone_exact`, the equilibria that are not coplanar with the
sites number two exactly when no equilibrium in the plane has weights of nonpositive
sum. -/
theorem lone_outside_two_iff (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j)
    (total : 0 < ∑ j, q j) (apart : ∀ j, j ≠ k → p j ≠ p k) :
    (outside p q).encard = 2 ↔ ∀ x ∈ Lone.light p q, ⟪v, x⟫ ≠ b := by
  rcases lone_exact hv level line neg pos total apart with ⟨x,on,one,none⟩ | ⟨x,off,both,two⟩
  · refine ⟨fun h => ?_,fun h => absurd on (h x (by rw [one]; rfl))⟩
    rw [none,Set.encard_empty] at h
    exact absurd h (by norm_num)
  · refine ⟨fun _ y hy => ?_,fun _ => by rw [two,Set.encard_pair (flip_ne hv off)]⟩
    rw [both] at hy
    rcases hy with rfl | rfl
    · exact off
    · intro e
      have h := flip_height (b := b) hv x
      rw [e,sub_self] at h
      exact off (by linarith)

/-- Let the sites lie in the plane ⟪v, x⟫ = b, with v a unit vector, and not on one line.
With every charge but one positive and the charges of nonpositive sum, every equilibrium is
coplanar with the sites. -/
theorem lone_outside_empty (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j)
    (total : ∑ j, q j ≤ 0) : outside p q = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨eq,off⟩ := (outside_iff hv level line).mp hy
  have lit : y ∈ Lone.light p q :=
    ⟨eq,((mul_eq_zero.mp (mass_height level (mem_iff.mp eq))).resolve_right
      (sub_ne_zero.mpr off)).le⟩
  rw [Lone.light_empty line pos total] at lit
  exact lit

end
end Max.Hypotheses.PolyMax.Offplane
