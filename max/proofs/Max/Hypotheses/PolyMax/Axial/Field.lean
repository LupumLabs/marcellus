import Max.Hypotheses.PolyMax.Axial.Bound
import Max.Hypotheses.PolyMax.Axial.Orbit

/-! # The Coulomb field restricted to a line through the sites

The line direction need not be normalized. Its length enters only via a
common fixed vector factor in the field.
-/

namespace Max.Hypotheses.PolyMax.Axial

open Electrostatics Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

/-- Unit source at the origin, with the usual totalized convention. -/
def source (y : Space) := (1 / ‖y‖ ^ 3) • y

theorem source_ne_zero {u : Space} (hu : u ≠ 0) : source u ≠ 0 :=
  smul_ne_zero (one_div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))) hu

theorem source_smul (s : ℝ) (v : Space) : source (s • v) = kernel 2 s • source v := by
  rw [source, source, norm_smul, Real.norm_eq_abs, kernel_of_even (by decide : Even 2) s,
    smul_smul, smul_smul, mul_pow, div_mul_div_comm, one_div_mul_eq_div]
  simp [div_eq_mul_inv, mul_comm]

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q a : ι → ℝ} {o u : Space}

theorem field_eq_source (p : ι → Space) (q : ι → ℝ) (x : Space) :
    field p q x = ∑ i, q i • source (x - p i) := by
  apply sum_congr rfl
  intro i _
  rw [source, smul_smul, weight, dist_eq_norm, mul_one_div]

theorem field_on_line (pos : ∀ i, p i = point o u (a i)) (q : ι → ℝ) (t : ℝ) :
    field p q (point o u t) = reciprocalSum univ a q 2 t • source u := by
  rw [field_eq_source, reciprocalSum, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [pos, point, point, add_sub_add_left_eq_sub, ← sub_smul, source_smul, smul_smul]

theorem equilibrium_iff (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0) (t : ℝ) :
    Equilibrium p q (point o u t) ↔
      (∀ i, t ≠ a i) ∧ reciprocalSum univ a q 2 t = 0 := by
  rw [Equilibrium, field_on_line pos, smul_eq_zero, or_iff_left (source_ne_zero hu)]
  simp only [pos, (point_injective o hu).ne_iff]

omit [Fintype ι] in
theorem inj_sites (pos : ∀ i, p i = point o u (a i)) (hp : Function.Injective p) :
    Function.Injective a :=
  fun i j h => hp (by rw [pos, pos, h])

/-- Count all equilibria on the line, including any that are not isolated. -/
theorem card_on_line [Nonempty ι] (pos : ∀ i, p i = point o u (a i))
    (hu : u ≠ 0) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Finset ℝ) (hs : ∀ t ∈ s, Equilibrium p q (point o u t)) :
    s.card ≤ zeroBound 2 (Fintype.card ι) := by
  have eq (t) (ht : t ∈ s) := (equilibrium_iff pos hu t).mp (hs t ht)
  exact card_bound univ_nonempty (inj_sites pos hp).injOn (fun i _ => hq i) (by decide : 0 < 2)
    s (fun x hx i _ => (eq x hx).1 i) fun x hx => (eq x hx).2

theorem coords_inj (pos : ∀ i, p i = point o u (a i)) (hu : u ≠ 0)
    {s : Finset Space} (hs : (↑s : Set Space) ⊆ isolatedLocus p q) :
    Set.InjOn (coord o u) s := by
  intro x hx y hy same
  exact (isolated_on_axis hu pos (hs hx)).trans
    ((congrArg (point o u) same).trans (isolated_on_axis hu pos (hs hy)).symm)

/-- The same count applies to every finite sample of isolated equilibria. -/
theorem card_isolated [Nonempty ι] (line : Collinear ℝ (Set.range p))
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Finset Space) (hs : (↑s : Set Space) ⊆ isolatedLocus p q) :
    s.card ≤ zeroBound 2 (Fintype.card ι) := by
  classical
  obtain ⟨o, u, hu, a, pos⟩ := parametrize line
  rw [← card_image_of_injOn (coords_inj pos hu hs)]
  refine card_on_line pos hu hp hq _ fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  rw [← isolated_on_axis hu pos (hs hx)]
  exact (hs hx).1

end
end Max.Hypotheses.PolyMax.Axial
