import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Planar
import Max.Hypotheses.PolyMax.Offplane.Pair

/-! # Counting reciprocal-distance pairs

Two light equilibria at equal distances from the marked sites have
equal distances from all sites by the two variational inequalities.
If one has negative mass, the moment equation determines the point.
Otherwise we select the positive normal half-space in the coplanar case.
This is why the off-plane pair in the census contributes only once.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Coordinates

open Electrostatics Challenge Filter Topology Offplane Scale Types Frame Retain Growth Iteration
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l j : Fin n}
variable {u w v x y : Space}

def pair (p : Fin n → Space) (k l : Fin n) (x : Space) :=
  (1 / dist x (p k),1 / dist x (p l))

theorem distances (pos : ∀ i, i ≠ k → i ≠ l → 0 < q i)
    (hx : x ∈ Lone.light p q) (hy : y ∈ Lone.light p q) (eq : pair p k l x = pair p k l y) :
    ∀ i, dist x (p i) = dist y (p i) := by
  have out : ∀ i ∉ ({k,l} : Finset (Fin n)), 0 < q i := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    exact pos i hi.1 hi.2
  have same : ∀ i ∈ ({k,l} : Finset (Fin n)), dist x (p i) = dist y (p i) := by
    simp only [pair,Prod.mk.injEq,one_div,inv_inj] at eq
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact eq.1
    exact eq.2
  have weak := fun i hi => (out i hi).le
  have lower := Twin.marked_min weak hy (mem_iff.mp hx.1).1 same
  have upper := Twin.marked_min weak hx (mem_iff.mp hy.1).1 (fun i hi => (same i hi).symm)
  exact Twin.marked_eq out hy (mem_iff.mp hx.1).1 same (le_antisymm upper lower)

theorem moment (g : Equilibrium p q x) :
    mass p q x • x = ∑ i, weight p q x i • p i := by
  apply sub_eq_zero.mp
  rw [mass,Finset.sum_smul,← Finset.sum_sub_distrib]
  simpa only [field,smul_sub] using g.2

theorem strict (pos : ∀ i, i ≠ k → i ≠ l → 0 < q i)
    (hx : x ∈ Lone.light p q) (hy : y ∈ Lone.light p q) (neg : mass p q x < 0)
    (eq : pair p k l x = pair p k l y) : x = y := by
  have weights : weight p q x = weight p q y := by
    funext i
    rw [weight,weight,distances pos hx hy eq i]
  apply smul_right_injective _ neg.ne
  change mass p q x • x = mass p q x • y
  rw [moment (mem_iff.mp hx.1),mass,weights]
  exact (moment (mem_iff.mp hy.1)).symm

theorem noncollinear (h : Layout p q u w v k l j) : ¬Collinear ℝ (Set.range p) := by
  intro line
  obtain ⟨z,all⟩ := (collinear_iff_of_mem (Set.mem_range_self k)).mp line
  obtain ⟨s,hs⟩ := all _ (Set.mem_range_self l)
  obtain ⟨t,ht⟩ := all _ (Set.mem_range_self j)
  change p l = s • z + p k at hs
  change p j = t • z + p k at ht
  have ns : s ≠ 0 := by
    intro eq
    rw [eq,zero_smul,zero_add] at hs
    exact h.kl (h.inj hs.symm)
  have orth : ⟪w,u⟫ = 0 := (real_inner_comm _ _).trans h.axes.uw
  have hz : ⟪w,z⟫ = 0 := by
    have eq := congrArg (fun y => ⟪w,y⟫) hs
    simp [h.left,h.right,inner_add_right,real_inner_smul_right,orth] at eq
    exact (eq.resolve_left ns)
  have below := h.below
  rw [ht,inner_add_right,h.left,inner_neg_right,real_inner_smul_right,hz,orth] at below
  simp at below

def Selected (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) :=
  Crest p q x ∧ (mass p q x < 0 ∨ 0 < ⟪v,x⟫)

theorem injective (h : Layout p q u w v k l j) :
    Set.InjOn (pair p k l) {x | Selected p q v x} := by
  rintro x ⟨hx,mx⟩ y ⟨hy,my⟩ eq
  rcases mx with neg | up
  · exact strict h.pos hx.1 hy.1 neg eq
  rcases my with neg | up'
  · exact (strict h.pos hy.1 hx.1 neg eq.symm).symm
  exact Offplane.eq_of_dist h.axes.third h.flat (noncollinear h)
    (by simpa using mul_pos up up') (distances h.pos hx.1 hy.1 eq)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Coordinates
