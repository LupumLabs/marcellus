import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Pairs

/-! # Vanishing mixed moments along disjoint paths -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (Lift.system p) D} {s : Finset (Fin n)}

/-- A proper subset of cyclic edges is a disjoint union of paths. -/
def edge (e : Equiv.Perm (Fin n)) (r : Fin n → ℂ) (i : Fin n) : ℂ :=
  (r (e i) / r (e (finRotate n i)) + r (e (finRotate n i)) / r (e i)) / 2

private def mean (e : Equiv.Perm (Fin n)) (r : Fin n → ℂ) (i : Fin n) :=
  ((r (e i))^2 + (r (e (finRotate n i)))^2) / 2

private theorem balanced (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    Form (Pair.numerator e s (mean e)) := by
  apply Pair.balanced
  · intro i r
    have proj (j) : AnalyticAt ℂ (fun v : Fin n → ℂ => v j) r :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticAt r
    exact (((proj _).pow 2).add ((proj _).pow 2)).div analyticAt_const two_ne_zero
  · intro i c r
    simp only [mean,Pi.smul_apply,smul_eq_mul]
    ring

/-- Reflect an endpoint. Only its incident factor changes sign. -/
theorem edge_vanish (gp : General p) (ha : a ∈ locus h) (e : Equiv.Perm (Fin n))
    (ne : s.Nonempty) (cut : s ≠ univ) :
    (∑ z ∈ h.fiber a, ∏ i ∈ s, edge e (Lift.radii z) i) = 0 := by
  have eq : (∑ z ∈ h.fiber a, ∏ k ∈ s, edge e (Lift.radii z) k) =
      trace h (evaluate (Pair.numerator e s (mean e))) a := by
    refine sum_congr rfl fun z hz => ?_
    have nz := Lift.nonzero ((h.mem).mp hz).root
    rw [evaluate,Pair.identify _ _ _ nz]
    refine prod_congr rfl fun i _ => ?_
    have := nz (e i)
    have := nz (e (finRotate n i))
    unfold edge pair mean
    field_simp
  rw [eq]
  obtain ⟨j,odd⟩ := Pair.odd e ne cut
  apply (balanced e s).vanish gp ha (switch j)
  intro r hr
  have nz (k) : Path.flip (switch j) r k ≠ 0 := by
    cases v : switch j k <;> simp [Path.flip,v,hr]
  have even : mean e (Path.flip (switch j) r) = mean e r := by
    funext i
    simp only [mean,Path.flip,mul_pow]
    split <;> split <;> simp
  rw [Pair.identify _ _ _ nz,Pair.identify _ _ _ hr,even]
  exact odd _ _

/-- The coefficients may be chosen after inspecting the full fiber. -/
theorem path_sum (gp : General p) (ha : a ∈ locus h) (e : Equiv.Perm (Fin n))
    (cut : s ≠ univ) (t : Fin n → ℂ) :
    (∑ z ∈ h.fiber a, ∏ i ∈ s, (1 + t i * edge e (Lift.radii z) i)) = (degree n : ℂ) := by
  simp_rw [prod_one_add]
  rw [sum_comm,sum_eq_single ∅]
  · simp [generic_eq gp h ha.1]
  · intro u sub ne
    have proper : u ≠ univ := by
      rintro rfl
      exact cut (Subset.antisymm (subset_univ s) (mem_powerset.mp sub))
    simp_rw [prod_mul_distrib]
    rw [← mul_sum,edge_vanish gp ha e (nonempty_iff_ne_empty.mpr ne) proper,mul_zero]
  · simp

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
