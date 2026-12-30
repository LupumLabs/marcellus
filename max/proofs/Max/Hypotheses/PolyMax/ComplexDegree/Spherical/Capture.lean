import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Star
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Kernel
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Capture

/-! # Capturing positive lifts without an ordering of the sites -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Lift Angular

variable {n m : ℕ} {p : Fin n → Space} {x y : Space}

/-- A star is a real minorant of the spherical weight, up to the sharp
factor for the number of tested labels. Its hub may be any site. -/
theorem star_le (off : ∀ i, x ≠ p i) (away : ∀ i, y ≠ p i)
    (s : Finset (Fin n)) (o : Fin n) :
    (∏ i ∈ s.erase o, (1 + cosine x y (p i) (p o))/2) ≤
      ((s.card:ℝ)+1) * (Spherical.kernel p s y (physical p x)).re := by
  let v i := ray x y (p i)
  have hv (i) : ‖v i‖ = 1 := ray_unit (off _) (away _)
  let w : UnitSphere := ⟨v o,mem_sphere_zero_iff_norm.mpr (hv o)⟩
  have cmp := compare_mean (s := s) (v := v) (fun i _ => hv i) w
  rw [Spherical.physical_value off,Complex.ofReal_re]
  refine le_trans (le_of_eq ?_) cmp
  rw [likelihood_apply]
  have self : (1 + ⟪v o,(w:Space)⟫)/2 = 1 := by
    change (1 + ⟪v o,v o⟫)/2 = 1
    rw [real_inner_self_eq_norm_sq,hv]
    norm_num
  rw [← prod_erase s (f := fun i => (1 + ⟪v i,(w:Space)⟫)/2) self]
  refine prod_congr rfl fun i _ => ?_
  rw [← ray_inner (off i) (off o)]

/-- The comparison constant depends on the tested set, not the ambient array. -/
def cost (d : ℕ) := regions d * (d+1)

theorem capture {u : Fin m → Space} (hp : Function.Injective p)
    (off : ∀ j i, u j ≠ p i) (s : Finset (Fin n)) (o : Fin n) :
    (m:ℝ)^2 ≤ cost s.card *
      ∑ j, ∑ k, (Spherical.kernel p s (u j) (physical p (u k))).re := by
  let r := s.erase o
  let f (i : Fin r.card) := (r.equivFin.symm i).val
  have ne (i) : p (f i) ≠ p o :=
    hp.ne (mem_erase.mp (show f i ∈ s.erase o from (r.equivFin.symm i).property)).1
  have le := capture_edges (a := p ∘ f) (b := fun _ => p o) ne
    (fun j _ => off j _) (fun j _ => off j _) univ
  have bound : regions r.card ≤ regions s.card := by
    unfold regions
    have sub : r.card ≤ s.card := card_erase_le ..
    gcongr
  rw [cost,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  refine le.trans (mul_le_mul (Nat.cast_le.mpr bound) ?_ ?_ (Nat.cast_nonneg _))
  · rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    refine le_trans (le_of_eq ?_) (star_le (off k) (off j) s o)
    rw [← r.prod_coe_sort]
    exact r.equivFin.symm.prod_comp (fun i => (1+cosine (u k) (u j) (p i.val) (p o))/2)
  exact sum_nonneg fun j _ => sum_nonneg fun k _ => prod_nonneg fun i _ =>
    div_nonneg (by linarith [(abs_le.mp (cosine_bounds (u k) (u j) ((p ∘ f) i) (p o))).1])
      (by norm_num)

theorem exists_center {u : Fin m → Space} (hp : Function.Injective p)
    (off : ∀ j i, u j ≠ p i) (s : Finset (Fin n)) (o : Fin n) (hm : 0 < m) :
    ∃ j, (m:ℝ) ≤ cost s.card * ∑ k, (Spherical.kernel p s (u j) (physical p (u k))).re := by
  by_contra! small
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have le := Spherical.capture hp off s o
  rw [mul_sum] at le
  have lt := sum_lt_sum_of_nonempty univ_nonempty fun j _ => small j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sq] at lt
  exact lt.not_ge le

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
