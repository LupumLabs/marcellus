import Max.Hypotheses.PolyMax.Projective.Marked.Weights
import Max.Hypotheses.PolyMax.Projective.Moments.Bound

/-! # Allocating labels with a distinguished upper root -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Marked

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ} {p : ℝ[X] × ℂ}
  {y z : Fin a → ℂ} {i : Fin a}

/-- A root appearing m times may be marked in any one of m slots. -/
def copies (x : ℝ) (u : ℂ) (z : Fin a → ℂ) : ℕ :=
  ∑ i, if root x (z i) = u then 1 else 0

def contribution (t c : Fin (n+1) → ℝ) (α : ℝ) (u : ℂ) (z : Fin a → ℂ) :=
  copies (t 0) u z * cost t (adjusted t c u) α z

def atSlot (x : ℝ) (u : ℂ) (z : Fin a → ℂ) (i : Fin a) :=
  (arrangements z).filter fun y => root x (y i) = u

theorem contribution_pos (ht : StrictMono t) (nz : ∀ j, c j ≠ 0)
    (h : p ∈ contacts t c α a) (up : Upper y)
    (eq : p.1.map Complex.ofRealHom = reconstruct (t 0) y) :
    0 < contribution t c α p.2 y := by
  obtain ⟨k,hit⟩ := mark_exists h up eq
  refine Nat.mul_pos ?_ (cost_pos ht ⟨0,adjusted_nonzero nz h.2.2.2.1 0⟩
    (solution h) up eq)
  unfold copies
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k,mem_univ _,by simp [hit]⟩

private theorem equal_count (t c : Fin (n+1) → ℝ) (α : ℝ) (x : ℂ)
    (y z : Fin a → ℂ) (mem : y ∈ arrangements z) (up : Upper z) (i : Fin a)
    (hit : root (t 0) (y i) = x) :
    weightCount (offsets t) c (exponents i α) y =
      ((words y (rowOrder (offsets t)
        (weights (offsets t) (adjusted t c x) (fun _ => 2*(α-1)) z))).filter
        Function.Injective).card := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp mem
  have eq := weights_at c α (show Upper (z ∘ e) from fun i => up (e i)) hit
  rw [weights_perm] at eq
  rw [weightCount,eq]

theorem marked_allocation (t c : Fin (n+1) → ℝ) (α : ℝ) (u : ℂ) (up : Upper z) :
    a.factorial * contribution t c α u z =
      ∑ i, ∑ y ∈ atSlot (t 0) u z i, weightCount (offsets t) c (exponents i α) y := by
  let L := rowOrder (offsets t) (weights (offsets t) (adjusted t c u) (fun _ => 2*(α-1)) z)
  let f := fun y : Fin a → ℂ => ((words y L).filter Function.Injective).card
  have count (y) (hy : y ∈ arrangements z) : copies (t 0) u y = copies (t 0) u z := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp hy
    exact Equiv.sum_comp e (fun i => if root (t 0) (z i) = u then (1 : ℕ) else 0)
  unfold contribution cost
  rw [mul_left_comm,allocation_eq,mul_sum]
  calc
    _ = ∑ y ∈ arrangements z, copies (t 0) u y * f y := by
      refine sum_congr rfl fun y hy => ?_
      rw [count y hy]
    _ = ∑ i, ∑ y ∈ atSlot (t 0) u z i, f y := by
      simp only [atSlot,copies,Finset.sum_filter,sum_mul,ite_mul,one_mul,zero_mul]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun y hy => ?_
      exact (equal_count t c α u y z (mem_filter.mp hy).1 up i (mem_filter.mp hy).2).symm

end
end Max.Hypotheses.PolyMax.Projective.Moments.Marked
