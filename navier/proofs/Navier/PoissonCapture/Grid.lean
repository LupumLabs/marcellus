import Navier.PoissonCapture.Stencil
import Navier.PoissonCapture.Solve

/-! The tensor basis on a finite grid. Each shift changes one coordinate,
using either a wrapped index or the adjacent cell at a reflecting end. -/

namespace Navier.PoissonCapture

open Finset
set_option autoImplicit false
noncomputable section
open scoped Classical

structure Grid (d : ℕ) where
  n : Fin d → ℕ
  h : Fin d → ℝ
  walls : Fin d → Bool
  size : ∀ i, 0 < n i
  spacing : ∀ i, 0 < h i

namespace Grid

variable {d : ℕ} (g : Grid d)

abbrev Site := (i : Fin d) → Fin (g.n i)
def origin : g.Site := fun i => ⟨0, g.size i⟩
def count : ℝ := Fintype.card g.Site

theorem count_pos : 0 < g.count := by
  have pos : 0 < Fintype.card g.Site := Fintype.card_pos_iff.mpr ⟨g.origin⟩
  unfold count
  exact_mod_cast pos

def weight (k : g.Site) (i : Fin d) := eigen (g.n i) (g.h i) (g.walls i) (k i).val
def diagonal (k : g.Site) := ∑ i, g.weight k i

theorem diagonal_zero (k : g.Site) : g.diagonal k = 0 ↔ k = g.origin := by
  have h (i : Fin d) := eigen_range (g.walls i) (k i).isLt (g.spacing i)
  unfold diagonal weight
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => (h i).1)]
  constructor
  · intro all
    exact funext fun i => Fin.ext ((h i).2.mp (all i (mem_univ i)))
  · rintro rfl i _
    exact (eigen_range (g.walls i) (g.origin i).isLt (g.spacing i)).2.mpr rfl

def component (k : g.Site) (i : Fin d) (j : ℝ) := basis (g.n i) (g.walls i) (k i).val j

def vector (k x : g.Site) := ∏ i, g.component k i (x i).val

theorem dc (x : g.Site) : g.vector g.origin x = 1 := by
  simp [vector, component, origin, constant]

theorem ac {k : g.Site} (off : k ≠ g.origin) : ∑ x, g.vector k x = 0 := by
  have nonzero : ∃ i, (k i).val ≠ 0 := by
    by_contra! all
    exact off (funext fun i => Fin.ext (all i))
  obtain ⟨i, hi⟩ := nonzero
  unfold vector
  rw [← Fintype.prod_sum (fun i (j : Fin (g.n i)) => g.component k i j.val)]
  exact prod_eq_zero (mem_univ i) (zero_sum (g.walls i) (k i).isLt hi)

def lower (x : g.Site) (i : Fin d) : Fin (g.n i) :=
  if eq : (x i).val = 0 then
    if g.walls i then x i else ⟨g.n i - 1, by have := g.size i; omega⟩
  else ⟨(x i).val - 1, by omega⟩

def upper (x : g.Site) (i : Fin d) : Fin (g.n i) :=
  if live : (x i).val + 1 < g.n i then ⟨(x i).val + 1, live⟩
  else if g.walls i then x i else g.origin i

theorem left (k x : g.Site) (i : Fin d) :
    g.component k i (g.lower x i).val = g.component k i ((x i).val - 1) := by
  unfold lower component
  split
  next z =>
    simp only [z, Nat.cast_zero, zero_sub]
    split
    next w => rw [w, z, Nat.cast_zero, (reflected (g.size i) (k i).val).1]
    next w =>
      have e := periodic (g.size i) (k i).val (-1)
      rw [add_comm, ← sub_eq_add_neg] at e
      rw [Bool.eq_false_iff.mpr w, Nat.cast_sub (g.size i), Nat.cast_one, e]
  next z => rw [Nat.cast_sub (by omega : 1 ≤ (x i).val), Nat.cast_one]

theorem right (k x : g.Site) (i : Fin d) :
    g.component k i (g.upper x i).val = g.component k i ((x i).val + 1) := by
  unfold upper component
  split
  · simp
  next edge =>
    have eq : ((x i).val : ℝ) + 1 = g.n i := by exact_mod_cast (by omega : (x i).val + 1 = g.n i)
    rw [eq]
    split
    next w =>
      have l : ((x i).val : ℝ) = g.n i - 1 := by linarith
      rw [w, l, (reflected (g.size i) (k i).val).2]
    next w =>
      have p := periodic (g.size i) (k i).val 0
      rw [zero_add] at p
      simp only [origin, Nat.cast_zero, Bool.eq_false_iff.mpr w, p]

def laplacian (u : g.Site → ℝ) (x : g.Site) : ℝ :=
  ∑ i, (1 / g.h i)^2 * (u (Function.update x i (g.lower x i)) +
    u (Function.update x i (g.upper x i)) - 2 * u x)

theorem split_axis (k x : g.Site) (i : Fin d) (j : Fin (g.n i)) :
    g.vector k (Function.update x i j) = g.component k i j.val *
      ∏ a ∈ univ.erase i, g.component k a (x a).val := by
  unfold vector
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp
  · exact prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]

theorem eigenvector (k x : g.Site) :
    g.laplacian (g.vector k) x = -(g.diagonal k) * g.vector k x := by
  rw [laplacian, diagonal, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [split_axis, split_axis, left, right, vector, ← mul_prod_erase _ _ (mem_univ i)]
  have eq := second_difference (g.n i) (g.h i) (g.walls i) (k i).val (x i).val
  unfold weight component
  rw [← mul_assoc (eigen _ _ _ _), ← eq]
  ring

end Grid
end
end Navier.PoissonCapture
