import Max.Hypotheses.PolyMax.Annulus.Pair
import Max.Hypotheses.PolyMax.Annulus.Path.Basic

/-! # Forgetting signs one coordinate at a time -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def slice (a : Fin n → ℂ) (i : Fin n) (z : ℂ) := Function.update a i (a i*z)

theorem slice_one (a : Fin n → ℂ) (i : Fin n) : slice a i 1 = a := by
  simp [slice]

theorem flip_slice (s : Fin n → Bool) (a : Fin n → ℂ) (i : Fin n) (z : ℂ) :
    Path.flip s (slice a i z) = slice (Path.flip s a) i z := by
  funext j
  by_cases h : j = i
  · subst j; simp [Path.flip,slice]
  simp [Path.flip,slice,h]

namespace Tensor

/-- Signs in the set have already been fixed to the positive choice. -/
def mask (t : Finset (Fin n)) (s : Fin n → Bool) (i : Fin n) :=
  if i ∈ t then true else s i

def total (V : (Fin n → ℂ) → ℝ) (t : Finset (Fin n)) (a : Fin n → ℂ) :=
  ∑ s, V (Path.flip (mask t s) a)

private def switchAt (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  let f (s : Fin n → Bool) (j : Fin n) := if j = i then !s j else s j
  have inv : Function.Involutive f := by
    intro s; funext j; by_cases h : j = i <;> simp [f,h]
  inv.toPerm

private theorem step (V : (Fin n → ℂ) → ℝ) (t : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ t) (a : Fin n → ℂ) (s : Fin n → Bool) :
    V (Path.flip (mask (insert i t) s) a) +
        V (Path.flip (mask (insert i t) s) (slice a i (-1))) =
    V (Path.flip (mask t s) a) + V (Path.flip (mask t (switchAt i s)) a) := by
  have eq (j) : switchAt i s j = if j = i then !s j else s j := rfl
  cases e : s i
  case' false => rw [add_comm]
  all_goals
    apply congrArg₂ (· + ·) <;> apply congrArg V <;> funext j <;> by_cases h : j = i
    all_goals first | subst j; simp [Path.flip,slice,mask,eq,e,hi] | simp [Path.flip,slice,mask,eq,h]

theorem split (V : (Fin n → ℂ) → ℝ) (t : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ t) (a : Fin n → ℂ) (z : ℂ) :
    total V (insert i t) (slice a i z) + total V (insert i t) (slice a i (-z)) =
    2 * total V t (slice a i z) := by
  have eq : slice a i (-z) = slice (slice a i z) i (-1) := by simp [slice]
  rw [eq,two_mul]
  unfold total
  rw [← Finset.sum_add_distrib]
  simp_rw [step V t i hi]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (switchAt i) (fun s => V (Path.flip (mask t s) (slice a i z)))

theorem full (V : (Fin n → ℂ) → ℝ) (a : Fin n → ℂ) :
    total V Finset.univ a = 2^n * V a := by
  have eq (s : Fin n → Bool) : Path.flip (mask Finset.univ s) a = a := by
    funext j; simp [Path.flip,mask]
  simp [total,eq]

theorem empty (V : (Fin n → ℂ) → ℝ) (a : Fin n → ℂ) :
    total V ∅ a = ∑ s, V (Path.flip s a) := by
  have eq (s : Fin n → Bool) : mask ∅ s = s := by funext i; simp [mask]
  simp only [total,eq]

end Tensor

end
end Max.Hypotheses.PolyMax.Annulus
