import Max.Hypotheses.Electrostatics.TwoShellPolynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed axes and signed coordinate pairs

The outer parameter `α` is the total mass on the six axes. The inner
parameter `t` is a squared radius. In the second summand of `Site`, the
index is the omitted coordinate and the signs follow coordinate order.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell

set_option autoImplicit false
noncomputable section

abbrev Site := (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool)

def signed (u : ℝ) (s : Bool) : ℝ := if s then u else -u

def scale (t : ℝ) : ℝ := Real.sqrt (t / 2)

theorem scale_sq {t : ℝ} (ht : 0 ≤ t) : scale t ^ 2 = t / 2 :=
  Real.sq_sqrt (div_nonneg ht zero_le_two)

def node (t : ℝ) : Site → Point
  | .inl (i, s) =>
    let x := signed 1 s
    ![![x, 0, 0], ![0, x, 0], ![0, 0, x]] i
  | .inr (i, s, r) =>
    let x := signed (scale t) s
    let y := signed (scale t) r
    ![![0, x, y], ![x, 0, y], ![x, y, 0]] i

def weight (α : ℝ) : Site → ℝ
  | .inl _ => α / 6
  | .inr _ => (1 - α) / 12

def radiusSq (p : Point) : ℝ := ∑ i, p i ^ 2

def Exact (α t : ℝ) : Prop := Reproduces (node t) (weight α) 7

theorem site_card : Fintype.card Site = 18 := by simp [Site]

theorem mass (α : ℝ) : ∑ i, weight α i = 1 := by
  simp [Fintype.sum_sum_type, weight]
  ring

theorem weight_pos {α : ℝ} (hα : 0 < α) (hα' : α < 1) (i : Site) : 0 < weight α i := by
  cases i <;> simp only [weight] <;> linarith

private theorem signed_sq (u : ℝ) (s : Bool) : signed u s ^ 2 = u ^ 2 := by
  cases s <;> simp [signed]

theorem radius_axis (t : ℝ) (i : Fin 3 × Bool) : radiusSq (node t (.inl i)) = 1 := by
  rcases i with ⟨i, s⟩
  fin_cases i <;> simp [radiusSq, Fin.sum_univ_three, node, signed_sq]

theorem radius_edge {t : ℝ} (ht : 0 ≤ t) (i : Fin 3 × Bool × Bool) :
    radiusSq (node t (.inr i)) = t := by
  rcases i with ⟨i, s, r⟩
  fin_cases i <;>
    simp [radiusSq, Fin.sum_univ_three, node, signed_sq, scale_sq ht]

theorem radii {t : ℝ} (ht : 0 ≤ t) : Set.range (radiusSq ∘ node t) = {1, t} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    cases i <;> simp [radius_axis, radius_edge ht]
  · rintro (rfl | hx)
    · exact ⟨.inl (0, true), radius_axis _ _⟩
    · exact ⟨.inr (0, true, true), (radius_edge ht _).trans (Set.mem_singleton_iff.mp hx).symm⟩

theorem node_ne_zero {t : ℝ} (ht : 0 < t) (i : Site) : node t i ≠ 0 := by
  intro h
  have he : radiusSq (node t i) = 0 := by simp [h, radiusSq]
  cases i <;> simp [radius_axis, radius_edge ht.le, ht.ne'] at he

private theorem signed_ne_zero {u : ℝ} (hu : 0 < u) (s : Bool) : signed u s ≠ 0 := by
  cases s <;> simp [signed, hu.ne']

private theorem signed_eq {u : ℝ} (hu : 0 < u) (s r : Bool) :
    signed u s = signed u r ↔ s = r := by
  have ne : u ≠ -u := by linarith
  cases s <;> cases r <;> simp [signed, ne, Ne.symm ne]

theorem node_injective {t : ℝ} (ht : 0 < t) (ht' : t < 1) : Function.Injective (node t) := by
  have hu : 0 < scale t := Real.sqrt_pos.2 (half_pos ht)
  have sep (i j) : node t (.inl i) ≠ node t (.inr j) := by
    intro h
    exact ht'.ne ((radius_edge ht.le j).symm.trans ((congrArg radiusSq h.symm).trans
      (radius_axis _ _)))
  rintro (⟨i, s⟩ | ⟨i, s, r⟩) (⟨j, u⟩ | ⟨j, u, v⟩) h
  · fin_cases i <;> fin_cases j <;>
      simp [node, signed_eq zero_lt_one, signed_ne_zero zero_lt_one,
        Ne.symm (signed_ne_zero zero_lt_one _)] at h ⊢ <;> exact h
  · exact (sep _ _ h).elim
  · exact (sep _ _ h.symm).elim
  · fin_cases i <;> fin_cases j <;>
      simp [node, signed_eq hu, signed_ne_zero hu,
        Ne.symm (signed_ne_zero hu _)] at h ⊢ <;> exact h

end
end Max.Hypotheses.Electrostatics.TwoShell
