import Max.Hypotheses.PolyMax.LocalSlice.Atoms

/-! # Triangular sampling grids

For order `m+1` use all lattice points with coordinate sum at most `2m`.
After imposing two constraints per monomial of degree less than `m` the
number of free coefficients is at least `(m+1)²`.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Multiple

open Finset

set_option autoImplicit false
noncomputable section

/-- Pairs of natural numbers of sum strictly less than `n`. -/
abbrev Tri (n : ℕ) := Σ a : Fin n, Fin (n - a.val)

theorem card_tri (n : ℕ) : 2 * Fintype.card (Tri n) = n * (n + 1) := by
  simp only [Tri, Fintype.card_sigma, Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, tsub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [mul_add 2, ih]
    ring

theorem free_slots (m : ℕ) :
    Fintype.card (Tri (2 * m + 1)) = (m + 1) ^ 2 + 2 * Fintype.card (Tri m) := by
  have a := card_tri (2 * m + 1)
  have b := card_tri m
  nlinarith

variable {ι : Type*} {d : ℕ}

/-- A point of the local grid after translation and scaling. -/
def step (t : Tri (d + 1)) : ℝ × ℝ := (t.1.val, t.2.val)

/-- Three parallel families of lines cut out the Lagrange polynomials on the triangle. -/
def axis (i : Fin 3) (z : ℝ × ℝ) : ℝ := ![z.1, z.2, -z.1 - z.2] i

theorem continuous_axis (i : Fin 3) : Continuous (axis i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.neg.sub continuous_snd

theorem separate {z z' : ℝ × ℝ} (ne : z ≠ z') : ∃ i, axis i z ≠ axis i z' := by
  by_contra! eq
  exact ne (Prod.ext (eq 0) (eq 1))

/-- Integer barycentric coordinates with fixed sum `d`. -/
def level (t : Tri (d + 1)) : Fin 3 → ℕ :=
  ![t.1.val, t.2.val, d - t.1.val - t.2.val]

theorem level_sum (t : Tri (d + 1)) : ∑ i, level t i = d := by
  simp [Fin.sum_univ_three, level]
  omega

theorem level_drop {s t : Tri (d + 1)} (ne : s ≠ t) : ∃ i, level s i < level t i := by
  by_contra! le
  have eq (i : Fin 3) : level t i = level s i := by
    by_contra diff
    have lt := sum_lt_sum (fun j _ => le j) ⟨i, mem_univ _, lt_of_le_of_ne (le i) diff⟩
    rw [level_sum, level_sum] at lt
    exact (lt_irrefl _ lt)
  obtain ⟨a, b⟩ := s
  obtain ⟨c, e⟩ := t
  have ac : c = a := Fin.ext (eq 0)
  subst c
  exact ne (by rw [show e = b from Fin.ext (eq 1)])

def base (d : ℕ) : Fin 3 → ℝ := ![0, 0, d]

theorem axis_step (i : Fin 3) (z : ℝ × ℝ) (h : ℝ) (t : Tri (d + 1)) :
    axis i (z + h • step t) = axis i z + h * (↑(level t i) - base d i) := by
  have le : t.2.val ≤ d - t.1.val := by omega
  have le' : t.1.val ≤ d := by omega
  fin_cases i <;> simp [axis, step, level, base, Nat.cast_sub le, Nat.cast_sub le']
  ring

/-- One dependence index per artificial point around each center. -/
abbrev Grid (m : ι → ℕ) := Σ i : ι, Tri (2 * m i + 1)

/-- The array of points shrinking toward the selected centers. -/
def node (m : ι → ℕ) (z : ι → ℝ × ℝ) (h : ℝ) (l : Grid m) : ℝ × ℝ :=
  z l.1 + h • step l.2

theorem continuous_node (m : ι → ℕ) (z : ι → ℝ × ℝ) (l : Grid m) :
    Continuous (fun h : ℝ => node m z h l) := by unfold node; fun_prop

@[simp] theorem node_zero (m : ι → ℕ) (z : ι → ℝ × ℝ) (l : Grid m) :
    node m z 0 l = z l.1 := by simp [node]

end
end Max.Hypotheses.PolyMax.LocalSlice.Multiple
