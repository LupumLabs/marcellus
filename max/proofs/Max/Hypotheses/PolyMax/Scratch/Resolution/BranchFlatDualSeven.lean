import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualAtom

/-! # The seven independent real coefficients of the harmonic cubic

A symmetric trace-free three-tensor is determined by its entries at
000, 001, 002, 011, 012, 111 and 112. The other sorted triples have
two or more indices equal to 2 and follow from the three trace identities.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualSeven

open BranchFlatDualMatrix BranchFlatDualAtom

set_option autoImplicit false
noncomputable section

abbrev Parameters := Fin 7 → ℝ

def pack (T : Tensor) : Parameters :=
  ![T 0 0 0,T 0 0 1,T 0 0 2,T 0 1 1,T 0 1 2,T 1 1 1,T 1 1 2]

def form (a : Parameters) : Tensor :=
  ![![![a 0,a 1,a 2],![a 1,a 3,a 4],![a 2,a 4,-a 0-a 3]],
    ![![a 1,a 3,a 4],![a 3,a 5,a 6],![a 4,a 6,-a 1-a 5]],
    ![![a 2,a 4,-a 0-a 3],![a 4,a 6,-a 1-a 5],![-a 0-a 3,-a 1-a 5,-a 2-a 6]]]

theorem harmonic (a : Parameters) : Harmonic (form a) := by
  constructor
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  intro i
  rw [Fin.sum_univ_three]
  fin_cases i
  · change a 0 + a 3 + (-a 0-a 3) = 0
    ring
  · change a 1 + a 5 + (-a 1-a 5) = 0
    ring
  change a 2 + a 6 + (-a 2-a 6) = 0
  ring

theorem parameters (a : Parameters) : pack (form a) = a := by
  ext i
  fin_cases i <;> rfl

private theorem sorted {T S : Tensor} (h : Harmonic T) (g : Harmonic S)
    (eq : ∀ i j k, i ≤ j → j ≤ k → T i j k = S i j k) : T = S := by
  funext i j k
  rcases le_total i j with ij | ji
  · rcases le_total j k with jk | kj
    · exact eq _ _ _ ij jk
    rw [h.right i j k,g.right i j k]
    rcases le_total i k with ik | ki
    · exact eq _ _ _ ik kj
    rw [h.left i k j,g.left i k j]
    exact eq _ _ _ ki ij
  rw [h.left i j k,g.left i j k]
  rcases le_total i k with ik | ki
  · exact eq _ _ _ ji ik
  rw [h.right j i k,g.right j i k]
  rcases le_total j k with jk | kj
  · exact eq _ _ _ jk ki
  rw [h.left j k i,g.left j k i]
  exact eq _ _ _ kj ji

theorem recover {T : Tensor} (h : Harmonic T) : form (pack T) = T := by
  have trace (i : Axis) : -T 0 0 i - T i 1 1 = T i 2 2 := by
    have t := h.trace i
    rw [Fin.sum_univ_three,h.left i 0 0,h.right 0 i 0] at t
    linarith
  have tail (i : Axis) : form (pack T) i 2 2 = T i 2 2 := by
    fin_cases i
    · exact trace 0
    · exact trace 1
    have t := trace 2
    rw [h.left 2 1 1,h.right 1 2 1] at t
    exact t
  apply sorted (harmonic _) h
  intro i j k h1 h2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | rfl | exact tail _ | exact absurd h1 (by decide) | exact absurd h2 (by decide)

theorem bounded {T : Tensor} (bd : ∀ a k l, |T a k l| ≤ 12) (i : Fin 7) :
    |pack T i| ≤ 12 := by
  fin_cases i <;> exact bd _ _ _

theorem continuous (a k l : Axis) : Continuous (fun v => form v a k l) := by
  fin_cases a <;> fin_cases k <;> fin_cases l <;>
    simp [form,Matrix.cons_val_two] <;> fun_prop

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualSeven
