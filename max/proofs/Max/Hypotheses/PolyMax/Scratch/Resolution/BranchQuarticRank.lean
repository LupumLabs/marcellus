import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticEliminate

/-! # Nine transverse monomials for the quartic chart

After reducing mixed high powers and pure fifth powers, only pure
third and fourth powers remain. These reduce to multiples of low
monomials, with the residual controlled by the original two equations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticRank

open BranchFlatCost BranchQuarticPlane BranchQuarticEliminate BranchSectionRank
open BranchFlatMoment Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {c e : ℝ} {m : ℕ}

private theorem left (fit : Fit v c e) (k : ℕ) : Reduces v 3 (3+k) 0 := by
  rcases lt_or_ge k 2 with small|big
  · refine ⟨1+k,by omega,2,by decide,-3*c,?_⟩
    refine ((fit.fst.mul (power v 1 k)).mono (by norm_num)).congr fun i => ?_
    unfold first
    simp only [pow_add,pow_zero]
    ring
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le big
  apply high (by decide)
  refine (((fifth fit).1.mul (power v 1 a)).mono (by norm_num)).congr fun i => ?_
  simp only [pow_add,pow_zero]
  ring

private theorem right (fit : Fit v c e) (k : ℕ) : Reduces v 3 0 (3+k) := by
  rcases lt_or_ge k 2 with small|big
  · have ne := abs_pos.mp ((by norm_num : (0:ℝ) < 1/16).trans_le fit.good.left)
    refine ⟨2,by decide,1+k,by omega,-3*c/e,?_⟩
    have h : Cost v (fun i => e * (v i 1^0 * v i 2^(3+k) -
        (-3*c/e) * (v i 1^2 * v i 2^(1+k)))) (1/8192) := by
      refine ((fit.snd.mul (power v 2 k)).mono (by norm_num)).congr fun i => ?_
      unfold second
      simp only [pow_add,pow_zero]
      field_simp
      ring
    exact (divide fit.good.left h).mono (by norm_num)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le big
  apply high (by decide)
  refine (((fifth fit).2.mul (power v 2 a)).mono (by norm_num)).congr fun i => ?_
  simp only [pow_add,pow_zero]
  ring

theorem reduced (fit : Fit v c e) : Reduced v 3 := by
  intro a b
  by_cases firstHigh : 3 ≤ a
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le firstHigh
    cases b with
    | zero => exact left fit k
    | succ b =>
      apply high (by decide)
      have h := (((mixed fit).2.mul (power v 1 k)).mul (power v 2 b))
      refine (h.mono (by norm_num)).congr fun i => ?_
      simp only [pow_add,pow_succ]
      ring
  by_cases secondHigh : 3 ≤ b
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le secondHigh
    cases a with
    | zero => exact right fit k
    | succ a =>
      apply high (by decide)
      have h := (((mixed fit).1.mul (power v 1 a)).mul (power v 2 k))
      refine (h.mono (by norm_num)).congr fun i => ?_
      simp only [pow_add,pow_succ]
      ring
  exact low v (by omega) (by omega)

theorem rank (inj : Function.Injective v) (box : UnitBox v) (fit : Fit v c e)
    (tail : ∀ (u : ι → ℝ) (M : ℝ), 0 ≤ M → Profile v u M →
      ∑ i, |v i 0|^m * |u i| ≤ M/2) : Fintype.card ι ≤ 9*m :=
  BranchSectionRank.rank inj box (reduced fit) tail

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticRank
