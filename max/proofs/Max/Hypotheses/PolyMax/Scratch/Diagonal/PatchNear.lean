import Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchRoot

/-! # Exponential exact indices alongside a rank-one approximation

Near a regular root, both exact indices can be large even though
a constant trial meets the strict relative row error test. The
observations can be arbitrarily close to the root, with arbitrarily
small nonzero fields. Those field values are pairwise distinct.

On an actual root array the off-diagonal entries vanish. Here they
have the same strict sign as the diagonal. These samples illustrate
the role of the common-field-value hypothesis in the counting test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchNear

open Finset Electrostatics PatchAnalytic InertiaIndex
set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I] {p : I → Space} {q : I → ℝ} {j : I}
  {x : Space} {d B : ℕ} {ε : ℝ}

theorem rows {K : Fin d → Fin d → ℝ} {m δ : ℝ} (le : d ≤ B)
    (tol : δ ≤ 1/((B:ℝ)+1)) (close : ∀ i l, |K i l - m| < δ * |m|) (i : Fin d) :
    (∑ l, |K i l - m|) < |K i i| := by
  have sum : (∑ l, |K i l - m|) ≤ (d:ℝ) * (δ * |m|) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun l _ => (close i l).le)
  have h : ((d:ℝ)+1)*δ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left tol (by positivity : 0 ≤ (d:ℝ)+1)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.add_le_add_right le 1
  have t := mul_le_mul_of_nonneg_right h (abs_nonneg m)
  have diag := abs_sub_abs_le_abs_sub m (K i i)
  rw [abs_sub_comm m] at diag
  linarith only [t,sum,diag,close i i]

/-- One finite sample with a fixed physical reference value at the root. -/
structure Witness (p : I → Space) (q : I → ℝ) (x : Space) (ε : ℝ)
    (z : Fin d → Roots.Domain p) : Prop where
  distinct : Function.Injective z
  fields : Function.Injective (fun i => field p q (z i).val)
  near : ∀ i, dist (z i).val x < ε
  residual : ∀ i, 0 < ‖field p q (z i).val‖ ∧ ‖field p q (z i).val‖ < ε
  sign : ∀ i l, 0 < Gram.table p q z i l * full p q x x
  close : ∀ i l, |Gram.table p q z i l - full p q x x| < ε * |full p q x x|
  trial : Separation.Fits 1 (fun _ _ : Fin d => full p q x x)
  error : ∀ i, (∑ l, |Gram.table p q z i l - full p q x x|) < |Gram.table p q z i i|
  positive : AtLeast (2^(Fintype.card I - 1)) (Gram.table p q z) 1
  negative : AtLeast (2^(Fintype.card I - 1)) (Gram.table p q z) (-1)

theorem witness (inj : Function.Injective p) (active : q j ≠ 0)
    (many : 1 < Fintype.card I) (root : Nondegenerate p q x) (pos : 0 < ε) :
    ∃ d ≤ Partial.budget (Fintype.card I) (Fintype.card I) 3,
      ∃ z : Fin d → Roots.Domain p, Witness p q x ε z := by
  let B := Partial.budget (Fintype.card I) (Fintype.card I) 3
  let δ := min ε (1/((B:ℝ)+1))
  have hδ : 0 < δ := lt_min pos (by positivity)
  have small : δ ≤ ε := min_le_left ..
  obtain ⟨U,op,live,each,pair⟩ := PatchRoot.patch root hδ
  obtain ⟨d,le,z,mono,mem,plus,minus⟩ := Patch.witness inj active many op live
  have h (i l : Fin d) := pair (z i).val (mem i) (z l).val (mem l)
  simp only [PatchAnalytic.physical] at h
  have point (i : Fin d) := each _ (mem i)
  have distinct : Function.Injective (fun i => field p q (z i).val) := by
    intro i l eq
    have nz := left_ne_zero_of_mul (h i l).1.ne'
    exact mono (PatchRoot.inject nz eq)
  have close (i l) : |Gram.table p q z i l - full p q x x| < δ * |full p q x x| := (h i l).2
  exact ⟨d,le,z,mono,distinct,fun i => (point i).1.trans_le small,
    fun i => ⟨(point i).2.1,(point i).2.2.trans_le small⟩,fun i l => (h i l).1,
    fun i l => (close i l).trans_le (mul_le_mul_of_nonneg_right small (abs_nonneg _)),
    Separation.left _,rows le (min_le_right ..) close,plus,minus⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchNear
