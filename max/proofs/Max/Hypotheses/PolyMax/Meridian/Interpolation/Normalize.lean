import Max.Hypotheses.PolyMax.Meridian.Interpolation.Physical
import Max.Hypotheses.PolyMax.Meridian.Interpolation.Alternation

/-! # Normalization and signs on empty gaps

One specified nonzero strength fixes the scale. Consecutive strengths
have opposite signs across each gap free of axial prescriptions.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] (F : Family ι) {n : ℕ}

/-- Rescale a solution without changing the prescribed zeros or orders. -/
theorem rescale {a q : Fin n → ℝ} (size : n = F.cost + 1) (inj : Function.Injective a)
    (inside : ∀ j, a j ∈ F.domain) (sol : F.Realizes a q) {c : ℝ} (nz : c ≠ 0) :
    F.Realizes a (c • q) := by
  refine F.realizes size inj inside ?_ (fun i => mul_ne_zero nz (sol.nonzero i))
  have rows := (F.prescribed_iff_rows inj inside).mp sol.prescribed
  apply (F.prescribed_iff_rows inj inside).mpr
  intro r
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,rows,mul_zero]

/-- Specifying any one strength fixes the unique solution. -/
theorem solve_at {a : Fin n → ℝ} (size : n = F.cost + 1) (inj : Function.Injective a)
    (inside : ∀ j, a j ∈ F.domain) (j : Fin n) {v : ℝ} (nz : v ≠ 0) :
    ∃ q : Fin n → ℝ, q j = v ∧ F.Realizes a q ∧
      ∀ p : Fin n → ℝ, F.Prescribed a p → p j = v → p = q := by
  obtain ⟨q,h,uniq⟩ := F.solve size inj inside
  let c := v / q j
  have ne : c ≠ 0 := div_ne_zero nz (h.nonzero j)
  have res := F.rescale size inj inside h ne
  refine ⟨c • q,div_mul_cancel₀ _ (h.nonzero j),res,fun b hb bv => ?_⟩
  obtain ⟨d,rfl⟩ := uniq b hb
  have eq : d = c := (eq_div_iff (h.nonzero j)).mpr bv
  rw [eq]

variable {a q : Fin (n+1) → ℝ} {F}

theorem Realizes.alternate_at (h : F.Realizes a q) (size : n = F.cost)
    (mono : StrictMono a) (inside : ∀ j, a j ∈ F.domain) (i : Fin n)
    (gap : Set.Icc (a i.castSucc) (a i.succ) ⊆ F.domain) :
    q i.castSucc * q i.succ < 0 :=
  Independent.alternate_at F.independent (size.trans F.card_row.symm) mono inside
    ⟨0,h.nonzero 0⟩ ((F.prescribed_iff_rows mono.injective inside).mp h.prescribed)
    i gap (fun r => (F.row_continuous r).mono gap)

/-- Pure circle prescriptions, with any additional order at infinity,
have alternating strengths in site order. -/
theorem Realizes.alternates (h : F.Realizes a q) (size : n = F.cost)
    (mono : StrictMono a) (off : ∀ i, 0 < (F.target i).z.im) :
    ∀ i : Fin n, q i.castSucc * q i.succ < 0 := by
  have all (t : ℝ) : t ∈ F.domain :=
    fun i eq => (off i).ne' (congrArg Complex.im eq)
  exact fun i => h.alternate_at size mono (fun j => all _) i fun _ _ => all _

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation.Family
