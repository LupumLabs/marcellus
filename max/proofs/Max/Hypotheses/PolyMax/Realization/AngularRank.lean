import Max.Hypotheses.PolyMax.Realization.AngularRank.Parameters
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Full rank of the Coulomb field in the site angles

For five or more distinct sites on each of the two meridians, moving the
sites independently generates every first-order field variation at every
observation point away from the sites. This works for arbitrary nonzero
signed strengths, without assuming the field vanishes.
-/

namespace Max.Hypotheses.PolyMax.Realization.AngularRank

open Electrostatics Modes Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x h : Space}

/-- The variation contributed by one site moving with velocity v. -/
private def column (q : ℝ) (x u v : Space) : Space :=
  (q / dist x u ^ 3) • (-v) -
    (3 * q / dist x u ^ 5 * ⟪x-u,-v⟫) • (x-u)

private theorem column_deriv {j : Fin 3} {t : ℝ} (ne : j ≠ 1)
    (off : x ≠ point 1 j t) (q : ℝ) :
    HasDerivAt (fun s => (q / dist x (point 1 j s)^3) • (x - point 1 j s))
      (column q x (point 1 j t) ((2 / (1+t^2)) • turn 1 j (point 1 j t))) t := by
  have away : ∀ _ : Unit, x - point 1 j t ≠ 0 := fun _ => sub_ne_zero.mpr off
  have d := (hasStrictFDerivAt_field (p := fun _ : Unit => (0 : Space))
    (q := fun _ => q) away).hasFDerivAt.comp_hasDerivAt t ((point_deriv ne.symm t).const_sub x)
  simpa [field, weight, Function.comp_def, jacobian_apply, column, dist_eq_norm] using d

private theorem inner_column {u : Space} (off : x ≠ u) (unit : ‖u‖ = 1)
    (i j : Fin 3) (q r : ℝ) :
    ⟪h,column q x u (r • turn i j u)⟫ =
      r * q / dist x u^5 * test i j x h u := by
  have eq : 1 + ‖x‖^2 - 2 * ⟪x,u⟫ = dist x u ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, unit]
    ring
  have nd := dist_ne_zero.mpr off
  simp only [column, inner_sub_right, inner_neg_right, real_inner_smul_right, inner_sub_left,
    self_turn, test, eq]
  field_simp
  ring

variable {N : ℕ} {j : Fin N → Fin 3} {t q : Fin N → ℝ}

private theorem coordinate (hj : ∀ l, j l ≠ 1) (off : ∀ i, x ≠ sites j t i)
    (q : Fin N → ℝ) (l : Fin N) :
    fderiv ℝ (fun s => field (sites j s) q x) t (Pi.single l 1) =
      column (q l) x (sites j t l) ((2 / (1 + (t l)^2)) • turn 1 (j l) (sites j t l)) := by
  have term (i : Fin N) := (column_deriv (hj i) (off i) (q i)).hasFDerivAt.comp t
    (f := fun s : Fin N → ℝ => s i) (hasFDerivAt_apply (𝕜 := ℝ) i t)
  have d := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => term i
  have eq : fderiv ℝ (fun s => field (sites j s) q x) t = _ := d.fderiv
  rw [eq, _root_.sum_apply, sum_eq_single_of_mem l (mem_univ l)]
  · simp [sites]
  intro i _ ne
  simp [Pi.single_eq_of_ne ne]

/-- Five distinct sites on each circle suffice for surjectivity in the
independent rational parameters, at every point off the sites. -/
theorem surjective (hj : ∀ l, j l ≠ 1) (h0 : 5 ≤ Fintype.card {l // j l = 0})
    (h2 : 5 ≤ Fintype.card {l // j l = 2}) (inj : Function.Injective (sites j t))
    (hq : ∀ i, q i ≠ 0) (off : ∀ i, x ≠ sites j t i) :
    Function.Surjective (fderiv ℝ (fun s => field (sites j s) q x) t) := by
  let A := fderiv ℝ (fun s => field (sites j s) q x) t
  apply (LinearMap.range_eq_top (f := A.toLinearMap)).mp
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun h hh => ?_
  have zero (l) : test 1 (j l) x h (sites j t l) = 0 := by
    have hz : ⟪h,A (Pi.single l 1)⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hh _ ⟨Pi.single l 1, rfl⟩
    unfold A at hz
    rw [coordinate hj off q l, inner_column (off l) (sites_unit hj t l)] at hz
    exact (mul_eq_zero.mp hz).resolve_left (div_ne_zero
      (mul_ne_zero (by positivity) (hq l)) (pow_ne_zero _ (dist_ne_zero.mpr (off l))))
  have part (a : Fin 3) (ne : (1 : Fin 3) ≠ a) (size : 5 ≤ Fintype.card {l // j l = a}) :
      h 1 = 0 ∧ h a = 0 := by
    refine normal (p := fun l : {l // j l = a} => sites j t l.val) (x := x) ne
      (inj.comp Subtype.val_injective) (fun l => sites_unit hj t l.val) ?_ size ?_
    · rintro ⟨l,rfl⟩
      exact flat _ _ _
    · rintro ⟨l,rfl⟩
      exact zero l
  obtain ⟨h1, h0⟩ := part 0 (by decide) h0
  obtain ⟨_, h2⟩ := part 2 (by decide) h2
  change h = 0
  ext i
  fin_cases i <;> assumption

end
end Max.Hypotheses.PolyMax.Realization.AngularRank
