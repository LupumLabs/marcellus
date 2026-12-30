import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionBranches

/-! # Admissibility of the recomposed array

The head charge may diverge in either sign. Distinctness requires
both small parameters to be nonzero, since their product is the
actual displacement. The total charge is exactly conserved.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionArray

open Electrostatics Challenge.Record FusionData Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}

theorem separate (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    ∀ᶠ a in 𝓝 (base p q), a.2.2.1 ≠ 0 → a.2.2.2 ≠ 0 → Function.Injective (sites a i) := by
  have tail : ∀ᶠ a in 𝓝 (base p q), Function.Injective a.1 :=
    eventually_injective_family (g := fun j (a : Data n) => a.1 j)
      (fun _ => by fun_prop) hp
  have away : ∀ᶠ a in 𝓝 (base p q), ∀ j, j ≠ i → sites a i 0 ≠ a.1 j := by
    refine eventually_all.mpr fun j => ?_
    by_cases same : j = i
    · exact Eventually.of_forall fun _ ne => (ne same).elim
    have h := ((FusionBranches.continuous i 0).continuousAt.ne_iff_eventually_ne
      (show ContinuousAt (fun a : Data n => a.1 j) (base p q) by fun_prop)).mp
      (by simpa [sites,base] using hp.ne (Ne.symm same))
    exact h.mono fun _ good _ => good
  filter_upwards [tail,away] with a inj far he hm
  apply Fin.cons_injective_iff.mpr
  refine ⟨?_,inj⟩
  rintro ⟨j,hj⟩
  by_cases same : j = i
  · subst j
    exact smul_ne_zero he hm (add_left_cancel (show
      a.1 i + a.2.2.1 • a.2.2.2 = a.1 i + 0 by rw [add_zero]; exact hj.symm))
  exact far j same hj.symm

theorem active (p : Fin n → Space) (hq : ∀ j, q j ≠ 0) (i : Fin n) :
    ∀ᶠ a in 𝓝 (base p q), a.2.2.1 ≠ 0 → ∀ j, load a i j ≠ 0 := by
  have old : ∀ᶠ a in 𝓝 (base p q), ∀ j, a.2.1 j ≠ 0 := by
    refine eventually_all.mpr fun j => ?_
    exact (show ContinuousAt (fun a : Data n => a.2.1 j) (base p q) by fun_prop)
      |>.eventually_ne (hq j)
  have limit : ∀ᶠ a in 𝓝 (base p q), a.2.1 i * a.2.2.1 ≠ 1 :=
    (show ContinuousAt (fun a : Data n => a.2.1 i * a.2.2.1) (base p q) by fun_prop)
      |>.eventually_ne (by simp [base])
  filter_upwards [old,limit] with a nz small he j
  cases j using Fin.cases with
  | zero => simpa [load] using he
  | succ j =>
    by_cases same : j = i
    · subst j
      rw [load,split_succ_self]
      exact sub_ne_zero.mpr fun eq => small (by rw [eq,inv_mul_cancel₀ he])
    rw [load,split_succ_of_ne _ _ same]
    exact nz j

theorem net (p : Fin n → Space) (mass : (∑ j, q j) ≠ 0) (i : Fin n) :
    ∀ᶠ a in 𝓝 (base p q), (∑ j, load a i j) ≠ 0 := by
  have hit := (show ContinuousAt (fun a : Data n => ∑ j, a.2.1 j) (base p q) by fun_prop)
    |>.eventually_ne mass
  exact hit.mono fun _ ne => (split_sum ..).trans_ne ne

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionArray
