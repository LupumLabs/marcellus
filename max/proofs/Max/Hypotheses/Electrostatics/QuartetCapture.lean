import Max.Generated.QuartetSource
import Max.Hypotheses.Electrostatics.QuartetMoments

/-! # Exact four-moment decision without machine powers -/

namespace Max.Hypotheses.Electrostatics.QuartetCapture

open Aeneas Aeneas.Std Result WP MaxQuartetSource.quartet
open core.convert.num.FromI128I64

set_option autoImplicit false

variable (a b c d : QuartetTerm)

def weights : Fin 4 → ℤ := ![a.weight.val, b.weight.val, c.weight.val, d.weight.val]
def values : Fin 4 → ℤ := ![a.profile.val, b.profile.val, c.profile.val, d.profile.val]

private theorem contribution (p : I64) :
    ∃ v : I128, a.contribution p = ok v ∧
      v.val = (if a.profile.val = p.val then a.weight.val else 0) ∧ |v.val| ≤ 2 ^ 63 := by
  simp only [QuartetTerm.contribution, IScalar.eq_equiv]
  split
  · refine ⟨_, rfl, from_val_eq _, ?_⟩
    rw [from_val_eq, abs_le]
    constructor <;> scalar_tac
  exact ⟨_, rfl, rfl, by decide⟩

private theorem balance (p : I64) :
    balanced a b c d p = ok (decide ((∑ i ∈ Quartet.fiber (values a b c d) p.val,
      weights a b c d i) = 0)) := by
  obtain ⟨x, rx, vx, hx⟩ := contribution a p
  obtain ⟨y, ry, vy, hy⟩ := contribution b p
  obtain ⟨z, rz, vz, hz⟩ := contribution c p
  obtain ⟨w, rw', vw, hw⟩ := contribution d p
  rw [abs_le] at hx hy hz hw
  obtain ⟨u, ru, vu⟩ := spec_imp_exists (I128.add_spec (x := x) (y := y)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  obtain ⟨v, rv, vv⟩ := spec_imp_exists (I128.add_spec (x := u) (y := z)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  obtain ⟨t, rt, vt⟩ := spec_imp_exists (I128.add_spec (x := v) (y := w)
    (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
  simp only [balanced, rx, ry, rz, rw', ru, rv, rt, bind_tc_ok, IScalar.eq_equiv,
    show (0#i128).val = 0 from rfl, vt, vv, vu, vx, vy, vz, vw]
  simp [Quartet.fiber, Finset.sum_filter, Fin.sum_univ_succ, values, weights, add_assoc]

/-- A zero weight takes priority over any moment failure. -/
noncomputable def verdict (α x : Fin 4 → ℤ) : core.result.Result Unit QuartetError := by
  classical
  exact if ∀ i, α i ≠ 0 then
    if ∀ m : ℕ, m < 4 → ∑ i, α i * x i ^ m = 0 then .Ok () else .Err .Unbalanced
  else .Err .ZeroWeight

theorem exact_verdict :
    verify_quartet a b c d = ok (verdict (weights a b c d) (values a b c d)) := by
  simp only [verify_quartet, IScalar.eq_equiv, show (0#i64).val = 0 from rfl,
    balance, bind_tc_ok, decide_eq_true_eq, verdict, Quartet.four_iff (Fintype.card_fin 4),
    Fin.forall_fin_succ, weights, values, Matrix.cons_val_zero, Matrix.cons_val_succ]
  split_ifs <;> simp_all

/-- Centering at any chosen term is mathematical subtraction, with no width bound. -/
theorem classify (h : verify_quartet a b c d = ok (core.result.Result.Ok ())) (j : Fin 4) :
    let x := values a b c d
    let y := fun i => x i - x j
    y = 0 ∨ Quartet.Doubletons (weights a b c d) y := by
  rw [exact_verdict, verdict] at h
  split at h
  · rename_i nz
    split at h
    · rename_i mom
      exact Quartet.classify (Fintype.card_fin 4) nz (i₀ := j) (sub_self _)
        fun m _ => Quartet.sum_comp_zero (Fintype.card_fin 4) mom
          (fun z => (z - values a b c d j) ^ m)
    simp at h
  simp at h

end Max.Hypotheses.Electrostatics.QuartetCapture
