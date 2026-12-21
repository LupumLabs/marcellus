import Navier.Analysis.ShearColumnEnsembleSlab
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Realizing the two directions by exact exponential flows

The fourth coordinate is constant and supplies the source in the first row.
Both exponentials act on the same three amplitudes. Only the direction used
to reconstruct the two atoms changes at the midpoint.
-/

namespace Navier.Shear.Nonlinear.Column.Ensemble

open Set ContinuousLinearMap Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

private abbrev Vec := Fin 4 → ℝ

private def generator (b c d : ℝ) : Vec →L[ℝ] Vec where
  toFun v := ![-v 0 + 6*v 3 + b*v 2*c, -2*v 1 + b*v 2*d,
    -(c^2 + 2*d^2)*v 2 - b*(c*v 0 + d*v 1), 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' k v := by
    ext i
    fin_cases i <;> simp <;> ring
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

private def run (b c d l : ℝ) (v : Vec) (t : ℝ) :=
  NormedSpace.exp ((t-l) • generator b c d) v

private theorem start (b c d l : ℝ) (v : Vec) : run b c d l v l = v := by
  rw [run, sub_self, zero_smul, NormedSpace.exp_zero]
  rfl

private theorem rate (b c d l : ℝ) (v : Vec) (t : ℝ) :
    HasDerivAt (run b c d l v) (generator b c d (run b c d l v t)) t := by
  have step := (hasDerivAt_exp_smul_const' (generator b c d) (t-l)).clm_apply
    (hasDerivAt_const (t-l) v)
  simpa [run, mul_apply_eq_comp, Function.comp_def] using!
    step.scomp t ((hasDerivAt_id' t).sub_const l)

private theorem last (b c d l : ℝ) (v : Vec) (t : ℝ) : run b c d l v t 3 = v 3 := by
  have h (x : ℝ) : HasDerivAt (fun y => run b c d l v y 3) 0 x :=
    hasDerivAt_pi.mp (rate b c d l v x) 3
  simpa only [start] using is_const_of_deriv_eq_zero
    (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t l

private theorem slab_of_run {b c d l u : ℝ} {z : ℝ → Vec} {v : Vec}
    (unit : c^2 + d^2 = 1) (one : v 3 = 1) (eq : EqOn z (run b c d l v) (Icc l u)) :
    Slab (fun t => z t 0) (fun t => z t 1) (fun t => z t 2) b c d l u := by
  have cont (i : Fin 4) : ContinuousOn (fun t => z t i) (Icc l u) := by
    have h : Continuous (fun t => run b c d l v t i) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_pi.mp (rate b c d l v t) i).continuousAt
    exact h.continuousOn.congr (fun t ht => congrFun (eq ht) i)
  refine ⟨unit, ⟨cont 0, cont 1, cont 2⟩, ?_⟩
  intro t ht
  have near : z =ᶠ[𝓝 t] run b c d l v := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx using eq hx
  have h := hasDerivAt_pi.mp ((rate b c d l v t).congr_of_eventuallyEq near)
  rw [eq (Ioo_subset_Icc_self ht)]
  refine ⟨(h 0).congr_deriv ?_, h 1, h 2⟩
  change -run b c d l v t 0 + 6*run b c d l v t 3 + b*run b c d l v t 2*c = _
  rw [last, one, mul_one]

/-- A continuous amplitude path with the prescribed ordered directions
and launch, for every positive horizon. -/
theorem witness {T : ℝ} (pos : 0 < T) :
    ∃ s r A : ℝ → ℝ, Slab s r A (18/5) (-12/13) (5/13) 0 (T/2) ∧
      Slab s r A (18/5) (-3/5) (4/5) (T/2) T ∧
      s 0 = 6.93 ∧ r 0 = 0.19 ∧ A 0 = 0.17 := by
  let v : Vec := ![6.93, 0.19, 0.17, 1]
  let p := run (18/5) (-12/13) (5/13) 0 v
  let q := run (18/5) (-3/5) (4/5) (T/2) (p (T/2))
  let z := fun t => if t ≤ T/2 then p t else q t
  have left : EqOn z p (Icc 0 (T/2)) := fun _ ht => if_pos ht.2
  have right : EqOn z q (Icc (T/2) T) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [show z (T/2) = p (T/2) from if_pos le_rfl]
      exact (start _ _ _ _ _).symm
    · exact if_neg (not_le.mpr h)
  have zero : z 0 = v := (left (left_mem_Icc.mpr (half_pos pos).le)).trans (start _ _ _ _ _)
  refine ⟨fun t => z t 0, fun t => z t 1, fun t => z t 2,
    slab_of_run (by norm_num) rfl left, slab_of_run (by norm_num) ?_ right, ?_⟩
  · exact last _ _ _ _ _ _
  · dsimp only
    rw [zero]
    exact ⟨rfl, rfl, rfl⟩

end
end Navier.Shear.Nonlinear.Column.Ensemble

/-- info: 'Navier.Shear.Nonlinear.Column.Ensemble.witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Ensemble.witness
