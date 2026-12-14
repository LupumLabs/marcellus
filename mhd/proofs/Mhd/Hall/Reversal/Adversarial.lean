import Mhd.Hall.Reversal.Trials
import Mhd.Hall.Reversal.PanelMap

/-! Point and derivative samples miss a double-root perturbation. Test the
residual checker on a genuine trial with that perturbation added. -/

namespace Mhd.HallReversal.Graded

open Profile PanelPoly

private def ramp : Case := ⟨64, true, by decide⟩
private def sharp : Case := ⟨64, false, by decide⟩
private def first : Trial := sharp64Visible0.head (by decide)

private def addHidden : List ℤ → List ℤ
  | a :: b :: c :: d :: e :: f :: g :: rest =>
    let u : ℤ := 108 * grid
    a :: b :: (c + u) :: (d - 6*u) :: (e + 13*u) :: (f - 12*u) :: (g + 4*u) :: rest
  | xs => xs

private def altered : Trial := { first with jr := addHidden first.jr, mass := 10^14 }

private theorem hidden_eq (x : ℝ) :
    eval altered.jr x - eval first.jr x = 108 * x^2 * (1-x)^2 * (2*x-1)^2 := by
  change eval (addHidden first.jr) x - eval first.jr x = _
  generalize he : first.jr = l
  obtain ⟨a,b,c,d,e,f,g,rest,rfl⟩ :
      ∃ a b c d e f g rest, l = a :: b :: c :: d :: e :: f :: g :: rest := by
    subst l
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  simp only [addHidden, eval, grid]
  push_cast
  ring

/-- Equal field values and first derivatives at the ends and midpoint,
and exactly equal flux traces, hide a field discrepancy exceeding 0.9. -/
theorem hidden_between_probes :
    altered.start = first.start ∧ altered.finish = first.finish ∧
    (∀ x : ℝ, x = 0 ∨ x = 1/2 ∨ x = 1 →
      eval altered.jr x = eval first.jr x ∧ deriv (eval altered.jr) x = deriv (eval first.jr) x) ∧
    9/10 < eval altered.jr (1/4) - eval first.jr (1/4) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by rw [hidden_eq]; norm_num⟩
  intro x hx
  have h := ((holds_exact altered.jr).hasDerivAt x).sub ((holds_exact first.jr).hasDerivAt x)
  rw [show eval altered.jr - eval first.jr = _ from funext hidden_eq] at h
  have hd := h.deriv.symm
  have hpoly := (((((hasDerivAt_id' x).pow 2).const_mul (108:ℝ)).mul
    (((hasDerivAt_id' x).const_sub 1).pow 2)).mul
      ((((hasDerivAt_id' x).const_mul 2).sub_const 1).pow 2)).deriv
  have he := hd.trans hpoly
  apply And.intro <;> apply sub_eq_zero.mp
  · rw [hidden_eq]
    rcases hx with rfl | rfl | rfl <;> norm_num
  · rw [he]
    rcases hx with rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 8000 in
/-- Even a generous mass budget cannot mask a wrong differential equation. -/
theorem residual_rejects :
    9/10 < eval altered.jr (1/4) - eval first.jr (1/4) ∧
    panel sharp false 0 first = true ∧
    panel sharp false 0 altered = false ∧
    panel sharp false 0 { first with
      jr := first.jr.map (- ·), ji := first.ji.map (- ·),
      mass := 10^14 } = false ∧
    panel sharp false 0 { first with mass := 0 } = false ∧
    panel ⟨32, false, by decide⟩ false 0 first = false ∧
    panel ramp false 0 first = false := by
  refine ⟨hidden_between_probes.2.2.2, ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
/-- A skipped core changes the incoming trace. Repetition and reversal
violate strict ordering. A positive interval may still cross a corner. -/
theorem broken_chain_rejects :
    let t := ramp64Visible0.head (by decide)
    let next := ramp64Visible0[1]'(by decide)
    0 < pos ramp t.stop ∧ pos ramp t.stop < pos ramp next.stop ∧
    segment ramp false next.stop next.finish 0 t.start [t, next] = true ∧
    segment ramp false next.stop next.finish 0 t.start [next] = false ∧
    segment ramp false next.stop next.finish 0 t.start [t, t, next] = false ∧
    segment ramp false next.stop t.start 0 t.start [t, next] = false ∧
    next.start ≠ t.start ∧
    valid ramp t.stop t.stop = false ∧ valid ramp t.stop 0 = false ∧
    valid ramp 16383 16385 = false ∧ valid ramp 98303 98305 = false ∧
    valid sharp 0 32768 = false := by
  intro t next
  have h₁ := pos_lt (c := ramp) (i := 0) (j := t.stop) (by decide +kernel)
  have h₂ := pos_lt (c := ramp) (i := t.stop) (j := next.stop) (by decide +kernel)
  rw [pos_zero] at h₁
  refine ⟨h₁, h₂, ?_⟩
  decide +kernel

end Mhd.HallReversal.Graded
