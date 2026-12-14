import Navier.Analysis.ShearJetModel
import Navier.Analysis.ShearJetScalar
import Navier.Analysis.ShearFourierBranch
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Vector interpretation of the finite shear jet

A common complex phase distinguishes the real linear modes from the
imaginary quadratic modes. The projection deletes the zero mode.
-/

namespace Navier.Shear.Nonlinear.Fourier.Jet

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

namespace V

def val (a : V) (c : ℂ) (T t : ℝ) : Vec :=
  !₂[c * (eval a.x T t : ℂ), c * (eval a.y T t : ℂ), c * (eval a.z T t : ℂ)]

theorem val_zero (c : ℂ) (T t : ℝ) : (0 : V).val c T t = 0 := by
  change (V.mk [] [] []).val c T t = _
  ext i
  fin_cases i <;> simp [val]

theorem val_add (a b : V) (c : ℂ) (T t : ℝ) :
    (a + b).val c T t = a.val c T t + b.val c T t := by
  change (V.mk (a.x ++ b.x) (a.y ++ b.y) (a.z ++ b.z)).val c T t = _
  ext i
  fin_cases i <;> simp [val, eval_append, mul_add]

theorem val_scale (a : V) (n : ℤ) (c : ℂ) (T t : ℝ) :
    (a.map (scale n)).val c T t = (n : ℝ) • a.val c T t := by
  ext i
  fin_cases i <;> simp [val, map, eval_scale, Complex.real_smul, mul_left_comm]

theorem val_same {a b : V} (h : a.same b = true) (c : ℂ) (T t : ℝ) :
    a.val c T t = b.val c T t := by
  have eq {p q : Poly} (hh : zero (p ++ scale (-1) q) = true) : eval p T t = eval q T t := by
    simpa [eval_append, eval_scale, ← sub_eq_add_neg, sub_eq_zero] using eval_zero hh T t
  simp only [same, Bool.and_eq_true] at h
  rw [val, val, eq h.1.1, eq h.1.2, eq h.2]

theorem val_start (a : V) (c : ℂ) (T t : ℝ) :
    (a.map start).val c T t = a.val c T 0 := by
  simp only [map, val, eval_start]

theorem val_finish (a : V) (c : ℂ) (T : ℝ) :
    (a.map finish).val c T T = a.val c T T := by
  simp only [map, val, eval_finish]

theorem val_diff (a : V) (c : ℂ) (T t : ℝ) :
    HasDerivAt (a.val c T) ((a.map diff).val c T t) t := by
  have hd : HasDerivAt (fun s => (a.val c T s).ofLp) ((a.map diff).val c T t).ofLp t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (eval_diff a.x T t).ofReal_comp.const_mul c
    · exact (eval_diff a.y T t).ofReal_comp.const_mul c
    · exact (eval_diff a.z T t).ofReal_comp.const_mul c
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t hd

theorem val_dot (a b : V) (T t : ℝ) :
    eval (a.dot b) T t = ⟪a.val Complex.I T t, b.val Complex.I T t⟫_ℝ := by
  simp [dot, eval_append, eval_mul, PiLp.inner_apply, Fin.sum_univ_three, val,
    real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

end V

theorem symbol_rate (k : K) : ((symbol k).rate : ℝ) = d k := by
  simp [symbol, d, sq, add_comm]

private theorem eval_divide (n : ℕ) (p : Poly) (T t : ℝ) :
    eval (divide n p) T t = eval p T t / n := by
  induction p with
  | nil => simp [divide]
  | cons m p ih =>
    rw [divide, List.map_cons, eval_cons, ← divide, ih, eval_cons, add_div]
    simp only [Mon.eval, Nat.cast_mul, div_mul_eq_div_div]
    ring

theorem val_project (k : K) (a : V) (c : ℂ) (T t : ℝ) :
    (project (symbol k) a).val c T t = proj k (a.val c T t) := by
  by_cases hk : k = 0
  · simp [hk, project, symbol, V.val_zero]
  have hd := zero_lt_one.trans_le (d_ge hk)
  have hr : 0 < (symbol k).rate := by
    rw [← symbol_rate] at hd
    exact_mod_cast hd
  have hn : ((symbol k).rate.toNat : ℝ) = d k := by
    rw [← symbol_rate]
    exact_mod_cast Int.toNat_of_nonneg hr.le
  have hne := Complex.ofReal_ne_zero.mpr hd.ne'
  rw [project, if_neg (by simp [hr.ne']), proj_apply hk]
  ext i
  fin_cases i <;>
    simp [V.val, eval_divide, eval_append, eval_scale, hn, freq, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply] <;>
    field_simp [hne] <;>
    simp [symbol, d] <;> ring_nf <;> simp

theorem val_shear (k : K) (b : Bool) (a : V) (c : ℂ) (T t : ℝ) :
    (shear (symbol k) b a).val c T t = edge b k (a.val c T t) := by
  rw [shear, val_project]
  cases b <;> simp only [edge_false, edge_true, Bool.false_eq_true, ↓reduceIte] <;>
    congr 1 <;> ext i <;>
    fin_cases i <;> simp [V.val, eval_scale, Complex.real_smul] <;> ring

theorem val_triad (b : Bool) (l m : K) (u v : V) (T t : ℝ) :
    (triad b l m u v).val Complex.I T t =
      (if b then Amode l m else Bmode l m) (u.val 1 T t) (v.val 1 T t) := by
  cases b <;> simp only [triad, Bool.false_eq_true, ↓reduceIte, V.val_add,
    Bmode_apply, Amode_apply] <;> ext i <;> fin_cases i <;>
    simp [V.val, V.map, V.dot, eval_scale, eval_append, eval_mul, pair, freq,
      Fin.sum_univ_three] <;> ring

end
end Navier.Shear.Nonlinear.Fourier.Jet

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.V.val_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.V.val_zero

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.V.val_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.V.val_add

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.V.val_scale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.V.val_scale

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.V.val_same' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.V.val_same

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.V.val_start' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.V.val_start

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.V.val_finish' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.V.val_finish

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.V.val_diff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.V.val_diff

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.V.val_dot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.V.val_dot

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.symbol_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.symbol_rate

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.val_project' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.val_project

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.val_shear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.val_shear

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.val_triad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.val_triad
