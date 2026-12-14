import Navier.Analysis.ShearJetIntegral
import Navier.Analysis.ShearJetSound

/-! # From a jet certificate to the amplitude coefficient of the weak optimum -/

namespace Navier.Shear.Nonlinear.Fourier.Jet

open Set

set_option autoImplicit false
noncomputable section

private theorem eval_encode (ms : List Polynomial.Term) (T : ℝ) :
    eval (encode ms) T T = Polynomial.eval ms (Real.exp (-T)) T := by
  induction ms with
  | nil => simp [encode, Polynomial.eval]
  | cons m ms ih =>
    rw [encode, List.map_cons, eval_cons, ← encode, ih]
    simp [Polynomial.eval, Polynomial.Term.eval, Mon.eval, ← Real.exp_nat_mul]

theorem eval_target (T : ℝ) : eval target T T = numerator T := by
  rw [target, eval_append, eval_scale, eval_encode, eval_encode, numerator]
  simp [sub_eq_add_neg]

private theorem balance_sound {q : Poly} {v : Table} (h : balance q v = true) (T : ℝ) :
    eval q T T - eval q T 0 + eval (pairing v v) T 0 / 2 = numerator T := by
  have e := eval_zero h T T
  simp only [eval_append, eval_scale, eval_finish, eval_start, eval_target,
    Int.cast_neg, Int.cast_ofNat] at e
  linarith only [e]

variable {T : ℝ}

set_option maxRecDepth 4096 in
/-- The endpoint and residual tests determine the four trajectories even
outside the proposed supports. The final scalar test fixes their normalization. -/
theorem Certificate.identify (C : Certificate) (ok : C.check exactSymbol = true)
    (checks : ValidMargins) (ht : T ∈ Ioo (0.598 : ℝ) 0.7) :
    correction T = quartic T := by
  simp only [check, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨_, hp, hf, hb, hg, ha, hv, hq, hr⟩ := ok
  have hT := Ioo_subset_Icc_self ht
  let P := seed hT
  let f := P.free P.p
  let g := interaction hT false f f
  let v := interaction hT true f P.p
  have p_eq := sensor_sound hT hp
  have f_eq := primal_sound hT hf p_eq
  have g_eq : Represents C.g Complex.I g.val :=
    interaction_sound hT hg (forcing_sound hb f_eq f_eq)
  have a_eq := forcing_sound ha f_eq p_eq
  have v_eq : Represents C.v Complex.I v.val := interaction_sound hT hv a_eq
  have frozen := integrate hT f g P.p C.g C.a C.q g_eq a_eq hq
  have opt := gain hT v C.v v_eq
  have red := correction_reduction checks ht
  dsimp only at red
  have both := congrArg₂ (· + ·) frozen opt
  have eq := congrArg (· / G T) (both.trans (balance_sound hr T))
  unfold quartic
  exact red.trans eq

end
end Navier.Shear.Nonlinear.Fourier.Jet

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.Certificate.identify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.Certificate.identify
