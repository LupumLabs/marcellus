import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeExamples

/-! # No fixed half-plane of gradient coefficients suffices

For every nonzero test vector there is a straddling pair of marks for
which a dual certificate exists, and every such certificate evaluates
strictly negatively on the given vector in the first gradient slot.
Only four pairs are needed. This rules out a uniform normalization
requiring that evaluation to be nonnegative. It leaves S1 open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeHalfPlane

open Jet ModeCanonical ModeSlope ModeChord ModeQuadrants ModeExamples
open Exclusion Cone Angular Module

set_option autoImplicit false
noncomputable section

def flip (W : Weights) : Weights := ⟨W.m,-W.n,W.a,-W.b,W.c,W.u,-W.v,W.w⟩

variable {p q r s a b : ℝ} {W : Weights}

theorem reflection (W : Weights) (x y : ℝ) :
    kernel (flip W) (-x) (-y) = kernel W x y := by
  have rev : ∀ x, R (-x) = R x := fun x => by simp [R,radius]
  unfold kernel chord left right force blockValue flip
  dsimp only
  rw [rev,rev,show -x - -y = -(x - y) by ring, div_neg]
  ring

theorem reflect (h : Support W p q r s) : Support (flip W) (-p) (-q) (-r) (-s) := by
  refine ⟨?_,(reflection W p q).trans h.first,(reflection W r s).trans h.second,?_⟩
  · intro eq
    apply h.ne
    simpa only [vector, flip, funext_iff, Fin.forall_fin_succ, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, neg_eq_zero] using eq
  intro x y ne
  have he := reflection W (-x) (-y)
  rw [neg_neg,neg_neg] at he
  rw [he]
  exact h.all (-x) (-y) (neg_injective.ne ne)

/-- An attainable support cone on which the chosen gradient evaluation
is strictly negative, for a downward test vector. -/
theorem below (hb : b ≤ 0) (ne : a ≠ 0 ∨ b ≠ 0) :
    ∃ q, (q = 3/4 ∨ q = 12/5) ∧ (∃ U, Pair q U) ∧
      ∀ U, Pair q U → a * U.m + b * U.n < 0 := by
  rcases lt_trichotomy a 0 with h | h | h
  · refine ⟨_,Or.inr rfl,⟨_,East.support⟩,fun U g =>
      add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos h (east g).1)
        (mul_nonpos_of_nonpos_of_nonneg hb (east g).2.le)⟩
  · have lt := hb.lt_of_ne (ne.resolve_left (not_not.mpr h))
    refine ⟨_,Or.inl rfl,⟨_,West.support⟩,fun U g => ?_⟩
    simpa [h] using mul_neg_of_neg_of_pos lt (west g).2
  exact ⟨_,Or.inl rfl,⟨_,West.support⟩,fun U g =>
    add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (west g).1)
      (mul_nonpos_of_nonpos_of_nonneg hb (west g).2.le)⟩

def Choice (a b p q r s : ℝ) : Prop :=
  p ≠ q ∧ r ≠ s ∧ (p - r) * (q - s) < 0 ∧ (∃ W, Support W p q r s) ∧
    ∀ W, Support W p q r s → a * W.m + b * W.n < 0

theorem below_example (hb : b ≤ 0) (ne : a ≠ 0 ∨ b ≠ 0) : ∃ p q r s, Choice a b p q r s := by
  obtain ⟨q,h,g,u⟩ := below hb ne
  refine ⟨0,q,4/3,7/24,?_,by norm_num,?_,g,u⟩ <;> rcases h with rfl | rfl <;> norm_num

theorem universal (ne : a ≠ 0 ∨ b ≠ 0) : ∃ p q r s, Choice a b p q r s := by
  rcases le_total b 0 with hb | hb
  · exact below_example hb ne
  obtain ⟨p,q,r,s,h,g,str,⟨W,u⟩,v⟩ :=
    below_example (neg_nonpos.mpr hb) (a := a) (by simpa using ne)
  refine ⟨-p,-q,-r,-s,neg_injective.ne h,neg_injective.ne g,?_,⟨_,reflect u⟩,?_⟩
  · nlinarith
  intro U hu
  have hv := v (flip U) (by simpa only [neg_neg] using reflect hu)
  simpa [flip] using hv

/-- The obstruction applies to the original linear form on paired jets,
with no coordinates or slope parameters in the conclusion. -/
theorem no_fixed_half_plane (d : V) (hd : d ≠ 0) :
    ∃ A B : V, A ≠ B ∧ Opposite A B 0 e ∧
      (∃ L : Dual ℝ Two, Certificate 0 e A B L) ∧
      ∀ L : Dual ℝ Two, Certificate 0 e A B L → L ((d,0),0) < 0 := by
  have nz : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra! eq
    exact hd (Prod.ext eq.1 eq.2)
  obtain ⟨p,q,r,s,h,g,str,⟨W,u⟩,v⟩ := universal nz
  obtain ⟨ne,opp⟩ := (opposite h g).mp str
  refine ⟨_,_,ne,opp,⟨_,(support_iff h g).mp u⟩,?_⟩
  intro L cert
  obtain ⟨w,rfl⟩ := TrustBasis.realize (d := e) (by simp [e])
    (Far.uniform_zero (Limits.extend cert))
  have le := v _ ((support_iff h g).mpr cert)
  simp [test, e, dot, cross, twist]
  linarith only [le]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeHalfPlane
