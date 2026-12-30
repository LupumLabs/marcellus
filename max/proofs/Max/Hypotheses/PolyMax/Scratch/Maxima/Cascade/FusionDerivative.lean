import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionSolve

/-! # A nonsingular moment chart at the coalescing pole

Keep the radius independent of the displacement during differentiation.
The derivative in all variables except the displacement vanishes,
including the derivative with respect to the measured field value.
This permits imposing the merely Lipschitz radius constraint afterwards.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionDerivative

open Electrostatics Challenge.Record FusionData FusionRatio FusionSolve
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Point (n : ℕ) := Data n × Space × ℝ × Space

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}

def axis (n : ℕ) : Point n →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ Space (ℝ × Space)).comp (ContinuousLinearMap.snd ℝ (Data n) _)

def center (p : Fin n → Space) (q : Fin n → ℝ) : Point n := (base p q,0,0,0)

def fieldPart (i : Fin n) (z : Point n) :=
  rest z.1.1 z.1.2.1 i (z.1.1 i + z.2.1) - z.2.2.2

def term (i : Fin n) (z : Point n) :=
  drift z.1.2.2.1 (z.1.2.1 i) z.2.2.1 z.2.1 (fieldPart i z)

def scale (i : Fin n) (z : Point n) := ratio z.1.2.2.1 (term i z)

def coeff (i : Fin n) (z : Point n) := factor (scale i z) (term i z) (z.1.2.1 i)

def aux (i : Fin n) (z : Point n) := ((scale i z)^3*z.2.2.1^2) • fieldPart i z

def chart (i : Fin n) (z : Point n) := value z.1 i z.2.1 z.2.2.1 z.2.2.2

private theorem field_smooth (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    ContDiffAt ℝ 1 (fieldPart i) (center p q) := by
  let f := fun z : Point n => (z.1,z.1.1 i + z.2.1)
  have hf : ContDiffAt ℝ 1 f (center p q) := by unfold f; fun_prop
  have h := FusionData.smooth (p := p) (x := p i) (i := i)
    (fun _ ne => hp.ne (Ne.symm ne)) q
  rw [← show f (center p q) = (base p q,p i) by simp [f,center,base]] at h
  have hb : ContDiffAt ℝ 1 (fun z : Point n => z.2.2.2) (center p q) := by fun_prop
  exact (h.comp (f := f) (center p q) hf).sub hb

private theorem smooth (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    ContDiffAt ℝ 1 (coeff i) (center p q) ∧ ContDiffAt ℝ 1 (aux i) (center p q) := by
  have hG := field_smooth hp q i
  have hy : ContDiffAt ℝ 1 (fun z : Point n => z.2.1) (center p q) := by fun_prop
  have he : ContDiffAt ℝ 1 (fun z : Point n => z.1.2.2.1) (center p q) := by fun_prop
  have hq : ContDiffAt ℝ 1 (fun z : Point n => z.1.2.1 i) (center p q) := by fun_prop
  have hr : ContDiffAt ℝ 1 (fun z : Point n => z.2.2.1) (center p q) := by fun_prop
  have hH : ContDiffAt ℝ 1 (term i) (center p q) := by
    have h1 := hy.inner ℝ hG
    have h2 := hG.inner ℝ hG
    unfold term drift
    fun_prop
  have hs : ContDiffAt ℝ 1 (scale i) (center p q) := by
    have den := contDiffAt_const (c := (1:ℝ)) |>.add (he.mul hH)
    have div := (contDiffAt_const (c := (1:ℝ))).div den (by simp [center,base])
    exact (div.sqrt (by simp [center,base])).sqrt (by simp [center,base])
  have h0 : scale i (center p q) = 1 := by simp [scale,center,base,ratio]
  constructor
  · unfold coeff factor
    fun_prop (disch := norm_num [h0])
  · unfold aux
    fun_prop

theorem derivative (hp : Function.Injective p) (q : Fin n → ℝ) (i : Fin n) :
    HasStrictFDerivAt (chart i) ((-q i/2) • axis n) (center p q) := by
  obtain ⟨c,g⟩ := smooth hp q i
  have hr : ContDiffAt ℝ 1 (fun z : Point n => z.2.2.1) (center p q) := by fun_prop
  have ca := (c.hasStrictFDerivAt one_ne_zero).smul ((axis n).hasStrictFDerivAt)
  have rg := (hr.hasStrictFDerivAt one_ne_zero).smul (g.hasStrictFDerivAt one_ne_zero)
  have a : chart i = coeff i • ⇑(axis n) + (fun z : Point n => z.2.2.1) • aux i := by
    funext z
    change _ = coeff i z • z.2.1 + z.2.2.1 • aux i z
    unfold chart value demand coeff aux scale term fieldPart
    dsimp only
    rw [smul_smul]
    ring_nf
  have b : coeff i (center p q) = -q i/2 := by
    norm_num [coeff,factor,scale,term,center,base,ratio,drift]
    ring
  rw [a]
  have dy : axis n (center p q) = 0 := rfl
  have dg : aux i (center p q) = 0 := by simp [aux,center]
  simpa only [dy,dg,b,show (center p q).2.2.1 = 0 from rfl,zero_smul,
    ContinuousLinearMap.smulRight_zero,add_zero] using ca.add rg

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionDerivative
