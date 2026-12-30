import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Dipole
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Replacing a dipole by a nearby source while balancing both gradients

The four variables are two monopole coefficients and a displacement of a
positive unit source from the second mark. At zero the displaced source
cancels the charge −1 at that mark. If the gradient map has full rank,
its local inverse cancels the exact force from a small charge at c.
The derivative of the resulting paired jet is the prescribed dipole jet.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipole

open Jet Dipole Filter Topology
set_option autoImplicit false
noncomputable section

/-- Both the parameter space and the space of paired gradients. -/
abbrev W := V × V

def grad : Two →ₗ[ℝ] W where
  toFun J := (J.1.1,J.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A small source displacement combined with two small charges. -/
def step (x y a b : V) (u : W) : Two :=
  u.1.1 • source x y a + u.1.2 • source x y b +
    (source x y (b + u.2) - source x y b)

/-- Linearization of the displacement. -/
def linear (x y a b : V) (u : W) : Two :=
  u.1.1 • source x y a + u.1.2 • source x y b + dipole x y b u.2

def field (x y a b : V) (u : W) : W := grad (step x y a b u)

variable {x y a b c : V} {w : W}

@[simp] theorem step_zero (x y a b : V) : step x y a b 0 = 0 := by simp [step]

@[simp] theorem field_zero (x y a b : V) : field x y a b 0 = 0 := by simp [field]

theorem atom_smooth {d : V} (h : d ≠ 0) : ContDiffAt ℝ 1 atom d := by
  have r := radius_pos h
  have hs := pow_pos r 2
  rw [radius_sq] at hs
  have sm : ContDiffAt ℝ 1 radius d :=
    ContDiffAt.sqrt (by fun_prop) hs.ne'
  unfold atom outer
  fun_prop (disch := exact pow_ne_zero _ r.ne')

theorem step_smooth (bx : b ≠ x) (by' : b ≠ y) : ContDiffAt ℝ 1 (step x y a b) 0 := by
  have hs : ContDiffAt ℝ 1 (source x y) b :=
    ((atom_smooth (sub_ne_zero.mpr bx)).comp b (contDiffAt_id.sub contDiffAt_const)).prodMk
      ((atom_smooth (sub_ne_zero.mpr by')).comp b (contDiffAt_id.sub contDiffAt_const))
  have ht : ContDiffAt ℝ 1 (fun u : W => source x y (b + u.2)) 0 := by
    have hz : ContDiffAt ℝ 1 (source x y) (b + (0 : W).2) := by simpa
    exact hz.comp (f := fun u : W => b + u.2) 0 (by fun_prop)
  exact (((contDiffAt_id.fst.fst.smul contDiffAt_const).add
    (contDiffAt_id.fst.snd.smul contDiffAt_const)).add (ht.sub contDiffAt_const))

theorem derivative (bx : b ≠ x) (by' : b ≠ y) (u : W) :
    fderiv ℝ (step x y a b) 0 u = linear x y a b u := by
  have hs : HasFDerivAt (step x y a b) (fderiv ℝ (step x y a b) 0) ((0 : ℝ) • u) := by
    rw [zero_smul]
    exact ((step_smooth bx by').differentiableAt one_ne_zero).hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  apply (hs.comp_hasDerivAt 0 h).unique
  have ht (r : ℝ) (s : Two) :
      HasDerivAt (fun t : ℝ => (t * r) • s) (r • s) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const r).smul_const s
  exact ((ht _ _).add (ht _ _)).add ((deriv_source bx by' u.2).sub_const _)

theorem field_smooth (bx : b ≠ x) (by' : b ≠ y) : ContDiffAt ℝ 1 (field x y a b) 0 :=
  grad.toContinuousLinearMap.contDiff.contDiffAt.comp 0 (step_smooth bx by')

theorem derivative_field (bx : b ≠ x) (by' : b ≠ y) (u : W) :
    fderiv ℝ (field x y a b) 0 u = grad (linear x y a b u) := by
  have hd := ((step_smooth (a := a) bx by').differentiableAt one_ne_zero).hasFDerivAt
  have eq := (grad.toContinuousLinearMap.hasFDerivAt.comp 0 hd).fderiv
  change fderiv ℝ (grad.toContinuousLinearMap ∘ step x y a b) 0 u = _
  rw [eq,ContinuousLinearMap.comp_apply,derivative bx by']
  rfl

/-- The nonlinear force map has a locally balanced solution with derivative w. -/
theorem curve (bx : b ≠ x) (by' : b ≠ y)
    (inj : Function.Injective (fun u => grad (linear x y a b u)))
    (balance : grad (linear x y a b w + source x y c) = 0) :
    ∃ g : ℝ → W, g 0 = 0 ∧ HasDerivAt g w 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), field x y a b (g t) + t • grad (source x y c) = 0 := by
  let F := field x y a b
  let A := fderiv ℝ F 0
  have da (u : W) : A u = grad (linear x y a b u) := derivative_field bx by' u
  have hn : Function.Injective A.toLinearMap := by
    intro s t h
    exact inj ((da s).symm.trans (h.trans (da t)))
  let L := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hn, LinearMap.injective_iff_surjective.mp hn⟩).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt F (L : W →L[ℝ] W) 0 :=
    (field_smooth bx by').hasStrictFDerivAt one_ne_zero
  let G := hf.localInverse F L 0
  have zero : F 0 = 0 := field_zero _ _ _ _
  have inv : G 0 = 0 := by
    simpa only [zero] using hf.localInverse_apply_image
  have he : HasFDerivAt G (L.symm : W →L[ℝ] W) 0 := by
    simpa only [zero] using hf.to_localInverse.hasFDerivAt
  let line (t : ℝ) := t • L w
  have dl : HasDerivAt line (L w) 0 := by
    simpa [line] using (hasDerivAt_id' (0 : ℝ)).smul_const (L w)
  have l0 : line 0 = 0 := zero_smul _ _
  have lim : Tendsto line (𝓝 0) (𝓝 (F 0)) := by
    rw [zero,← l0]
    exact dl.continuousAt.tendsto
  refine ⟨G ∘ line, by rw [Function.comp_apply,l0,inv], ?_, ?_⟩
  · have at0 : HasFDerivAt G (L.symm : W →L[ℝ] W) (line 0) := l0.symm ▸ he
    simpa using at0.comp_hasDerivAt 0 dl
  have eq : L w + grad (source x y c) = 0 := by
    change A w + _ = _
    rw [da,← map_add,balance]
  filter_upwards [lim.eventually hf.eventually_right_inverse] with t ht
  change F (G (line t)) + _ = 0
  rw [ht, show line t = t • L w from rfl,← smul_add,eq,smul_zero]

/-- Normalized jets converge to the balanced monopole and dipole data. -/
theorem limit (bx : b ≠ x) (by' : b ≠ y) {g : ℝ → W} (zero : g 0 = 0)
    (hd : HasDerivAt g w 0) :
    Tendsto (fun t => t⁻¹ • step x y a b (g t) + source x y c) (𝓝[>] 0)
      (𝓝 (linear x y a b w + source x y c)) := by
  have hs : HasFDerivAt (step x y a b) (fderiv ℝ (step x y a b) 0) (g 0) := by
    rw [zero]
    exact ((step_smooth bx by').differentiableAt one_ne_zero).hasFDerivAt
  have lim := (hs.comp_hasDerivAt 0 hd).tendsto_slope_zero_right
  simp only [Function.comp_apply,zero_add,zero,step_zero,sub_zero,derivative bx by'] at lim
  exact lim.add tendsto_const_nhds

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallDipole
