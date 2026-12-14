import Mhd.NativeCt.NativeCt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Whole-cell flux transport on a unit periodic axial strip

The y-edge potential and the x-face flux share the lower-z anchor. A positive
unit velocity brings the previous layer to that anchor in one unit of time.
The integrated motional circulation uses the positive `u × B` convention of
`NativeCt.motion`, whose integer stencil returns twice the circulation.
-/

namespace Mhd.NativeFluxTransport

open HallAdjoint.Periodic (Wraps)
open scoped BigOperators

variable {I : Type*} {R : Type}

/-- The strip has one cell in each transverse direction. -/
def axial (s : Equiv.Perm I) : Wraps I where
  x := Equiv.refl _
  y := Equiv.refl _
  z := s
  xy := Commute.refl _
  xz := Commute.one_left _
  yz := Commute.one_left _

def yEdges [Zero R] (a : I → R) : NativeCt.Field I R := fun i ↦ (0, a i, 0)

def xFaces [Zero R] (b : I → R) : NativeCt.Field I R := fun i ↦ (b i, 0, 0)

def signedFace [Sub R] (s : Equiv.Perm I) (a : I → R) (i : I) : R := a i - a (s i)

/-- `true` denotes velocity +e_z and `false` denotes velocity −e_z. -/
def departure (s : Equiv.Perm I) (positive : Bool) : Equiv.Perm I :=
  if positive then s.symm else s

def speed [One R] [Neg R] (positive : Bool) : R := if positive then 1 else -1

def swept [Sub R] (s : Equiv.Perm I) (positive : Bool) (a : I → R) (i : I) : R :=
  a (departure s positive i) - a i

theorem curl_yEdges [CommRing R] (s : Equiv.Perm I) (a : I → R) :
    NativeCt.curl (axial s) (yEdges a) = xFaces (signedFace s a) := by
  funext i
  simp [NativeCt.curl, NativeCt.d, NativeCt.Field.ofComponents, NativeCt.Field.x,
    NativeCt.Field.y, NativeCt.Field.z, axial, yEdges, xFaces, signedFace]

theorem swept_face [AddCommGroup R] (s : Equiv.Perm I) (positive : Bool) (a : I → R) (i : I) :
    swept s positive a i = if positive then signedFace s a (s.symm i) else -signedFace s a i := by
  cases positive <;> simp [swept, departure, signedFace]

theorem departure_commutes (s : Equiv.Perm I) (positive : Bool) (i : I) :
    departure s positive (s i) = s (departure s positive i) := by
  cases positive <;> simp [departure]

/-- The supplied scalar is the local transverse field for this one product.
The velocity is spatially constant, so the two native samples coincide. -/
theorem motion_transverse [CommRing R] (s : Equiv.Perm I) (positive : Bool) (b : R) (i : I) :
    NativeCt.motion (axial s) (1, 1, 1) (b, 0, 0) (fun _ ↦ (0, 0, speed positive)) i =
      (0, 2 * (speed positive * b), 0) := by
  simp [NativeCt.motion, NativeCt.motionComponent, NativeCt.Field.ofComponents,
    NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z, NativeCt.scale, NativeCt.sumBackward]
  ring

/-- The oriented flux of the entire donor layer gives the native product
for one full-cell sweep. At each receiving edge the product uses that
layer's x-face flux as its scalar guide. -/
theorem motion_swept [CommRing R] (s : Equiv.Perm I) (positive : Bool) (a : I → R) (i : I) :
    NativeCt.motion (axial s) (1, 1, 1)
      ((if positive then signedFace s a (s.symm i) else signedFace s a i), 0, 0)
      (fun _ ↦ (0, 0, speed positive)) i = (0, 2 * swept s positive a i, 0) := by
  rw [motion_transverse, swept_face]
  cases positive <;> simp [speed]

/-- Time integral of the native positive-y product at a fixed axial edge.
The translating profile supplies the local transverse field at each time. -/
noncomputable def integratedVoltage (s : Equiv.Perm I) (positive : Bool) (i : I)
    (z : ℝ) (B : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (NativeCt.motion (axial s) (1, 1, 1) (B (z - speed positive * t), 0, 0)
      (fun _ ↦ (0, 0, speed positive)) i).2.1 / 2

/-- Integrate the native pointwise product along the trajectory at a fixed
edge for one unit of time. The guide argument is evaluated anew at each
translated position. Halving removes the native doubled velocity average. -/
theorem integrated_motion (s : Equiv.Perm I) (positive : Bool) (i : I) (z : ℝ)
    (A B : ℝ → ℝ) (hA : ∀ x, HasDerivAt A (-B x) x) (hB : Continuous B) :
    integratedVoltage s positive i z B = A (z - speed positive) - A z := by
  let v : ℝ := speed positive
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ A (z - v * t)) (v * B (z - v * t)) t := by
    have path : HasDerivAt (fun t : ℝ ↦ z - v * t) (-v) t :=
      (hasDerivAt_const_mul v).const_sub z
    rw [mul_comm v, ← neg_mul_neg (B _) v]
    exact (hA (z - v * t)).comp t path
  have hc : Continuous (fun t : ℝ ↦ v * B (z - v * t)) :=
    continuous_const.mul (hB.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ ↦ hd t) (hc.intervalIntegrable 0 1)
  simp only [v, mul_one, mul_zero, sub_zero] at ftc
  simpa only [integratedVoltage, motion_transverse, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using ftc

private theorem sample_next {n : ℕ} (A : ℝ → ℝ) (periodic : ∀ z, A (z + (n + 1 : ℝ)) = A z)
    (i : Fin (n + 1)) : A ((finRotate _ i).val : ℝ) = A ((i.val : ℝ) + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · subst i
    simpa only [Fin.val_last, Nat.cast_zero, zero_add] using (periodic 0).symm
  · simp

/-- For every periodic profile of period N, the integral equals the stored
potential difference at every site of the (1,1,N) grid in either direction,
including the wrap from 0 to N−1 or from N−1 to 0. -/
theorem periodic_integrated_swept {n : ℕ} (positive : Bool) (i : Fin (n + 1)) (A B : ℝ → ℝ)
    (hA : ∀ z, HasDerivAt A (-B z) z) (hB : Continuous B)
    (periodic : ∀ z, A (z + (n + 1 : ℝ)) = A z) :
    integratedVoltage (finRotate _) positive i i.val B =
      swept (finRotate _) positive (fun j ↦ A j.val) i := by
  rw [integrated_motion _ _ _ _ _ _ hA hB]
  unfold swept
  congr 1
  cases positive
  · change A ((i.val : ℝ) - -1) = A ((finRotate _ i).val : ℝ)
    rw [sub_neg_eq_add]
    exact (sample_next A periodic i).symm
  · change A ((i.val : ℝ) - 1) = A (((finRotate _).symm i).val : ℝ)
    have shifted (z : ℝ) : A ((z + (n + 1 : ℝ)) - 1) = A (z - 1) := by
      rw [show z + (n + 1 : ℝ) - 1 = (z - 1) + (n + 1) by ring, periodic]
    simpa only [Equiv.apply_symm_apply, add_sub_cancel_right] using
      sample_next (fun z ↦ A (z - 1)) shifted ((finRotate _).symm i)

/-- Endpoint differences of the potential and the swept circulation are
independent of a common constant in that endpoint's representative. -/
theorem signedFace_gauge [AddCommGroup R] (s : Equiv.Perm I) (a : I → R) (g : R) :
    signedFace s (fun i ↦ a i + g) = signedFace s a := by
  funext i
  simp [signedFace]

theorem swept_gauge [AddCommGroup R] (s : Equiv.Perm I) (positive : Bool) (a : I → R) (g : R) :
    swept s positive (fun i ↦ a i + g) = swept s positive a := by
  funext i
  simp [swept]

/-- A range is the difference between attained upper and lower extrema. -/
def HasRange [LE R] [Sub R] (a : I → R) (r : R) : Prop :=
  ∃ lo hi, (∀ i, a lo ≤ a i ∧ a i ≤ a hi) ∧ a hi - a lo = r

theorem exists_range [Fintype I] [Nonempty I] [LinearOrder R] [Sub R] (a : I → R) :
    ∃ r, HasRange a r := by
  obtain ⟨lo, _, hl⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  obtain ⟨hi, _, hh⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  exact ⟨_, lo, hi, fun i ↦ ⟨hl i (Finset.mem_univ _), hh i (Finset.mem_univ _)⟩, rfl⟩

theorem range_unique [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    {a : I → R} {r t : R} (hr : HasRange a r) (ht : HasRange a t) : r = t := by
  obtain ⟨lr, ur, br, rfl⟩ := hr
  obtain ⟨lt, ut, bt, rfl⟩ := ht
  exact le_antisymm (sub_le_sub (bt ur).2 (bt lr).1) (sub_le_sub (br ut).2 (br lt).1)

private theorem range_forward [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    (p : Equiv.Perm I) {a a' : I → R} {g r : R} (h : ∀ i, a' i = a (p i) + g)
    (hr : HasRange a r) : HasRange a' r := by
  obtain ⟨lo, hi, hb, hh⟩ := hr
  refine ⟨p.symm lo, p.symm hi, fun i ↦ ?_, ?_⟩
  · simpa only [h, Equiv.apply_symm_apply, add_le_add_iff_right] using hb (p i)
  · simpa only [h, Equiv.apply_symm_apply, add_sub_add_right_eq_sub] using hh

theorem range_shift [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    (p : Equiv.Perm I) {a a' : I → R} {g : R} (h : ∀ i, a' i = a (p i) + g) (r : R) :
    HasRange a' r ↔ HasRange a r := by
  have back (i : I) : a i = a' (p.symm i) + -g := by simp [h]
  exact ⟨range_forward p.symm back, range_forward p h⟩

def faceSquares [CommRing R] [Fintype I] (b : I → R) : R := ∑ i, b i ^ 2

/-- Unit spacing makes the native face Hodge the identity, so the physical
magnetic energy at unit permeability is one half the sum of flux squares. -/
noncomputable def magneticEnergy [Fintype I] (b : I → ℤ) : ℝ :=
  (NativeCt.pair (xFaces b) (NativeCt.hodge (1, 1, 1) (xFaces b)) : ℝ) / 2

theorem magneticEnergy_eq [Fintype I] (b : I → ℤ) : magneticEnergy b = ((faceSquares b : ℤ) : ℝ) / 2 := by
  simp [magneticEnergy, NativeCt.pair, NativeCt.hodge, NativeCt.axisScale, NativeCt.scale,
    NativeCt.Field.ofComponents, NativeCt.Field.x, NativeCt.Field.y, NativeCt.Field.z, xFaces,
    faceSquares, pow_two]

private theorem sum_signedFace [Fintype I] [AddCommGroup R] (s : Equiv.Perm I) (a : I → R) :
    (∑ i, signedFace s a i) = 0 := by
  simp only [signedFace, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]

/-- Conclusions for the supplied integer edge potentials, signed face fluxes,
and integrated edge circulation, including the wrapped seam. -/
structure Verified [Fintype I] (s : Equiv.Perm I) (positive : Bool) (a a' b b' m : I → ℤ) : Prop where
  beforeCurl : NativeCt.curl (axial s) (yEdges a) = xFaces b
  afterCurl : NativeCt.curl (axial s) (yEdges a') = xFaces b'
  voltage : m = swept s positive a
  voltageFaces : ∀ i, m i = if positive then b (s.symm i) else -(b i)
  labelShift : ∃ g, ∀ i, a' i = a (departure s positive i) + g
  fluxShift : ∀ i, b' i = b (departure s positive i)
  faraday : xFaces b' = xFaces b + NativeCt.curl (axial s) (yEdges m)
  closed : NativeCt.div (axial s) (xFaces b) = 0 ∧ NativeCt.div (axial s) (xFaces b') = 0
  period : (∑ i, b i) = 0 ∧ (∑ i, b' i) = 0
  range : ∀ r, HasRange a' r ↔ HasRange a r
  energy : faceSquares b' = faceSquares b
  physicalEnergy : magneticEnergy b' = magneticEnergy b

/-- Assemble the four scalar checks made at each admitted site into the native
cochain update and the endpoint invariants. The endpoint face word is supplied
independently of the endpoint potential. -/
theorem verified_endpoints [Fintype I] (s : Equiv.Perm I) (positive : Bool)
    (a a' b b' m : I → ℤ) (g : ℤ) (hb : ∀ i, b i = signedFace s a i)
    (hfar : ∀ i, b' i = b i + (m i - m (s i)))
    (hm : ∀ i, m i = swept s positive a i)
    (hg : ∀ i, a' i = a (departure s positive i) + g) : Verified s positive a a' b b' m := by
  have eshift (i : I) : b' i = b (departure s positive i) := by
    simp only [hfar, hb, hm, swept, signedFace, departure_commutes]
    abel
  have hb' (i : I) : b' i = signedFace s a' i := by
    simp only [eshift, hb, signedFace, hg, departure_commutes, add_sub_add_right_eq_sub]
  have cb := (curl_yEdges s a).trans (congrArg xFaces (funext hb).symm)
  have ca := (curl_yEdges s a').trans (congrArg xFaces (funext hb').symm)
  have he : faceSquares b' = faceSquares b := by
    simpa only [faceSquares, eshift] using Equiv.sum_comp (departure s positive) (fun i ↦ b i ^ 2)
  refine ⟨cb, ca, funext hm, ?_, ⟨g, hg⟩, eshift, ?_, ?_, ?_, range_shift _ hg, he, ?_⟩
  · intro i
    rw [hm, swept_face]
    simp only [hb]
  · rw [curl_yEdges]
    funext i
    simp [hfar, xFaces, signedFace]
  · rw [← cb, ← ca]
    exact ⟨NativeCt.div_curl .., NativeCt.div_curl ..⟩
  · simpa only [hb, hb'] using And.intro (sum_signedFace s a) (sum_signedFace s a')
  · rw [magneticEnergy_eq, magneticEnergy_eq, he]

/-- The admitted voltage word equals the doubled native product divided by
two, with the supplied x-flux of the donor layer as the local guide. -/
theorem Verified.native_motion [Fintype I] {s : Equiv.Perm I} {positive : Bool}
    {a a' b b' m : I → ℤ} (h : Verified s positive a a' b b' m) (i : I) :
    NativeCt.motion (axial s) (1, 1, 1) ((if positive then b (s.symm i) else b i), 0, 0)
      (fun _ ↦ (0, 0, speed positive)) i = (0, 2 * m i, 0) := by
  rw [motion_transverse, h.voltageFaces]
  cases positive <;> simp [speed]

/-- For every continuously differentiable periodic realization of the input samples, the admitted
integer circulation, measured in the same units, is its exact swept integral. -/
theorem Verified.integrated_voltage {n : ℕ} {positive : Bool}
    {a a' b b' m : Fin (n + 1) → ℤ} (h : Verified (finRotate _) positive a a' b b' m)
    (A B : ℝ → ℝ) (hA : ∀ z, HasDerivAt A (-B z) z) (hB : Continuous B)
    (periodic : ∀ z, A (z + (n + 1 : ℝ)) = A z) (samples : ∀ i, A i.val = (a i : ℝ))
    (i : Fin (n + 1)) : integratedVoltage (finRotate _) positive i i.val B = (m i : ℝ) := by
  rw [periodic_integrated_swept _ _ _ _ hA hB periodic, h.voltage]
  simp only [swept, samples, Int.cast_sub]

/-- The initial and final representatives may be changed independently.
The difference of the two added constants shifts the admitted gauge. -/
theorem Verified.independent_gauges [Fintype I] {s : Equiv.Perm I} {positive : Bool}
    {a a' b b' m : I → ℤ} (h : Verified s positive a a' b b' m) (g₀ g₁ : ℤ) :
    Verified s positive (fun i ↦ a i + g₀) (fun i ↦ a' i + g₁) b b' m := by
  obtain ⟨g, hg⟩ := h.labelShift
  apply verified_endpoints _ _ _ _ _ _ _ (g + g₁ - g₀)
  · intro i
    rw [signedFace_gauge]
    have hc := h.beforeCurl
    rw [curl_yEdges] at hc
    exact (congrArg (fun f : NativeCt.Field I ↦ (f i).1) hc).symm
  · intro i
    have hf := h.faraday
    rw [curl_yEdges] at hf
    exact congrArg (fun f : NativeCt.Field I ↦ (f i).1) hf
  · intro i
    rw [swept_gauge, h.voltage]
  · intro i
    rw [hg]
    abel

namespace Examples

open Matrix

abbrev Three := Fin 3 → ℤ
abbrev Five := Fin 5 → ℤ

/-- The three-layer impulse crosses the seam with either sign of velocity.
The endpoint representatives use a gauge offset of seven. -/
theorem three_positive :
    Verified (finRotate 3) true ![1, 0, 0] ![7, 8, 7] ![1, 0, -1] ![-1, 1, 0] ![-1, 1, 0] ∧
      HasRange (![7, 8, 7] : Three) 1 ∧ faceSquares (![-1, 1, 0] : Three) = 2 := by
  refine ⟨verified_endpoints _ _ _ _ _ _ _ 7 ?_ ?_ ?_ ?_, ?_, ?_⟩ <;>
    first | unfold HasRange; decide +kernel | decide +kernel

theorem three_negative :
    Verified (finRotate 3) false ![1, 0, 0] ![7, 7, 8] ![1, 0, -1] ![0, -1, 1] ![-1, 0, 1] ∧
      HasRange (![7, 7, 8] : Three) 1 ∧ faceSquares (![0, -1, 1] : Three) = 2 := by
  refine ⟨verified_endpoints _ _ _ _ _ _ _ 7 ?_ ?_ ?_ ?_, ?_, ?_⟩ <;>
    first | unfold HasRange; decide +kernel | decide +kernel

/-- A last-layer impulse translates to layer zero on five layers. -/
theorem five_positive :
    Verified (finRotate 5) true ![0, 0, 0, 0, 1] ![1, 0, 0, 0, 0] ![0, 0, 0, -1, 1]
      ![1, 0, 0, 0, -1] ![1, 0, 0, 0, -1] ∧ HasRange (![1, 0, 0, 0, 0] : Five) 1 ∧
      faceSquares (![1, 0, 0, 0, -1] : Five) = 2 := by
  refine ⟨verified_endpoints _ _ _ _ _ _ _ 0 ?_ ?_ ?_ ?_, ?_, ?_⟩ <;>
    first | unfold HasRange; decide +kernel | decide +kernel

/-- The centered implicit midpoint data are in units of 1/19. Averaging
the two adjacent faces at both endpoints supplies its own voltage. This
voltage satisfies signed Faraday and preserves energy, while the potential
range grows from 19 to 21 and the first swept voltage differs by 15. -/
theorem centered_three :
    let s := finRotate 3
    let a : Three := ![19, 0, 0]
    let c : Three := ![15, 10, -6]
    let b : Three := ![19, 0, -19]
    let bc : Three := ![5, 16, -21]
    let m : Three := ![-4, 10, -6]
    (∀ i, c i - a i = m i ∧ 4 * m i = b (s.symm i) + b i + bc (s.symm i) + bc i) ∧
      NativeCt.curl (axial s) (yEdges a) = xFaces b ∧
      NativeCt.curl (axial s) (yEdges c) = xFaces bc ∧
      xFaces bc = xFaces b + NativeCt.curl (axial s) (yEdges m) ∧
      faceSquares b = 722 ∧ faceSquares bc = faceSquares b ∧
      HasRange a 19 ∧ HasRange c 21 ∧ m 0 = -4 ∧ swept s true a 0 = -19 ∧
      ¬ Verified s true a c b bc m := by
  intro s a c b bc m
  have reject : ¬ Verified s true a c b bc m := by
    intro h
    have atZero := congrFun h.voltage 0
    change (-4 : ℤ) = -19 at atZero
    contradiction
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, reject⟩ <;>
    first | unfold HasRange; decide +kernel | decide +kernel

end Examples

/-- info: 'Mhd.NativeFluxTransport.motion_swept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms motion_swept

/-- info: 'Mhd.NativeFluxTransport.periodic_integrated_swept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms periodic_integrated_swept

/-- info: 'Mhd.NativeFluxTransport.exists_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_range

/-- info: 'Mhd.NativeFluxTransport.range_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms range_unique

/-- info: 'Mhd.NativeFluxTransport.magneticEnergy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms magneticEnergy_eq

/-- info: 'Mhd.NativeFluxTransport.verified_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verified_endpoints

/-- info: 'Mhd.NativeFluxTransport.Verified.native_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verified.native_motion

/-- info: 'Mhd.NativeFluxTransport.Verified.integrated_voltage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verified.integrated_voltage

/-- info: 'Mhd.NativeFluxTransport.Verified.independent_gauges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verified.independent_gauges

/-- info: 'Mhd.NativeFluxTransport.Examples.three_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.three_positive

/-- info: 'Mhd.NativeFluxTransport.Examples.three_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.three_negative

/-- info: 'Mhd.NativeFluxTransport.Examples.five_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.five_positive

/-- info: 'Mhd.NativeFluxTransport.Examples.centered_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Examples.centered_three

end Mhd.NativeFluxTransport
