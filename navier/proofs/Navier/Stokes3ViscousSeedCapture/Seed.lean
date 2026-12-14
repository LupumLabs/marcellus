import Navier.Stokes3ViscousSeedCapture.Funs
import Navier.Stokes3PressureStepCapture.Pressure
import Navier.Stokes3RowComposeCapture.Compose

/-! Exact source contact for the normalized viscous seed in all three components. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscousSeedCapture.cartesian.stokes3.certificate.observation.row
open Navier.Stokes3ProjectionBoxCapture (Row Frequency Endpoints word endpoint boxBound encloses rowPart)
open NavierStokes3PressureFoldCapture (ComplexRow Indices modeOf scaleOf rowBound rowBox)
open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase

namespace NavierStokes3ViscousSeedCapture

set_option autoImplicit false
abbrev Viscosity := Array I64 2#usize
abbrev Component := Array I128 4#usize

private theorem scaled_same : kernel.scaled =
    NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.scaled := rfl

private theorem word_read {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (j : Fin n.val) (same : i.val = j.val) : Array.index_usize a i = ok (word a j) := by
  have inside : i.val < a.length := by
    change i.val < a.val.length
    rw [a.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec a i inside)
  refine called.trans (congrArg ok ?_)
  unfold word
  rw [value]
  congr

private theorem endpoint_read (x : Endpoints) (i : Usize) (j : Fin 2) (same : i.val = j.val) :
    Array.index_usize x i = ok (endpoint x j) := word_read x i j same

private theorem add128 (x y : I128) (fit : IScalar.inBounds .I128 (x.val + y.val)) :
    ∃ out, x + y = ok out ∧ out.val = x.val + y.val :=
  spec_imp_exists (IScalar.add_spec (by rw [IScalar.min]; exact fit.1) (by rw [IScalar.max]; omega))

private theorem word_fit {v B : Int} (h : |v| ≤ B) (room : B < (2 : Int)^127) :
    IScalar.inBounds .I128 v := by
  have bounds := abs_le.mp h
  have lower : I128.min ≤ v := by rw [I128.min_eq]; linarith [bounds.1]
  have upper : v ≤ I128.max := by rw [I128.max_eq]; omega
  unfold IScalar.inBounds
  change -(2 : Int)^127 ≤ v ∧ v < (2 : Int)^127
  rw [I128.min_eq] at lower
  rw [I128.max_eq] at upper
  exact ⟨lower, by omega⟩

private theorem scale_bound {v g C : Int} (hv : |v| ≤ C) :
    |v * g| ≤ C * |g| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

private theorem scale_box (x : Endpoints) (g : I128) {C : Int} (h : boxBound x C)
    (room : C * |g.val| < (2 : Int)^127) :
    ∃ out, kernel.scaled x g = ok out ∧ boxBound out (C * |g.val|) ∧
      ∀ r, encloses x r → encloses out (r * g.val) := by
  have loFit := word_fit (scale_bound (g := g.val) h.1) room
  have hiFit := word_fit (scale_bound (g := g.val) h.2) room
  rw [scaled_same]
  obtain ⟨out, called, lo, hi⟩ :=
    Navier.Stokes3RowIntervalCapture.scaled_returns x g loFit hiFit
  refine ⟨out, called, ?_, ?_⟩
  · unfold boxBound
    rw [lo, hi]
    split <;> exact ⟨scale_bound (by first | exact h.1 | exact h.2),
      scale_bound (by first | exact h.1 | exact h.2)⟩
  · intro r hr
    obtain ⟨out', called', h'⟩ :=
      Navier.Stokes3RowIntervalCapture.scaled_encloses x g loFit hiFit hr.1 hr.2
    have same : out' = out := Result.ok.inj (called'.symm.trans called)
    rw [same] at h'
    exact h'

private theorem product_same : kernel.product =
    NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row.kernel.product := rfl

private theorem rounded_same : kernel.rounded =
    NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.rounded := by
  unfold kernel.rounded NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.rounded
  unfold kernel.ceil_shift NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.ceil_shift
  rw [kernel.FRACTION, NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.FRACTION]

private abbrev q48 : ℤ := 2^48
private abbrev valueCap : ℤ := 2^56
private abbrev freqCap : ℤ := 2^20
private abbrev seedCap : ℤ := 2^77

/-- The exact signed widening used by the emitted viscosity path. -/
def viscosityBox (v : Viscosity) : Endpoints :=
  Array.make 2#usize [core.convert.num.FromI128I64.from (word v (0 : Fin 2)),
    core.convert.num.FromI128I64.from (word v (1 : Fin 2))]

private theorem viscosityBox_hasCap (v : Viscosity)
    (cap : ∀ j : Fin 2, |(word v j).val| ≤ valueCap) :
    boxBound (viscosityBox v) valueCap := by
  constructor
  · change |(core.convert.num.FromI128I64.from (word v (0 : Fin 2))).val| ≤ valueCap
    simpa only [core.convert.num.FromI128I64.from_val_eq] using cap 0
  · change |(core.convert.num.FromI128I64.from (word v (1 : Fin 2))).val| ≤ valueCap
    simpa only [core.convert.num.FromI128I64.from_val_eq] using cap 1

private theorem rounded_box (x : Endpoints) (h : boxBound x (valueCap * q48)) :
    ∃ y, kernel.rounded x = ok y ∧ boxBound y valueCap ∧
      ∀ t, encloses x t → encloses y (t / ((2 : ℝ)^48)) := by
  rw [rounded_same]
  have safe : I128.min < (endpoint x 1).val := by
    have lo := (abs_le.mp h.2).1
    rw [I128.min_eq]
    norm_num at lo ⊢
    omega
  obtain ⟨y, call, lo, hi⟩ := Navier.Stokes3RowIntervalCapture.rounded_returns x safe
  have positive : 0 < q48 := by decide
  have floor_cap (z : ℤ) (hz : |z| ≤ valueCap * q48) : |z/q48| ≤ valueCap := by
    obtain ⟨lower, upper⟩ := abs_le.mp hz
    exact abs_le.mpr ⟨Int.le_ediv_of_mul_le positive (by rw [neg_mul]; exact lower),
      Int.ediv_le_of_le_mul positive upper⟩
  refine ⟨y, call, ?_, ?_⟩
  · constructor
    · rw [lo]
      exact floor_cap _ h.1
    · rw [hi, abs_neg]
      exact floor_cap _ (by rw [abs_neg]; exact h.2)
  · intro t ht
    obtain ⟨y', call', lower, upper⟩ :=
      Navier.Stokes3RowIntervalCapture.rounded_encloses x safe ht.1 ht.2
    have same : y' = y := Result.ok.inj (call'.symm.trans call)
    rw [same] at lower upper
    exact ⟨lower, upper⟩

private theorem q48_mul_encloses (v s : Endpoints)
    (hv : boxBound v valueCap) (hs : boxBound s q48) :
    ∃ product scale, kernel.product v s = ok product ∧ kernel.rounded product = ok scale ∧
      boxBound scale valueCap ∧
      ∀ r t : ℝ, encloses v ((2 : ℝ)^48 * r) → encloses s ((2 : ℝ)^48 * t) →
        encloses scale ((2 : ℝ)^48 * (r*t)) := by
  obtain ⟨p, pCall, pBound, hp⟩ := Navier.Stokes3PressureStepCapture.product_box v s hv hs (by decide)
  rw [← product_same] at pCall
  obtain ⟨scale, call, bound, hScale⟩ := rounded_box p pBound
  refine ⟨p, scale, pCall, call, bound, ?_⟩
  intro r t hr ht
  have enclosure := hScale _ (hp _ _ hr ht)
  have pos : (2 : ℝ)^48 ≠ 0 := by positivity
  have eq : (2 : ℝ)^48 * r * ((2 : ℝ)^48 * t) / (2 : ℝ)^48 = (2 : ℝ)^48 * (r*t) := by
    apply (div_eq_iff pos).mpr
    ring
  rwa [eq] at enclosure

private def factor (k i a : Usize) (ga gi : I128) : ℤ :=
  (if k = i then ga.val else 0) + (if k = a then gi.val else 0)

private def imaginaryBox (x : Component) : Endpoints :=
  Array.make 2#usize [word x (2 : Fin 4), word x (3 : Fin 4)]

private def realBox (x : Component) : Endpoints :=
  Array.make 2#usize [word x (0 : Fin 4), word x (1 : Fin 4)]

private theorem component_returns (scale : Endpoints) (k i a : Usize) (ga gi : I128)
    (scaleFit : boxBound scale valueCap) (gaFit : |ga.val| ≤ freqCap) (giFit : |gi.val| ≤ freqCap) :
    ∃ out, kernel.viscous_component scale k i a ga gi = ok out ∧
      (∀ j : Fin 4, |(word out j).val| ≤ seedCap) ∧
      word out (0 : Fin 4) = 0#i128 ∧ word out (1 : Fin 4) = 0#i128 ∧
      ∀ u : ℝ, encloses scale u → encloses (imaginaryBox out) (u * factor k i a ga gi) := by
  let first := if k = i then ga else 0#i128
  let second := if k = a then gi else 0#i128
  have firstFit : |first.val| ≤ freqCap := by
    unfold first
    split
    · exact gaFit
    · decide
  have secondFit : |second.val| ≤ freqCap := by
    unfold second
    split
    · exact giFit
    · decide
  have totalFit : |first.val + second.val| ≤ 2 * freqCap := by
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨w, wCall, wVal⟩ := add128 first second (word_fit totalFit (by decide))
  have wMeaning : w.val = factor k i a ga gi := by
    rw [wVal]
    unfold first second factor
    split <;> split <;> rfl
  have room : valueCap * |w.val| ≤ seedCap := by
    rw [wVal]
    exact (mul_le_mul_of_nonneg_left totalFit (by decide)).trans (by decide)
  obtain ⟨im, imCall, imBound, imExact⟩ := scale_box scale w scaleFit (room.trans_lt (by decide))
  let out := Array.make 4#usize [0#i128, 0#i128, endpoint im 0, endpoint im 1]
  refine ⟨out, ?_, ?_, rfl, rfl, ?_⟩
  · have firstCall : (if k = i then ok ga else ok 0#i128) = ok first := by
      unfold first
      split <;> rfl
    have secondCall : (if k = a then ok gi else ok 0#i128) = ok second := by
      unfold second
      split <;> rfl
    simp only [kernel.viscous_component, firstCall, secondCall, bind_tc_ok, wCall, imCall,
      endpoint_read im 0#usize 0 rfl, endpoint_read im 1#usize 1 rfl, out]
  · intro j
    fin_cases j
    · change (0 : ℤ) ≤ seedCap; decide
    · change (0 : ℤ) ≤ seedCap; decide
    · exact imBound.1.trans room
    · exact imBound.2.trans room
  · intro u hu
    have splitEq : imaginaryBox out = im := by
      apply Subtype.ext
      change [endpoint im 0, endpoint im 1] = im.val
      have len : im.val.length = 2 := im.length_eq
      rcases he : im.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · simp [he] at len
      · simp [he] at len
      · simp [endpoint, Navier.Stokes3RowIntervalCapture.endpoint, he]
      · simp [he] at len
    rw [splitEq, ← wMeaning]
    exact imExact _ hu

/-- Normalized analytic viscous term of the row, with the physical patch
phase, sign and area factored out as in HeatRowPhase.row_factor. -/
noncomputable def viscousRow (V S : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (a i : Fin 3) : ComplexRow :=
  (Complex.I * (V : ℂ) * (S : ℂ)) •
    ((w a : ℂ) • EuclideanSpace.single i 1 + (w i : ℂ) • EuclideanSpace.single a 1)

private theorem viscous_coordinates (V S : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (a i k : Fin 3) :
    (viscousRow V S w a i k).re = 0 ∧
      (viscousRow V S w a i k).im = V * S * ((if k = i then w a else 0) + (if k = a then w i else 0)) := by
  have select (j : Fin 3) (z : ℝ) :
      ((if k = j then z else 0 : ℝ) : ℂ) = (z : ℂ) * (EuclideanSpace.single j 1 : ComplexRow) k := by
    rw [PiLp.single_apply]
    by_cases h : k = j
    · simp [h]
    · simp [h]
  have sum : (w a : ℂ) * (EuclideanSpace.single i 1 : ComplexRow) k +
      (w i : ℂ) * (EuclideanSpace.single a 1 : ComplexRow) k =
      ((((if k = i then w a else 0) + (if k = a then w i else 0)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, select, select]
  unfold viscousRow
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sum]
  simp [Complex.mul_re, Complex.mul_im, mul_assoc]

private theorem sameAxis {j j' : Usize} {k k' : Fin 3}
    (h : j.val = k.val) (h' : j'.val = k'.val) :
    j = j' ↔ k = k' := by
  constructor
  · intro eq
    apply Fin.ext
    rw [← h, ← h', eq]
  · intro eq
    apply UScalar.val_eq_imp
    rw [h, h', eq]

private theorem row_part_eq (out : Row) (lo hi : Fin 4) (j : Fin 3) :
    word (rowPart out lo hi) j =
      Array.make 2#usize [word (word out j) lo, word (word out j) hi] := by
  fin_cases j <;> rfl

/-- The emitted viscous seed succeeds and encloses the exact normalized term
for every checked normal or tangential component. It returns two literal
zero real endpoints per component and a cap of 2^77 on all twelve words. -/
theorem viscous_seed_encloses (a i : Usize) (af ic : Fin 3)
    (aValue : a.val = af.val) (iValue : i.val = ic.val)
    (g : Frequency) (gCap : ∀ j : Fin 3, |(word g j).val| ≤ (2 : ℤ)^20)
    (viscous : Viscosity) (sinc : Endpoints)
    (viscCap : ∀ j : Fin 2, |(word viscous j).val| ≤ (2 : ℤ)^56)
    (sincCap : boxBound sinc ((2 : ℤ)^48))
    (V S : ℝ) (hV : encloses (viscosityBox viscous) ((2 : ℝ)^48 * V))
    (hS : encloses sinc ((2 : ℝ)^48 * S))
    (w : EuclideanSpace ℝ (Fin 3))
    (waveMeaning : ∀ j : Fin 3, ((word g j).val : ℝ) = w j) :
    ∃ out, kernel.viscous_seed a i g viscous sinc = ok out ∧
      rowBound out ((2 : ℤ)^77) ∧
      (∀ j : Fin 3, word (word out j) (0 : Fin 4) = 0#i128 ∧
        word (word out j) (1 : Fin 4) = 0#i128) ∧
      rowBox out (viscousRow V S w af ic) := by
  let ga := word g af
  let gi := word g ic
  obtain ⟨product, scale, productCall, scaleCall, scaleFit, scaleMeaning⟩ :=
    q48_mul_encloses (viscosityBox viscous) sinc (viscosityBox_hasCap viscous viscCap) sincCap
  obtain ⟨out0, call0, cap0, re0, re0', im0⟩ :=
    component_returns scale 0#usize i a ga gi scaleFit (gCap af) (gCap ic)
  obtain ⟨out1, call1, cap1, re1, re1', im1⟩ :=
    component_returns scale 1#usize i a ga gi scaleFit (gCap af) (gCap ic)
  obtain ⟨out2, call2, cap2, re2, re2', im2⟩ :=
    component_returns scale 2#usize i a ga gi scaleFit (gCap af) (gCap ic)
  let out : Row := Array.make 3#usize [out0, out1, out2]
  have box : encloses scale ((2 : ℝ)^48 * (V * S)) := scaleMeaning V S hV hS
  have factorMeaning (j : Fin 3) (k : Usize) (hk : k.val = j.val) :
      (factor k i a ga gi : ℝ) = (if j = ic then w af else 0) + (if j = af then w ic else 0) := by
    have eqI := sameAxis hk iValue
    have eqA := sameAxis hk aValue
    have wA : (ga.val : ℝ) = w af := waveMeaning af
    have wI : (gi.val : ℝ) = w ic := waveMeaning ic
    unfold factor
    by_cases hI : k = i <;> by_cases hA : k = a
    · simp only [if_pos hI, if_pos hA, if_pos (eqI.mp hI), if_pos (eqA.mp hA), Int.cast_add, wA, wI]
    · simp only [if_pos hI, if_neg hA, if_pos (eqI.mp hI), if_neg (mt eqA.mpr hA), add_zero, wA]
    · simp only [if_neg hI, if_pos hA, if_neg (mt eqI.mpr hI), if_pos (eqA.mp hA), zero_add, wI]
    · simp only [if_neg hI, if_neg hA, if_neg (mt eqI.mpr hI), if_neg (mt eqA.mpr hA), add_zero, Int.cast_zero]

  have imag (j : Fin 3) (k : Usize) (hk : k.val = j.val) (ow : Component)
      (h : ∀ u : ℝ, encloses scale u → encloses (imaginaryBox ow) (u * factor k i a ga gi)) :
      encloses (imaginaryBox ow) ((2 : ℝ)^48 * (viscousRow V S w af ic j).im) := by
    have e := h _ box
    rw [factorMeaning j k hk] at e
    rw [(viscous_coordinates V S w af ic j).2]
    simpa only [mul_assoc] using e
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · unfold viscosityBox at productCall
    simp only [kernel.viscous_seed, word_read viscous 0#usize (0 : Fin 2) rfl,
      word_read viscous 1#usize (1 : Fin 2) rfl, lift, bind_tc_ok, productCall, scaleCall,
      word_read g a af aValue, word_read g i ic iValue,
      ← show ga = word g af from rfl, ← show gi = word g ic from rfl, call0, call1, call2, out]
  · intro j k
    fin_cases j
    · exact cap0 k
    · exact cap1 k
    · exact cap2 k
  · intro j
    fin_cases j
    · exact ⟨re0, re0'⟩
    · exact ⟨re1, re1'⟩
    · exact ⟨re2, re2'⟩
  · constructor
    · intro j
      rw [row_part_eq, (viscous_coordinates V S w af ic j).1, mul_zero]
      have zeroBox (ow : Component) (lo : word ow (0 : Fin 4) = 0#i128)
          (hi : word ow (1 : Fin 4) = 0#i128) : encloses (realBox ow) 0 := by
        unfold realBox
        rw [lo,hi]
        change ((0#i128 : I128).val : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (0#i128 : I128).val
        have hz : (0#i128 : I128).val = 0 := rfl
        rw [hz, Int.cast_zero]
        exact ⟨le_refl 0,le_refl 0⟩
      fin_cases j
      · exact zeroBox out0 re0 re0'
      · exact zeroBox out1 re1 re1'
      · exact zeroBox out2 re2 re2'
    · intro j
      rw [row_part_eq]
      fin_cases j
      · exact imag 0 0#usize rfl out0 im0
      · exact imag 1 1#usize rfl out1 im1
      · exact imag 2 2#usize rfl out2 im2

local notation "Frame" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame

/-- The exact normal seed supplies the viscous premise of the pressure-fold
composition. The Q48 sinc input is the enclosure of the selected table entry. -/
theorem normal_seed_matches (frame : Frame) (l : Indices) (g : Frequency) (sinc : Endpoints)
    (L : Lengths) (P : Trace.Patch) (nu D : ℝ)
    (aValue : frame.axis.val = P.axis.val)
    (iValue : frame.component.val = P.axis.val)
    (gCap : ∀ j : Fin 3, |(word g j).val| ≤ (2 : ℤ)^20)
    (gMeaning : ∀ j : Fin 3, (word g j).val = scaleOf frame j * modeOf l j)
    (viscCap : ∀ j : Fin 2, |(word frame.viscous j).val| ≤ (2 : ℤ)^56)
    (sincCap : boxBound sinc ((2 : ℤ)^48))
    (hV : encloses (viscosityBox frame.viscous) ((2 : ℝ)^48 * (nu * (2 * Real.pi / D))))
    (hS : encloses sinc ((2 : ℝ)^48 * symbol L P (modeOf l))) :
    ∃ out, kernel.viscous_seed frame.axis frame.component g frame.viscous sinc = ok out ∧
      rowBound out ((2 : ℤ)^77) ∧
      rowBox out (NavierStokes3RowComposeCapture.normalViscous nu D frame L P l) := by
  have w (j : Fin 3) : ((word g j).val : ℝ) = wave (scaleOf frame) (modeOf l) j := by
    change ((word g j).val : ℝ) = ((scaleOf frame j * modeOf l j : ℤ) : ℝ)
    rw [gMeaning j]
  obtain ⟨out, call, cap, _, exactValue⟩ :=
    viscous_seed_encloses frame.axis frame.component P.axis P.axis aValue iValue g gCap
      frame.viscous sinc viscCap sincCap _ _ hV hS _ w
  exact ⟨out, call, cap, exactValue⟩

end NavierStokes3ViscousSeedCapture

/-- info: 'NavierStokes3ViscousSeedCapture.viscous_seed_encloses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ViscousSeedCapture.viscous_seed_encloses

/-- info: 'NavierStokes3ViscousSeedCapture.normal_seed_matches' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ViscousSeedCapture.normal_seed_matches
