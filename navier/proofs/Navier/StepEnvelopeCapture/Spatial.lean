import Navier.StepEnvelopeCapture.Change

/-! Spatial acceleration after subtracting a pressure gradient.
A field scan supplies finite endpoints. The cache uses directed
word distances even for an inexact difference of like signs. -/

namespace Navier.StepEnvelopeCapture.Spatial

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture Navier.SourceProofs
open Navier.StepSignificandCapture.Drag (velocity)

set_option autoImplicit false
noncomputable section

structure Band where
  low : U64
  high : U64
  walled : Bool
  lowFinite : Word.exponent low < 2047
  highFinite : Word.exponent high < 2047
  ordered : velocity low ≤ velocity high

namespace Band

variable (b : Band)

def reference : U64 :=
  if b.walled then
    if 0 < velocity b.low then b.low else if velocity b.high < 0 then b.high else 0#u64
  else 0#u64

theorem reference_finite : Word.exponent b.reference < 2047 := by
  have lo := b.lowFinite
  have hi := b.highFinite
  unfold reference
  split_ifs <;> first | exact lo | exact hi | decide

theorem offset : velocity b.reference =
    if b.walled then max (velocity b.low) (min 0 (velocity b.high)) else 0 := by
  have zero : velocity 0#u64 = 0 := by
    rw [velocity, show Arithmetic.Signed.signedWord 0#u64 = 0 by decide, Int.cast_zero, zero_mul]
  have le := b.ordered
  unfold reference
  split_ifs with wall lo hi
  · rw [min_eq_left (lo.le.trans le), max_eq_left lo.le]
  · rw [min_eq_right hi.le, max_eq_right le]
  · rw [zero, min_eq_left (not_lt.mp hi), max_eq_right (not_lt.mp lo)]
  · exact zero

def peak : ℝ :=
  max |velocity b.high - velocity b.reference| |velocity b.low - velocity b.reference|

theorem nonneg : 0 ≤ b.peak := (abs_nonneg _).trans (le_max_left _ _)

theorem face (x : ℝ) (lo : velocity b.low ≤ x) (hi : x ≤ velocity b.high) :
    |x - velocity b.reference| ≤ b.peak := by
  rw [abs_le]
  constructor
  · rw [neg_le]
    exact ((neg_le_neg (sub_le_sub_right lo _)).trans (neg_le_abs _)).trans (le_max_right _ _)
  · exact ((sub_le_sub_right hi _).trans (le_abs_self _)).trans (le_max_left _ _)

def cache : Result Amount := do
  let upper ← separation b.high b.reference
  let lower ← separation b.low b.reference
  aligned higher upper lower

theorem cached : b.cache ⦃ t => Covers t b.peak ⦄ := by
  obtain ⟨u, top, high⟩ := spec_imp_exists
    (separation_spec b.high b.reference b.highFinite b.reference_finite)
  obtain ⟨l, bottom, low⟩ := spec_imp_exists
    (separation_spec b.low b.reference b.lowFinite b.reference_finite)
  simp only [cache, top, bottom, bind_tc_ok]
  exact max_spec (abs_nonneg _) (abs_nonneg _) high low

end Band

open Buoyancy (Rounding)

/-- The same offset is subtracted before rounding every value, including
both extrema. Applies also to the saturated extension past overflow. -/
theorem rounded_between (r : Rounding) (z ref : ℝ) {lo x hi : ℝ} (a : lo ≤ x) (b : x ≤ hi) :
    |r.round (x - z) - ref| ≤ max |r.round (lo - z) - ref| |r.round (hi - z) - ref| := by
  rw [abs_le]
  constructor
  · rw [neg_le]
    have le := sub_le_sub_right (r.monotone (sub_le_sub_right a z)) ref
    exact ((neg_le_neg le).trans (neg_le_abs _)).trans (le_max_left _ _)
  · have le := sub_le_sub_right (r.monotone (sub_le_sub_right b z)) ref
    exact (le.trans (le_abs_self _)).trans (le_max_right _ _)

/-- The single-rounded push relative to the same constant at every face.
On periodic axes take `ref = 0`. The range can include held values. -/
theorem fused (r : Rounding) (b f lo hi x y ref : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    |r.round (b * ((x + y) / 2) + f) - ref| ≤
      max |r.round (b * lo + f) - ref| |r.round (b * hi + f) - ref| := by
  have lower : lo ≤ (x + y) / 2 := by linarith
  have upper : (x + y) / 2 ≤ hi := by linarith
  simp only [← sub_neg_eq_add _ f]
  rcases le_total 0 b with pos | neg
  · exact rounded_between r _ ref (mul_le_mul_of_nonneg_left lower pos)
      (mul_le_mul_of_nonneg_left upper pos)
  · rw [max_comm]
    exact rounded_between r _ ref (mul_le_mul_of_nonpos_left upper neg)
      (mul_le_mul_of_nonpos_left lower neg)

/-- The neutral and the scalar nearest zero after including held
walls can differ. No assumption on the rounded half coefficient. -/
theorem walled (r : Rounding) (b neutral wall lo hi x y : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    let push := fun c => r.round (b * (c - neutral))
    |push ((x + y) / 2) - push wall| ≤
      max |push lo - push wall| |push hi - push wall| := by
  simpa only [mul_sub, ← sub_eq_add_neg] using
    fused r b (-(b * neutral)) lo hi x y (r.round (b * (wall - neutral))) hx hy

structure Peak where
  value : ℝ
  read : Result Amount
  nonneg : 0 ≤ value
  covered : read ⦃ t => Covers t value ⦄

def Band.sample (b : Band) : Peak := ⟨b.peak, b.cache, b.nonneg, b.cached⟩

/-- Exact extrema of the combined terms, before removal of the
common hydrostatic offset. On a periodic axis the offset is zero. -/
structure Applied where
  low : ℝ
  high : ℝ
  offset : ℝ
  rounding : Rounding
  reported : Magnitude
  measured : reported.value = max |rounding.round (low - offset)| |rounding.round (high - offset)|

def Applied.sample (p : Applied) : Peak :=
  ⟨p.reported.value, ok p.reported.stored, p.reported.nonneg, by rw [spec_ok]; exact p.reported.covers⟩

theorem Applied.face (p : Applied) {x : ℝ} (lo : p.low ≤ x) (hi : x ≤ p.high) :
    |p.rounding.round (x - p.offset)| ≤ p.sample.value := by
  change _ ≤ p.reported.value
  rw [p.measured]
  simpa only [sub_zero] using rounded_between p.rounding p.offset 0 lo hi

variable {n : ℕ} (a : Fin n → Axis)

def rate (p : Fin n → Peak) (i : Fin n) : ℝ :=
  (p i).value / (a i).spacing.value

theorem rate_nonneg (p : Fin n → Peak) (i : Fin n) : 0 ≤ rate a p i :=
  div_nonneg (p i).nonneg (a i).spacing.pos.le

def insert (h : Hints) (p : Fin n → Peak) (s : Amount) (i : Fin n) : Result Amount := do
  let peak ← (p i).read
  envelope.spatial_change (arithmetic h) s peak (.finite (a i).spacing)

theorem insert_spec (h : Hints) (p : Fin n → Peak) (i : Fin n)
    {s : Amount} {x : ℝ} (hx : 0 ≤ x) (hs : Covers s (Real.sqrt x)) :
    insert a h p s i ⦃ t => Covers t (Real.sqrt (x + rate a p i)) ⦄ := by
  obtain ⟨u, run, bound⟩ := spec_imp_exists (p i).covered
  obtain ⟨q, divide, ratio⟩ := spec_imp_exists
    (div_spec (a i).spacing (p i).nonneg bound le_rfl)
  have pos := rate_nonneg a p i
  obtain ⟨t, root, covered⟩ := spec_imp_exists (square_up h pos ratio)
  simp only [insert, run, envelope.spatial_change, arithmetic, divide, root, bind_tc_ok]
  exact Change.extend h hx pos hs covered

structure Field (n : ℕ) where
  bands : Fin n → Band
  applied : Fin n → Applied

variable (d : Change.Driving n) (xs : Change.Drags n) (body : Option (Field n))

def value : ℝ :=
  match body with
  | none => Change.value a d xs
  | some field =>
    max (Change.value a d xs + ∑ i, rate a (Band.sample ∘ field.bands) i)
      (∑ i, rate a (Applied.sample ∘ field.applied) i)

def compute (h : Hints) : Result Amount := do
  let g ← Change.compute a d h xs
  match body with
  | none => ok g
  | some field =>
    let raw ← (List.finRange n).foldlM (insert a h (Band.sample ∘ field.bands)) g
    let net ← (List.finRange n).foldlM (insert a h (Applied.sample ∘ field.applied)) .zero
    aligned higher raw net

theorem measurement (h : Hints) :
    compute a d xs body h ⦃ t => ∃ g : Magnitude, g.stored = t ∧ g.value^2 = value a d xs body ⦄ := by
  induction body with
  | none =>
    obtain ⟨g, run, bounds⟩ := spec_imp_exists (Change.measurement a d h xs)
    simp only [compute, value, run, bind_tc_ok, spec_ok]
    exact bounds
  | some field =>
    obtain ⟨g, run, bound⟩ := spec_imp_exists (Change.compute_spec a d h xs)
    have start := Change.value_nonneg a d xs
    let p := Band.sample ∘ field.bands
    let q := Applied.sample ∘ field.applied
    have all := accumulate Real.sqrt (insert a h p) (rate a p) (rate_nonneg a p)
      (fun i _ _ => insert_spec a h p i) (List.finRange n) start bound
    rw [← List.sum_toFinset (rate a p) (List.nodup_finRange n), List.toFinset_finRange] at all
    obtain ⟨s, raw, upper⟩ := spec_imp_exists all
    obtain ⟨t, net, actual⟩ := spec_imp_exists (axes_sum Real.sqrt Real.sqrt_zero (insert a h q)
      (rate a q) (rate_nonneg a q) (fun i _ _ => insert_spec a h q i))
    obtain ⟨u, greater, covers⟩ := spec_imp_exists (max_spec (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) upper actual)
    rw [← Real.sqrt_monotone.map_max] at covers
    have pos := add_nonneg start (Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => rate_nonneg a p i))
    simp only [compute, value, run, bind_tc_ok, ← show p = Band.sample ∘ field.bands from rfl,
      ← show q = Applied.sample ∘ field.applied from rfl,
      raw, net, greater, spec_ok]
    exact ⟨⟨_, _, Real.sqrt_nonneg _, covers⟩, rfl, Real.sq_sqrt (le_max_of_le_left pos)⟩

end

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Band.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Band.offset

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Band.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Band.face

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Band.cached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Band.cached

/-- info: 'Navier.StepEnvelopeCapture.Spatial.rounded_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rounded_between

/-- info: 'Navier.StepEnvelopeCapture.Spatial.fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fused

/-- info: 'Navier.StepEnvelopeCapture.Spatial.walled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walled

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Applied.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Applied.face

/-- info: 'Navier.StepEnvelopeCapture.Spatial.insert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms insert_spec

/-- info: 'Navier.StepEnvelopeCapture.Spatial.measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurement

end Navier.StepEnvelopeCapture.Spatial
