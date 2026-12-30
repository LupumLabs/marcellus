import Navier.StepEnvelopeCapture.Flux

/-! Compose the buoyancy norm and wall and volumetric injection rates. The numerator
is rounded up, each spacing root is rounded down. -/

namespace Navier.StepEnvelopeCapture.Flux

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def isZero : Amount → Bool
  | .zero => true
  | _ => false

def scale (h : Hints) (b r : Amount) : Result Amount := do
  if isZero r then ok .zero else
    let q ← cubeRoot h .Up b
    product q r

theorem scale_spec (h : Hints) {b r : Amount} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (nonzero : isZero b = false) (hb : Covers b x) (hr : Covers r y) :
    scale h b r ⦃ t => Covers t (root x * y) ⦄ := by
  induction r with
  | zero =>
    simp [scale, isZero, Covers, le_antisymm (show y ≤ 0 from hr) hy]
  | overflow =>
    induction b with
    | zero => contradiction
    | overflow => simp [scale, isZero, cubeRoot, product, Covers]
    | finite a =>
      obtain ⟨q, run, _⟩ := cube_spec h .Up a
      simp [scale, isZero, run, product, Covers]
  | finite a =>
    induction b with
    | zero => contradiction
    | overflow => simp [scale, isZero, cubeRoot, product, Covers]
    | finite b =>
      obtain ⟨q, run, up⟩ := cube_spec h .Up b
      have le : root x ≤ q.value := by
        apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) q.pos.le
        rw [root_power hx]
        exact (show x ≤ b.value from hb).trans up
      simp only [scale, isZero, Bool.false_eq_true, if_false, run, bind_tc_ok]
      exact mul_spec q (root_nonneg hx) hy le hr

def peak : Option Magnitude → ℝ
  | none => 0
  | some q => q.value

theorem peak_nonneg (s : Option Magnitude) : 0 ≤ peak s := by
  cases s with
  | none => exact le_rfl
  | some q => exact q.nonneg

theorem source_spec (h : Hints) (s : Option Magnitude) {t : Amount} {x : ℝ}
    (hx : 0 ≤ x) (ht : Covers t x) :
    envelope.source_injection (arithmetic h) t (s.map Magnitude.stored)
      ⦃ r => Covers r (x + root (peak s)) ⦄ := by
  induction s with
  | none =>
    simp only [envelope.source_injection, Option.map_none, peak, root_zero, add_zero, spec_ok]
    exact ht
  | some q =>
    obtain ⟨r, call, le⟩ := spec_imp_exists (directed_up h q.nonneg q.covers)
    simp only [envelope.source_injection, Option.map_some, arithmetic, call, bind_tc_ok, peak]
    exact add_spec hx (root_nonneg q.nonneg) ht le

variable (s : Option Magnitude)

def numerator (a : Fin n → Axis) (b : Fin n → Component) (c : Fin n → Option Charge) : ℝ :=
  root (strength b) * (roots a c + root (peak s))

theorem numerator_nonneg (a : Fin n → Axis) (b : Fin n → Component)
    (c : Fin n → Option Charge) : 0 ≤ numerator s a b c :=
  mul_nonneg (root_nonneg (Real.sqrt_nonneg _))
    (add_nonneg (roots_nonneg a c) (root_nonneg (peak_nonneg s)))

/-- The same cell may receive an arbitrary signed source and an
incident flux from each axis, including at zero diffusivity. -/
theorem covers_cell (a : Fin n → Axis) (b : Fin n → Component) (c : Fin n → Option Charge)
    (q : Fin n → ℝ) (bounded : ∀ i, |q i| ≤ rate (a i) (c i)) (v : ℝ) (source : |v| ≤ peak s) :
    strength b * |(∑ i, q i) + v| ≤ numerator s a b c ^ 3 := by
  have pos : 0 ≤ strength b := Real.sqrt_nonneg _
  rw [numerator, mul_pow, root_power pos]
  apply mul_le_mul_of_nonneg_left _ pos
  have combined := (abs_add_le _ _).trans (add_le_add (corner a c q bounded)
    (source.trans_eq (root_power (peak_nonneg s)).symm))
  apply combined.trans
  nlinarith [mul_nonneg (sq_nonneg (roots a c)) (root_nonneg (peak_nonneg s)),
    mul_nonneg (roots_nonneg a c) (sq_nonneg (root (peak s)))]

def factor (h : Hints) (a : Fin n → Axis) (b : Fin n → Component) (c : Fin n → Option Charge) :
    Result Amount := do
  let m ← norm h b
  if isZero m then ok .zero else
    let r ← collect h a c
    let total ← envelope.source_injection (arithmetic h) r (s.map Magnitude.stored)
    scale h m total

theorem factor_spec (h : Hints) (a : Fin n → Axis) (b : Fin n → Component)
    (c : Fin n → Option Charge) :
    factor s h a b c ⦃ t => Covers t (numerator s a b c) ⦄ := by
  obtain ⟨m, run, bound⟩ := spec_imp_exists (norm_spec h b)
  have pos : 0 ≤ strength b := Real.sqrt_nonneg _
  simp only [factor, run, bind_tc_ok]
  split
  · have eq : m = .zero := by cases m <;> simp_all only [isZero, Bool.false_eq_true]
    rw [eq] at bound
    simp [Covers, numerator, le_antisymm (show strength b ≤ 0 from bound) pos, root_zero]
  · rename_i nz
    obtain ⟨r, gather, le⟩ := spec_imp_exists (collect_spec h a c)
    obtain ⟨v, includeSource, covers⟩ := spec_imp_exists (source_spec h s (roots_nonneg a c) le)
    simp only [gather, includeSource, bind_tc_ok]
    exact scale_spec h pos (add_nonneg (roots_nonneg a c) (root_nonneg (peak_nonneg s)))
      (by simpa using nz) bound covers

theorem spacing_spec (h : Hints) (a : Axis) {s p : Amount} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : Covers s (Real.sqrt x)) (hp : Covers p y) :
    envelope.flux_change (arithmetic h) s p (.finite a.spacing)
      ⦃ t => Covers t (Real.sqrt (x + (y / root a.spacing.value)^2)) ⦄ := by
  obtain ⟨b, run, low⟩ := directed_down h a.spacing
  obtain ⟨q, divide, bound⟩ := spec_imp_exists (div_spec b hy hp low)
  have pos := div_nonneg hy (b.pos.le.trans low)
  have result := hypot_spec h (Real.sqrt_nonneg _) pos hs bound
  rw [Real.sq_sqrt hx] at result
  simp only [envelope.flux_change, arithmetic, run, divide, bind_tc_ok]
  exact result

def value (a : Fin n → Axis) (b : Fin n → Component) (c : Fin n → Option Charge) : ℝ :=
  Real.sqrt (∑ i, (numerator s a b c / root (a i).spacing.value)^2)

def compute (h : Hints) (a : Fin n → Axis) (b : Fin n → Component) (c : Fin n → Option Charge) :
    Result Amount := do
  let p ← factor s h a b c
  if isZero p then ok .zero else
    (List.finRange n).foldlM (fun s i =>
      envelope.flux_change (arithmetic h) s p (.finite (a i).spacing)) .zero

/-- F in the admission formula, with the zero-factor shortcut. -/
theorem compute_spec (h : Hints) (a : Fin n → Axis) (b : Fin n → Component)
    (c : Fin n → Option Charge) : compute s h a b c ⦃ t => Covers t (value s a b c) ⦄ := by
  obtain ⟨p, run, bound⟩ := spec_imp_exists (factor_spec s h a b c)
  have pos := numerator_nonneg s a b c
  simp only [compute, run, bind_tc_ok]
  split
  · have eq : p = .zero := by cases p <;> simp_all only [isZero, Bool.false_eq_true]
    rw [eq] at bound
    simp [Covers, value, le_antisymm (show numerator s a b c ≤ 0 from bound) pos]
  · exact axes_sum Real.sqrt Real.sqrt_zero _
      (fun i => (numerator s a b c / root (a i).spacing.value)^2)
      (fun i => sq_nonneg _) (fun i _ _ hx hs => spacing_spec h (a i) hx pos hs bound)

theorem measurement (h : Hints) (a : Fin n → Axis) (b : Fin n → Component)
    (c : Fin n → Option Charge) :
    compute s h a b c ⦃ t => ∃ f : Magnitude, f.stored = t ∧ f.value = value s a b c ⦄ := by
  obtain ⟨t, run, upper⟩ := spec_imp_exists (compute_spec s h a b c)
  rw [run, spec_ok]
  exact ⟨⟨t, value s a b c, Real.sqrt_nonneg _, upper⟩, rfl, rfl⟩

end

/-- info: 'Navier.StepEnvelopeCapture.Flux.source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_spec

/-- info: 'Navier.StepEnvelopeCapture.Flux.covers_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covers_cell

/-- info: 'Navier.StepEnvelopeCapture.Flux.factor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms factor_spec

/-- info: 'Navier.StepEnvelopeCapture.Flux.compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compute_spec

/-- info: 'Navier.StepEnvelopeCapture.Flux.measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurement

end Navier.StepEnvelopeCapture.Flux
