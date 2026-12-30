import Navier.StepEnvelopeCapture.Buoyancy

/-! Bound the thermal acceleration norm separately from each applied
component. Only periodic components keep the uniform term. -/

namespace Navier.StepEnvelopeCapture.Buoyancy

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false
noncomputable section

/-- For finite nonzero binary64 factors, the product always fits the
separate exponent. In particular the doubled half coefficient is positive. -/
theorem finite_product (a b : Positive) (ha : -1074 ≤ a.exp.val ∧ a.exp.val ≤ 1023)
    (hb : -1074 ≤ b.exp.val ∧ b.exp.val ≤ 1023) :
    ∃ c : Positive, product (.finite a) (.finite b) = ok (.finite c) ∧
      a.value * b.value ≤ c.value := by
  obtain ⟨p, run, lo, hi, bound⟩ := spec_imp_exists
    (StepSignificandCapture.product_spec _ _ _ _ a.norm b.norm)
  obtain ⟨m, norm, _, le⟩ := bound a.exp.val b.exp.val
  obtain ⟨c, up, rep⟩ := stored p (a.exp.val + b.exp.val) m norm
    (by unfold bottom top; omega)
  refine ⟨c, ?_, le.trans_eq rep.symm⟩
  simp only [product, run, bind_tc_ok, up]

structure Variation where
  slope : Positive
  residual : Endpoints

def Variation.stored (v : Variation) : envelope.WallVariation Amount :=
  ⟨.finite v.slope, v.residual.stored⟩

inductive Signal
  | idle (force : Magnitude)
  | periodic (coefficient : Positive) (buoyancy applied : Endpoints)
  | walled (coefficient : Positive) (force : Magnitude) (variation : Option Variation)

def Signal.applied : Signal → ℝ
  | .idle f | .walled _ f _ => f.value
  | .periodic _ _ p => p.peak

def Signal.thermal (m : Magnitude) : Signal → ℝ
  | .idle _ => 0
  | .periodic b p _ => max (b.value * m.value) p.peak
  | .walled b _ none => b.value * m.value
  | .walled b _ (some v) =>
    max (max (b.value * m.value) (v.slope.value * m.value)) v.residual.peak

def update (h : Hints) (m : Magnitude) (s : Amount) : Signal → Result (Amount × Amount)
  | .idle f => ok (s, f.stored)
  | .periodic b p q =>
    envelope.bound_push (arithmetic h) s (.finite b) m.stored (.Periodic p.stored q.stored)
  | .walled b f v =>
    envelope.bound_push (arithmetic h) s (.finite b) m.stored
      (.Walled f.stored (v.map Variation.stored))

theorem extend (p : Endpoints) {s : Amount} {x : ℝ} (pos : 0 ≤ x) (hs : Covers s x) :
    ∃ a b, aligned higher s p.low.stored = ok a ∧ aligned higher a p.high.stored = ok b ∧
      Covers b (max x p.peak) := by
  obtain ⟨a, first, low⟩ := spec_imp_exists (max_spec pos p.low.nonneg hs p.low.covers)
  obtain ⟨b, second, high⟩ := spec_imp_exists
    (max_spec (pos.trans (le_max_left _ _)) p.high.nonneg low p.high.covers)
  rw [max_assoc] at high
  exact ⟨a, b, first, second, high⟩

theorem periodic (h : Hints) (m : Magnitude) (b : Positive) (p q : Endpoints)
    {s : Amount} {x : ℝ} (pos : 0 ≤ x) (hs : Covers s (Real.sqrt x)) :
    update h m s (.periodic b p q) ⦃ v =>
      Covers v.1 (Real.sqrt (x + (max (b.value * m.value) p.peak)^2)) ∧
      Covers v.2 q.peak ⦄ := by
  obtain ⟨e, direct, he⟩ := spec_imp_exists (mul_spec b b.pos.le m.nonneg le_rfl m.covers)
  have e0 := mul_nonneg b.pos.le m.nonneg
  obtain ⟨u, v, first, second, bound⟩ := extend p e0 he
  obtain ⟨f, applied, hf⟩ := spec_imp_exists (max_spec
    q.low.nonneg q.high.nonneg q.low.covers q.high.covers)
  obtain ⟨y, norm, hy⟩ := spec_imp_exists
    (hypot_spec h (Real.sqrt_nonneg _) (e0.trans (le_max_left _ _)) hs bound)
  rw [Real.sq_sqrt pos] at hy
  simp! only [update, envelope.bound_push, arithmetic, direct, bind_tc_ok,
    p.first, p.second, q.first, q.second, first, second, applied, norm, spec_ok]
  exact ⟨hy, hf⟩


theorem update_spec (h : Hints) (m : Magnitude) (a : Signal)
    {s : Amount} {x : ℝ} (pos : 0 ≤ x) (hs : Covers s (Real.sqrt x)) :
    update h m s a ⦃ v =>
      Covers v.1 (Real.sqrt (x + (a.thermal m)^2)) ∧ Covers v.2 a.applied ⦄ := by
  induction a with
  | idle f =>
    simp only [update, spec_ok, Signal.thermal, Signal.applied, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    exact ⟨hs, f.covers⟩
  | periodic b p q => exact periodic h m b p q pos hs
  | walled b f v =>
    obtain ⟨e, direct, he⟩ := spec_imp_exists (mul_spec b b.pos.le m.nonneg le_rfl m.covers)
    have e0 := mul_nonneg b.pos.le m.nonneg
    induction v with
    | none =>
      obtain ⟨y, norm, hy⟩ := spec_imp_exists (hypot_spec h (Real.sqrt_nonneg _) e0 hs he)
      rw [Real.sq_sqrt pos] at hy
      simp! only [update, envelope.bound_push, arithmetic, direct, bind_tc_ok, Option.map_none,
        norm, spec_ok]
      exact ⟨hy, f.covers⟩
    | some w =>
      obtain ⟨t, times, ht⟩ := spec_imp_exists
        (mul_spec w.slope w.slope.pos.le m.nonneg le_rfl m.covers)
      obtain ⟨a, choose, ha⟩ := spec_imp_exists
        (max_spec e0 (mul_nonneg w.slope.pos.le m.nonneg) he ht)
      have pos0 := e0.trans (le_max_left _ (w.slope.value * m.value))
      obtain ⟨u, v, first, second, bound⟩ := extend w.residual pos0 ha
      obtain ⟨y, norm, hy⟩ := spec_imp_exists
        (hypot_spec h (Real.sqrt_nonneg _) (pos0.trans (le_max_left _ _)) hs bound)
      rw [Real.sq_sqrt pos] at hy
      simp! only [update, envelope.bound_push, arithmetic, direct, bind_tc_ok, Option.map_some,
        Variation.stored, w.residual.first, w.residual.second, times, choose, first, second,
        norm, spec_ok]
      exact ⟨hy, f.covers⟩

theorem Signal.applied_nonneg (a : Signal) : 0 ≤ a.applied := by
  cases a with
  | idle f | walled _ f _ => exact f.nonneg
  | periodic _ _ p => exact p.nonneg

variable {n : ℕ}

abbrev State (n : ℕ) := Amount × (Fin n → Amount)

def advance (h : Hints) (m : Magnitude) (a : Fin n → Signal) (s : State n) (i : Fin n) :
    Result (State n) := do
  let p ← update h m s.1 (a i)
  ok (p.1, Function.update s.2 i p.2)

def scan (h : Hints) (m : Magnitude) (a : Fin n → Signal) (l : List (Fin n)) : Result (State n) :=
  l.foldlM (advance h m a) (.zero, fun _ => .zero)

theorem scan_spec (h : Hints) (m : Magnitude) (a : Fin n → Signal) (l : List (Fin n)) :
    scan h m a l ⦃ s =>
      Covers s.1 (Real.sqrt (l.map (fun i => ((a i).thermal m)^2)).sum) ∧
      ∀ i ∈ l, Covers (s.2 i) (a i).applied ⦄ := by
  induction l using List.reverseRecOn with
  | nil =>
    simp only [scan, List.foldlM_nil, List.map_nil, List.sum_nil, Real.sqrt_zero]
    change ok ((Amount.zero, fun _ => Amount.zero) : State n) ⦃ s =>
      Covers s.1 0 ∧ ∀ i ∈ ([] : List (Fin n)), Covers (s.2 i) (a i).applied ⦄
    simp [Covers]
  | append_singleton ys i ih =>
    obtain ⟨s, run, root, applied⟩ := spec_imp_exists ih
    have pos : 0 ≤ (ys.map fun j => ((a j).thermal m)^2).sum :=
      List.sum_nonneg (by intro x mem; obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem; exact sq_nonneg _)
    obtain ⟨p, next, term, force⟩ := spec_imp_exists (update_spec h m (a i) pos root)
    unfold scan at run
    simp only [scan, List.foldlM_append, run, bind_tc_ok, List.foldlM_cons, advance, next,
      List.foldlM_nil, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    refine ⟨term, ?_⟩
    intro j mem
    by_cases atAxis : j = i
    · subst j
      simpa using force
    · simp only [Function.update_of_ne atAxis]
      exact applied j ((List.mem_append.mp mem).resolve_right (by simpa using atAxis))


def strength (m : Magnitude) (a : Fin n → Signal) : ℝ :=
  Real.sqrt (∑ i, ((a i).thermal m)^2)

def compute (h : Hints) (m : Magnitude) (a : Fin n → Signal) : Result (State n) := do
  let s ← scan h m a (List.finRange n)
  let root ← squareRoot h .Up s.1
  ok (root, s.2)

theorem compute_spec (h : Hints) (m : Magnitude) (a : Fin n → Signal) :
    compute h m a ⦃ s => Covers s.1 (Real.sqrt (strength m a)) ∧
      ∀ i, Covers (s.2 i) (a i).applied ⦄ := by
  obtain ⟨s, run, thermal, applied⟩ := spec_imp_exists (scan_spec h m a (List.finRange n))
  rw [← List.sum_toFinset (fun i => ((a i).thermal m)^2) (List.nodup_finRange n),
    List.toFinset_finRange] at thermal
  obtain ⟨t, root, ht⟩ := spec_imp_exists (square_up h (Real.sqrt_nonneg _) thermal)
  simp only [compute, run, root, bind_tc_ok, spec_ok]
  exact ⟨ht, fun i => applied i (List.mem_finRange i)⟩

theorem measurement (h : Hints) (m : Magnitude) (a : Fin n → Signal) :
    compute h m a ⦃ s => ∃ b : Magnitude, b.stored = s.1 ∧ b.value = Real.sqrt (strength m a) ∧
      ∃ f : Fin n → Magnitude, (∀ i, (f i).stored = s.2 i) ∧ ∀ i, (f i).value = (a i).applied ⦄ := by
  obtain ⟨s, run, thermal, applied⟩ := spec_imp_exists (compute_spec h m a)
  rw [run, spec_ok]
  exact ⟨⟨s.1, _, Real.sqrt_nonneg _, thermal⟩, rfl, rfl,
    fun i => ⟨s.2 i, _, (a i).applied_nonneg, applied i⟩, fun _ => rfl, fun _ => rfl⟩

end
/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.finite_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_product

/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms update_spec

/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scan_spec

/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compute_spec

/-- info: 'Navier.StepEnvelopeCapture.Buoyancy.measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurement

end Navier.StepEnvelopeCapture.Buoyancy
