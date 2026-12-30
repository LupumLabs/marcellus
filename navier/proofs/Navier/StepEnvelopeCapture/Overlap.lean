import Navier.StepEnvelopeCapture.Merge
import Navier.StepEnvelopeCapture.Assembly

/-! Prefix invariant for the extracted overlap accumulator. The open
face has an upward total. The peak dominates every face in the prefix. -/

namespace Navier.StepEnvelopeCapture.Drag

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture
open Navier.StepReciprocalCapture Navier.StaggeredCapture

set_option autoImplicit false
noncomputable section

abbrev Totals := envelope.DragRates Amount

private theorem include_spec (h : Hints) (t : Totals) (same : Bool) (r : Magnitude)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (active : if same then Covers t.current x else x = 0) (peak : Covers t.peak y) :
    envelope.DragRates.include (arithmetic h) t same r.stored
      ⦃ v => Covers v.current (x + r.value) ∧ Covers v.peak (max y (x + r.value)) ⦄ := by
  cases same with
  | false =>
    have empty : x = 0 := active
    obtain ⟨p, choose, all⟩ := spec_imp_exists (max_spec hy r.nonneg peak r.covers)
    simp only [envelope.DragRates.include, arithmetic, Bool.false_eq_true, if_false,
      bind_tc_ok, empty, zero_add]
    change (do
      let v ← aligned higher t.peak r.stored
      ok (⟨r.stored, v⟩ : Totals)) ⦃ a => Covers a.current r.value ∧
        Covers a.peak (max y r.value) ⦄
    simp only [choose, bind_tc_ok, spec_ok]
    exact ⟨r.covers, all⟩
  | true =>
    obtain ⟨c, add, le⟩ := spec_imp_exists (add_spec hx r.nonneg (show Covers t.current x from active)
      r.covers)
    obtain ⟨p, choose, all⟩ := spec_imp_exists (max_spec hy (add_nonneg hx r.nonneg) peak le)
    simp only [envelope.DragRates.include, arithmetic, if_true, add, bind_tc_ok]
    change (do
      let v ← aligned higher t.peak c
      ok (⟨c, v⟩ : Totals)) ⦃ a => Covers a.current (x + r.value) ∧
        Covers a.peak (max y (x + r.value)) ⦄
    simp only [choose, bind_tc_ok, spec_ok]
    exact ⟨le, all⟩

variable {α ι : Type} [LinearOrder α]

structure State (α : Type) where
  previous : Option α
  rates : Totals

def advance (h : Hints) (s : State α) (x : Entry α) : Result (State α) := do
  let t ← envelope.DragRates.include (arithmetic h) s.rates
    (decide (s.previous = some x.face)) x.rate.stored
  ok ⟨some x.face, t⟩

structure Invariant (l : List (Entry α)) (s : State α) : Prop where
  previous : s.previous = l.getLast?.map Entry.face
  current : ∀ f, s.previous = some f → Covers s.rates.current (load f l)
  peak : ∀ f, Covers s.rates.peak (load f l)

theorem advance_spec (h : Hints) {s : State α} {l : List (Entry α)} (x : Entry α)
    (inv : Invariant l s) (sorted : (l ++ [x]).Pairwise (fun a b => a.face ≤ b.face)) :
    advance h s x ⦃ t => Invariant (l ++ [x]) t ⦄ := by
  let same := decide (s.previous = some x.face)
  have active : if same then Covers s.rates.current (load x.face l) else load x.face l = 0 := by
    simp only [same, decide_eq_true_eq]
    split
    · exact inv.current _ (by assumption)
    · apply reset sorted
      rw [← inv.previous]
      assumption
  have step (f : α) := include_spec h s.rates same x.rate (load_nonneg x.face l)
    (load_nonneg f l) active (inv.peak f)
  obtain ⟨t, run, now, _⟩ := spec_imp_exists (step x.face)
  unfold same at run
  simp only [advance, run, bind_tc_ok, spec_ok]
  refine ⟨by simp, ?_, ?_⟩
  · intro f eq
    have face : x.face = f := Option.some.inj eq
    rw [← face, load_append, charge, if_pos rfl]
    exact now
  · intro f
    specialize step f
    unfold same at step
    rw [run, spec_ok] at step
    apply step.2.weaken
    rw [load_append, charge]
    split
    · subst f
      exact le_max_right _ _
    · rw [add_zero]
      exact le_max_left _ _


def scan (h : Hints) (l : List (Entry α)) : Result (State α) := do
  let start ← envelope.DragRates.empty (arithmetic h) Amount.zero
  l.foldlM (advance h) ⟨none, start⟩

theorem scan_spec (h : Hints) (l : List (Entry α))
    (sorted : l.Pairwise (fun a b => a.face ≤ b.face)) :
    scan h l ⦃ s => Invariant l s ⦄ := by
  induction l using List.reverseRecOn with
  | nil =>
    change ok (⟨none, ⟨.zero, .zero⟩⟩ : State α) ⦃ s => Invariant [] s ⦄
    rw [spec_ok]
    exact ⟨rfl, by simp, by simp [load, Covers]⟩
  | append_singleton ys x ih =>
    obtain ⟨s, run, inv⟩ := spec_imp_exists (ih (List.pairwise_append.mp sorted).1)
    obtain ⟨t, add, result⟩ := spec_imp_exists (advance_spec h x inv sorted)
    simp only [scan, envelope.DragRates.empty, bind_tc_ok] at run
    simp only [scan, envelope.DragRates.empty, bind_tc_ok, List.foldlM_append, run,
      List.foldlM_cons, add, List.foldlM_nil]
    change ok t ⦃ u => Invariant (ys ++ [x]) u ⦄
    rw [spec_ok]
    exact result

variable [Fintype ι] [DecidableEq ι]

theorem face_totals (h : Hints) {s : ι → List (Entry α)} {l : List (Entry α)}
    (trace : Merge s l) :
    scan h l ⦃ t => ∀ f, Covers t.rates.peak (∑ i, load f (s i)) ⦄ := by
  obtain ⟨t, run, inv⟩ := spec_imp_exists (scan_spec h l trace.ordered)
  rw [run, spec_ok]
  intro f
  rw [← trace.total]
  exact inv.peak f

variable [Fintype α] [Nonempty α]

/-- K in the step formula. The maximum is over faces, the sum over drags. -/
def highest (s : ι → List (Entry α)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun f => ∑ i, load f (s i))

omit [DecidableEq ι] in
theorem component_le (s : ι → List (Entry α)) (f : α) :
    ∑ i, load f (s i) ≤ highest s :=
  Finset.le_sup' (fun k => ∑ i, load k (s i)) (Finset.mem_univ f)

theorem peak (h : Hints) {s : ι → List (Entry α)} {l : List (Entry α)}
    (trace : Merge s l) :
    scan h l ⦃ t => ∃ k : Magnitude, k.stored = t.rates.peak ∧ k.value = highest s ⦄ := by
  obtain ⟨t, run, covers⟩ := spec_imp_exists (face_totals h trace)
  rw [run, spec_ok]
  obtain ⟨f, _, eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun f => ∑ i, load f (s i))
  exact ⟨⟨_, _, Finset.sum_nonneg (fun i _ => load_nonneg f (s i)), covers f⟩, rfl, eq.symm⟩


open Navier.StepLimit Navier.RK3Capture

/-- Apply the extracted peak to a projected velocity eigenmode.
The face key joins each sparse rate to its coefficient in the operator. -/
theorem admitted_velocity {n : ℕ} {C : Type} [Fintype C] (h : Hints)
    {s : ι → List (Entry α)} {l : List (Entry α)} (trace : Merge s l)
    (p : Fields n) (change flux : Magnitude) (m : Mesh (Fin n) C)
    (spacing : ∀ i, m.g i = 1 / (p.axes i).spacing.value)
    (w : Walls m) (u : Fin n → C → ℝ) (ends : Ends (Fin n))
    (sol : m.Solenoidal u) (hu : ∀ j i, |u j i| ≤ (p.speed j).value)
    (drags : Drags ι (Fin n) C) (key : Fin n → C → α)
    (entries : ∀ d j i, drags.rate d j i = load (key j i) (s d))
    (x y : Fin n → C → ℝ) (px py : C → ℝ) (a b : ℝ)
    (xc : w.Closed x) (yc : w.Closed y) (xs : m.Solenoidal x) (ys : m.Solenoidal y)
    (nonzero : 0 < ∑ j, mass (x j) (y j))
    (eq : ∀ j i, modeEq a b (x j i) (y j i)
      (projected w u ends p.viscosity.coefficient drags x px j i)
      (projected w u ends p.viscosity.coefficient drags y py j i)) :
    scan h l ⦃ t => ∃ k : Magnitude, k.stored = t.rates.peak ∧ k.value = highest s ∧
      p.compute ⟨k, change, flux⟩ h ⦃ limit => ∀ dt : U64, dt.val < infinity →
        dt.val ≤ limit.val → ∀ z : Mode,
          normSq (response (seconds dt*a) (seconds dt*b) z) ≤ normSq z ⦄ ⦄ := by
  obtain ⟨t, run, k, stored, value⟩ := spec_imp_exists (peak h trace)
  have hd (j i) : ∑ d, drags.rate d j i ≤ k.value := by
    simp only [entries, value]
    exact component_le s _
  have hnu : 0 ≤ p.viscosity.coefficient := by
    cases p.viscosity with
    | zero => exact le_rfl
    | active k _ | overflow k => exact k.nonneg
  have mode := velocity_box w u (fun j => (p.speed j).value) sol hu ends _ drags hnu
    k.value hd x y px py a b xc yc xs ys nonzero eq
  obtain ⟨limit, compute, admits⟩ := spec_imp_exists (p.admitted ⟨k, change, flux⟩ m h spacing)
  rw [run, spec_ok]
  refine ⟨k, stored, value, ?_⟩
  rw [compute, spec_ok]
  exact fun dt live fits => (admits dt live fits).2 a b (.inl mode)

end
/-- info: 'Navier.StepEnvelopeCapture.Drag.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms advance_spec

/-- info: 'Navier.StepEnvelopeCapture.Drag.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scan_spec

/-- info: 'Navier.StepEnvelopeCapture.Drag.face_totals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_totals

/-- info: 'Navier.StepEnvelopeCapture.Drag.peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peak

/-- info: 'Navier.StepEnvelopeCapture.Drag.admitted_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admitted_velocity

end Navier.StepEnvelopeCapture.Drag
