import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorReplay
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rational witnesses for failure of closed active generator rows

Fix one mode and a finite list of quadratic pieces. If a maximizing piece has
positive generator derivative at a real state, some maximizing piece has
positive derivative at a rational state in the same mode. The maximizing index
can change. The witness checks every closed comparison and the strict derivative
sign in rational arithmetic.
-/

namespace Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

open Filter Matrix Set
open scoped Topology

variable {ι P : Type*} [Fintype ι]

/-- Evaluate a rational quadratic form at a rational point. -/
def evalRat (a : Form ι) (x : ι → ℚ) : ℚ := x ⬝ᵥ (a *ᵥ x)

theorem eval_cast_rat (a : Form ι) (x : ι → ℚ) :
    eval a (fun k => (x k : ℝ)) = (evalRat a x : ℝ) := by
  symm
  change Rat.castHom ℝ (x ⬝ᵥ (a *ᵥ x)) = _
  rw [RingHom.map_dotProduct]
  congr 1
  funext k
  exact RingHom.map_mulVec (Rat.castHom ℝ) a x k

variable [Fintype P]

/-- Check a supplied piece and augmented state against every piece in this mode. -/
def checkRationalGeneratorViolation (g : Form ι) (pieces : P → Form (ι ⊕ Unit))
    (i : P) (r : ι ⊕ Unit → ℚ) : Bool :=
  decide ((∀ j, evalRat (pieces j) r ≤ evalRat (pieces i) r) ∧
    0 < evalRat (generatorDerivative g (pieces i)) r)

/-- The rational replay is exact for the supplied index and point, including ties. -/
theorem checkRationalGeneratorViolation_iff (g : Form ι) (pieces : P → Form (ι ⊕ Unit))
    (i : P) (r : ι ⊕ Unit → ℚ) :
    checkRationalGeneratorViolation g pieces i r = true ↔
      (∀ j, eval (pieces j) (fun k => (r k : ℝ)) ≤ eval (pieces i) (fun k => (r k : ℝ))) ∧
      0 < eval (generatorDerivative g (pieces i)) (fun k => (r k : ℝ)) := by
  simp only [checkRationalGeneratorViolation, decide_eq_true_eq, eval_cast_rat,
    Rat.cast_le, Rat.cast_pos]

/-- Along the common generator direction, a tied piece with nonpositive
derivative immediately falls below the violating piece. Strictly lower pieces
stay below it by continuity. Thus every winner has positive derivative on a
nonempty open set. -/
private theorem open_violation {X : Type*} [TopologicalSpace X] (value deriv : P → X → ℝ)
    (vcont : ∀ j, Continuous (value j)) (dcont : ∀ j, Continuous (deriv j))
    (a : X) (i : P) (active : ∀ j, value j a ≤ value i a) (bad : 0 < deriv i a)
    (line : ℝ → X) (start : line 0 = a) (cont : ContinuousAt line 0)
    (quad : P → ℝ)
    (expand : ∀ j t, value j (line t) = value j a + t * deriv j a + t ^ 2 * quad j) :
    ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ ∀ x ∈ O, ∀ j,
      (∀ k, value k x ≤ value j x) → 0 < deriv j x := by
  let O := ⋂ j, {x | value j x < value i x} ∪ {x | 0 < deriv j x}
  have opened : IsOpen O := isOpen_iInter_of_finite fun j =>
    (isOpen_lt (vcont j) (vcont i)).union (isOpen_lt continuous_const (dcont j))
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j,
      value j (line t) < value i (line t) ∨ 0 < deriv j (line t) := by
    apply Filter.eventually_all.2
    intro j
    by_cases positive : 0 < deriv j a
    · have h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv j (line t) :=
        continuousAt_const.eventually_lt ((dcont j).continuousAt.comp cont)
          (by simpa [start] using positive)
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht => Or.inr ht
    by_cases lower : value j a < value i a
    · have h : ∀ᶠ t in 𝓝 (0 : ℝ), value j (line t) < value i (line t) :=
        ((vcont j).continuousAt.comp cont).eventually_lt ((vcont i).continuousAt.comp cont)
          (by simpa [start] using lower)
      exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ ht => Or.inl ht
    have tie := le_antisymm (active j) (not_lt.mp lower)
    have gap := sub_pos.mpr ((not_lt.mp positive).trans_lt bad)
    have linear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv i a - deriv j a + t * (quad i - quad j) := by
      apply continuousAt_const.eventually_lt
      · fun_prop
      · simpa using gap
    filter_upwards [linear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hl ht
    left
    have ht' : 0 < t := ht
    rw [expand, expand, tie]
    nlinarith only [mul_pos ht' hl]
  obtain ⟨t, ht⟩ := near.exists
  refine ⟨O, opened, ⟨line t, mem_iInter.mpr ht⟩, ?_⟩
  intro x hx j win
  exact (mem_iInter.mp hx j).resolve_left (not_lt_of_ge (win i))

private theorem continuous_form_eval (a : Form ι) : Continuous (eval a) := by
  unfold eval
  fun_prop

/-- A real closed-active violation has a rational witness in the same mode.
The witness piece ranges over the entire supplied family. -/
theorem exists_rational_generator_violation (g : Form ι) (pieces : P → Form (ι ⊕ Unit))
    {i : P} {y : ι ⊕ Unit → ℝ} (active : ∀ j, eval (pieces j) y ≤ eval (pieces i) y)
    (bad : 0 < eval (generatorDerivative g (pieces i)) y) :
    ∃ (j : P) (r : ι ⊕ Unit → ℚ), checkRationalGeneratorViolation g pieces j r = true := by
  let v := (liftGenerator g).map (Rat.castHom ℝ) *ᵥ y
  have expand (j : P) (t : ℝ) :
      eval (pieces j) (y + t • v) = eval (pieces j) y +
        t * eval (generatorDerivative g (pieces j)) y + t ^ 2 * eval (pieces j) v := by
    rw [eval_generatorDerivative]
    simp only [eval, v, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  obtain ⟨O, opened, inhabited, violate⟩ := open_violation
    (fun j => eval (pieces j)) (fun j => eval (generatorDerivative g (pieces j)))
    (fun _ => continuous_form_eval _) (fun _ => continuous_form_eval _)
    y i active bad (fun t => y + t • v) (by simp) (by fun_prop)
    (fun j => eval (pieces j) v) expand
  have dense : DenseRange (fun (r : ι ⊕ Unit → ℚ) k => (r k : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨r, hr⟩ := dense.exists_mem_open opened inhabited
  obtain ⟨j, _, top⟩ := Finset.univ.exists_max_image
    (fun k => eval (pieces k) (fun n => (r n : ℝ))) ⟨i, Finset.mem_univ i⟩
  have wins := fun k => top k (Finset.mem_univ k)
  exact ⟨j, r, (checkRationalGeneratorViolation_iff g pieces j r).2
    ⟨wins, violate _ hr j wins⟩⟩

/-- The closed active derivative premise for one mode is equivalent to the
absence of a rational witness across its pieces. -/
theorem activeGeneratorDerivatives_iff_no_rational_violation
    (g : Form ι) (pieces : P → Form (ι ⊕ Unit)) :
    (∀ i y, (∀ j, eval (pieces j) y ≤ eval (pieces i) y) →
      eval (generatorDerivative g (pieces i)) y ≤ 0) ↔
    ¬ ∃ (j : P) (r : ι ⊕ Unit → ℚ), checkRationalGeneratorViolation g pieces j r = true := by
  constructor
  · rintro rows ⟨j, r, witnessed⟩
    obtain ⟨wins, positive⟩ := (checkRationalGeneratorViolation_iff g pieces j r).1 witnessed
    exact positive.not_ge (rows j _ wins)
  · intro none i y wins
    exact le_of_not_gt fun positive =>
      none (exists_rational_generator_violation g pieces wins positive)

/-- info: 'Max.RemeshingQuadraticEnvelope.exists_rational_generator_violation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_rational_generator_violation

/-- info: 'Max.RemeshingQuadraticEnvelope.activeGeneratorDerivatives_iff_no_rational_violation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeGeneratorDerivatives_iff_no_rational_violation

end Max.RemeshingQuadraticEnvelope
