import Max.Fracture.CollectiveFractureLoadArithmetic
import Max.Fracture.CollectiveFractureLoadBinding

/-! Acceptance invariants for the load registration and intact-energy prefix scans. -/

namespace Max.CollectiveFracture.LoadScans

open Aeneas.Std Result ControlFlow
open MaxCollectiveFractureSource
open MaxCollectiveFractureSource.collective_fracture
open MaxCollectiveFractureSource.fracture_load_interval
open NativeArithmetic NativeTrace ReplayLogic LoadArithmetic LoadBinding
open NativeForest (den_positive)

set_option autoImplicit false

theorem one_denominator : 0 < ONE.denominator.val := by norm_num [ONE]

@[simp] theorem one_value : rationalValue ONE = 1 := by
  norm_num [ONE, rationalValue]

private theorem require_success {test : Option Bool} {err : fracture_load_interval.Error}
    (run : fracture_load_interval.require test err = ok (.Ok ())) : test = some true := by
  cases test with
  | none => cases run
  | some b => cases b <;> simp_all [fracture_load_interval.require]

private theorem same_spring_sound {base observed : Option ParentSpring}
    (run : same_spring base observed = ok true) :
    observed.map rawSpringData = base.map rawSpringData := by
  cases base with
  | none => cases observed <;> simp_all [same_spring]
  | some first =>
    cases observed with
    | none => simp [same_spring] at run
    | some second =>
      simp only [same_spring] at run
      iterate 5 (split at run <;> try cases run)
      rename_i parent firstK secondK firstC secondC
      obtain ⟨same, kRun, run⟩ := bind_accept run
      cases same
      · cases run
      have k := word_equal_sound (den_positive (by simpa using firstK))
        (den_positive (by simpa using secondK)) kRun
      have c := word_equal_sound (den_positive (by simpa using firstC))
        (den_positive (by simpa using secondC)) run
      simp [rawSpringData, parent, k, c]

private theorem registration_row_sound {base observed : Vertex} {parameter delta : Rational} {i : Usize}
    (tp : 0 < parameter.denominator.val)
    (run : check_registration_row base observed parameter delta i = ok (.Ok ())) :
    RegisteredRow base observed (rationalValue parameter) (rationalValue delta) ∧
      0 < delta.denominator.val := by
  unfold check_registration_row at run
  obtain ⟨same, springRun, run⟩ := bind_accept run
  cases same
  · cases run
  simp only [↓reduceIte] at run
  split at run
  · cases run
  next deltaDen =>
    have dp := den_positive deltaDen
    refine ⟨⟨same_spring_sound springRun, ?_⟩, dp⟩
    cases baseAnchor : base.anchor <;> cases observedAnchor : observed.anchor <;>
      simp only [baseAnchor, observedAnchor] at run
    · rfl
    · cases run
    · cases run
    next a b =>
      split at run
      · cases run
      next baseDen =>
        split at run
        · cases run
        next observedDen =>
          obtain ⟨result, shift, okRun⟩ := bind_accept run
          rw [require_success okRun] at shift
          have anchor := shift_matches_sound (den_positive baseDen) tp dp
            (den_positive observedDen) shift
          simpa using anchor

structure RegistrationChecks (tables : Registration) (parameter : Rational) : Prop where
  observed_length : tables.observed.length = tables.base.length
  displacement_length : tables.displacement.length = tables.base.length
  row (j : Nat) (inside : j < tables.base.length) :
    RegisteredRow (vertexAt tables.base j) (vertexAt tables.observed j)
      (rationalValue parameter) (rationalValue (liftAt tables.displacement j)) ∧
      0 < (liftAt tables.displacement j).denominator.val

theorem registration_sound {tables : Registration} {parameter : Rational}
    (tp : 0 < parameter.denominator.val)
    (run : check_registration tables parameter = ok (.Ok ())) : RegistrationChecks tables parameter := by
  unfold check_registration at run
  dsimp only at run
  split at run
  · cases run
  next sameRows =>
    split at run
    · cases run
    next sameLift =>
      have rows : tables.observed.length = tables.base.length := by
        simpa only [bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv, Slice.len_val] using sameRows
      have lift : tables.displacement.length = tables.base.length := by
        simpa only [bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv, Slice.len_val] using sameLift
      refine ⟨rows, lift, ?_⟩
      let fact (j : Nat) := RegisteredRow (vertexAt tables.base j) (vertexAt tables.observed j)
          (rationalValue parameter) (rationalValue (liftAt tables.displacement j)) ∧
        0 < (liftAt tables.displacement j).denominator.val
      change ∀ j < tables.base.length, fact j
      let body := check_registration_loop.body tables.base tables.observed tables.displacement parameter
      let invariant (i : Usize) := ∀ j < i.val, fact j
      refine loop_accept body invariant (okPost (fun _ => ∀ j < tables.base.length, fact j))
        ?_ 0#usize (fun j hj => False.elim (Nat.not_lt_zero j hj)) (.Ok ()) run
      intro i prior flow step
      unfold body check_registration_loop.body at step
      dsimp only at step
      split at step
      next past =>
        have length : tables.base.length ≤ i.val := by
          simpa only [ge_iff_le, UScalar.le_equiv, Slice.len_val] using past
        obtain rfl := Result.ok.inj step
        exact fun j hj => prior j (hj.trans_le length)
      next _ =>
        obtain ⟨base, readBase, step⟩ := bind_accept step
        obtain ⟨observed, readObserved, step⟩ := bind_accept step
        obtain ⟨delta, readDelta, step⟩ := bind_accept step
        obtain ⟨result, rowRun, step⟩ := bind_accept step
        cases result with
        | Err err =>
          obtain rfl := Result.ok.inj step
          trivial
        | Ok value =>
          cases value
          obtain ⟨next, inc, step⟩ := bind_accept step
          obtain rfl := Result.ok.inj step
          apply extend_prefix (by simpa using add_value inc) prior
          simpa only [fact, vertex_sound readBase, vertex_sound readObserved, lift_sound readDelta] using
            registration_row_sound tp rowRun

private theorem contribution {vertex : Vertex} {lift : Slice Rational} {i : Usize}
    {prior next : Rational}
    (hp : 0 < prior.denominator.val) (hn : 0 < next.denominator.val)
    (hd : ∀ j < lift.length, 0 < (liftAt lift j).denominator.val)
    (hk : ∀ s, vertex.parent = some s → 0 < s.stiffness.denominator.val)
    {out : Option Bool}
    (run : (match vertex.parent with
      | none => do
        let b ← arithmetic.word_at_most prior next
        ok (some b)
      | some spring => do
        let child ← lift.index_usize i
        let parent ← lift.index_usize spring.vertex
        arithmetic.elastic_le_prefix spring.stiffness child parent prior next) = ok out)
    (accepted : out = some true) :
    (rationalValue prior : ℝ) + vertexEnergy vertex lift i.val ≤ (rationalValue next : ℝ) := by
  subst out
  unfold vertexEnergy
  cases parent : vertex.parent with
  | none =>
    rw [parent] at run
    obtain ⟨checked, compare, result⟩ := bind_accept run
    cases result
    simpa using (show (rationalValue prior : ℝ) ≤ (rationalValue next : ℝ) by
      exact_mod_cast word_at_most_sound hp hn compare)
  | some spring =>
    rw [parent] at run
    obtain ⟨child, readChild, run⟩ := bind_accept run
    obtain ⟨par, readParent, run⟩ := bind_accept run
    have childDen := hd i.val (List.getElem?_eq_some_iff.mp (read_value readChild)).1
    have parentDen := hd spring.vertex.val (List.getElem?_eq_some_iff.mp (read_value readParent)).1
    rw [lift_sound readChild] at childDen
    rw [lift_sound readParent] at parentDen
    have bound := elastic_le_prefix_sound (hk spring parent) childDen parentDen hp hn run
    simp only [Option.map_some, Option.getD_some, lift_sound readChild, lift_sound readParent]
    exact_mod_cast bound

/-- Each prefix covers the energy of every current spring whose child has been visited. -/
theorem intact_sound {tables : Intact} {upper : Rational} {trace : Trace} {left : Rational}
    (base : NativeForest.Accepted tables.vertices trace left)
    (liftDen : ∀ j < tables.displacement.length, 0 < (liftAt tables.displacement j).denominator.val)
    (run : check_intact tables = ok (.Ok upper)) :
    0 < upper.denominator.val ∧
      (∑ i ∈ Finset.range tables.vertices.length, rowEnergy tables.vertices tables.displacement i) ≤
        (rationalValue upper : ℝ) := by
  unfold check_intact at run
  dsimp only at run
  split at run
  · cases run
  next _ =>
    let body (s : Rational × Usize) :=
      check_intact_loop.body tables.vertices tables.displacement tables.«prefix» s.1 s.2
    let sum (i : Nat) := ∑ j ∈ Finset.range i, rowEnergy tables.vertices tables.displacement j
    let invariant (s : Rational × Usize) :=
      s.2.val ≤ tables.vertices.length ∧ 0 < s.1.denominator.val ∧ sum s.2.val ≤ (rationalValue s.1 : ℝ)
    refine loop_accept body invariant (okPost (fun value =>
      0 < value.denominator.val ∧ sum tables.vertices.length ≤ (rationalValue value : ℝ)))
      ?_ (ZERO, 0#usize) ?_ (.Ok upper) run
    · rintro ⟨prior, i⟩ ⟨within, hp, credit⟩ flow step
      unfold body check_intact_loop.body at step
      dsimp only at step within hp credit
      split at step
      next past =>
        have reached : i.val = tables.vertices.length := le_antisymm within (by
          simpa only [ge_iff_le, UScalar.le_equiv, Slice.len_val] using past)
        obtain rfl := Result.ok.inj step
        exact ⟨hp, reached ▸ credit⟩
      next before =>
        have inside : i.val < tables.vertices.length := by
          simpa only [ge_iff_le, UScalar.le_equiv, Slice.len_val, not_le] using before
        obtain ⟨next, _, step⟩ := bind_accept step
        split at step
        · obtain rfl := Result.ok.inj step
          trivial
        next nextDen =>
          have hn := den_positive nextDen
          obtain ⟨vertex, read, step⟩ := bind_accept step
          obtain ⟨out, check, step⟩ := bind_accept step
          obtain ⟨result, required, step⟩ := bind_accept step
          cases result with
          | Err err =>
            obtain rfl := Result.ok.inj step
            trivial
          | Ok value =>
            cases value
            obtain ⟨idx, inc, step⟩ := bind_accept step
            obtain rfl := Result.ok.inj step
            have advance : idx.val = i.val + 1 := by simpa using add_value inc
            have v := vertex_sound read
            have stiffness s (h : vertex.parent = some s) : 0 < s.stiffness.denominator.val := by
              exact ((base.vertex_valid ⟨i.val, inside⟩).parent s (by simpa only [v] using h)).stiffness_den
            have charge := contribution hp hn liftDen stiffness check (require_success required)
            refine ⟨by change idx.val ≤ tables.vertices.length; omega, hn, ?_⟩
            change sum idx.val ≤ (rationalValue next : ℝ)
            simp only [advance, sum, Finset.sum_range_succ]
            exact le_trans (add_le_add credit le_rfl) (by simpa only [rowEnergy, v] using charge)
    · refine ⟨Nat.zero_le _, by norm_num [ZERO], ?_⟩
      change sum 0 ≤ (rationalValue ZERO : ℝ)
      norm_num [sum, ZERO, rationalValue]

end Max.CollectiveFracture.LoadScans
