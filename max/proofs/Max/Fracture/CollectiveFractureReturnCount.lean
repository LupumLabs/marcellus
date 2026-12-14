import Max.Fracture.CollectiveFractureSeries
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Infinite

/-! Strict rational samples certify open-interval support in finite full-line envelopes.
The capped-spring example specializes the concentric fracture construction to five zero pins. -/

namespace Max.CollectiveFracture

set_option autoImplicit false

namespace Envelope

/-- Identical copies of one response do not compete with one another. -/
def strictWitness (env : Envelope) (q : Response) (x : ℚ) : Bool :=
  decide (q ∈ env.branches) &&
    env.branches.all (fun p => decide (p = q ∨ q.eval x < p.eval x))

/-- Each full-line branch is paired with one proposed strict rational witness. -/
def checkWitnesses (env : Envelope) (points : List ℚ) : Bool :=
  decide (env.branches.length = points.length) &&
    (env.branches.zip points).all (fun (q, x) => env.strictWitness q x)

theorem strictWitness_openInterval {env : Envelope} {q : Response} {x : ℚ}
    (check : env.strictWitness q x = true) :
    ∃ l r : ℝ, (x : ℝ) ∈ Set.Ioo l r ∧ ∀ y ∈ Set.Ioo l r,
      env.eval y = q.eval y ∧ ∀ p ∈ env.branches, p ≠ q → q.eval y < p.eval y := by
  rcases (Bool.and_eq_true _ _).mp check with ⟨hasBranch, wins⟩
  have hq : q ∈ env.branches := of_decide_eq_true hasBranch
  have continuous (p : Response) : Continuous (fun y : ℝ => p.eval y) := by
    unfold Response.eval
    fun_prop
  have nearby : ∀ᶠ y in nhds (x : ℝ), ∀ p ∈ env.branches.toFinset,
      p ≠ q → q.eval y < p.eval y := by
    apply (Filter.eventually_all_finset _).mpr
    intro p hp
    by_cases same : p = q
    · exact Filter.Eventually.of_forall fun _ different => (different same).elim
    · have score : p = q ∨ q.eval x < p.eval x :=
        of_decide_eq_true (List.all_eq_true.mp wins p (List.mem_toFinset.mp hp))
      have smaller : q.eval (x : ℝ) < p.eval (x : ℝ) := by
        simpa only [← Response.coe_eval, Rat.cast_lt] using score.resolve_left same
      have good : ∀ᶠ y in nhds (x : ℝ), q.eval y < p.eval y :=
        (isOpen_lt (continuous q) (continuous p)).mem_nhds smaller
      exact good.mono fun _ lt _ => lt
  obtain ⟨l, r, interior, allStrict⟩ := nearby.exists_Ioo_subset
  refine ⟨l, r, interior, ?_⟩
  intro y hy
  have strict : ∀ p ∈ env.branches, p ≠ q → q.eval y < p.eval y :=
    fun p hp => allStrict hy p (List.mem_toFinset.mpr hp)
  obtain ⟨p, hp, score⟩ := env.eval_winner y
  have same : p = q := by
    by_contra different
    exact (not_lt_of_ge (env.eval_le_of_mem hq y)) (score.symm ▸ strict p hp different)
  exact ⟨same ▸ score, strict⟩

/-- A response is active if it supplies the value on a nonempty open interval. -/
def Active (env : Envelope) (q : Response) : Prop :=
  ∃ l r : ℝ, l < r ∧ Set.EqOn (fun y : ℝ => env.eval y) q.eval (Set.Ioo l r)

open Polynomial in
private noncomputable def asPolynomial (q : Response) : ℝ[X] :=
  C ((q.stiffness : ℝ) / 2) * (X - C (q.center : ℝ)) ^ 2 + C (q.lower : ℝ)

@[simp] private theorem eval_asPolynomial (q : Response) (x : ℝ) :
    (asPolynomial q).eval x = q.eval x := by
  simp [asPolynomial, Response.eval, div_mul_eq_mul_div]

/-- Agreement with the envelope on an open interval identifies a whole-line branch.
The product of all branch differences has infinitely many roots on that interval. -/
private theorem branch_of_polynomial_support {env : Envelope} {poly : Polynomial ℝ} {l r : ℝ}
    (hlr : l < r) (agrees : Set.EqOn (fun y : ℝ => env.eval y) poly.eval (Set.Ioo l r)) :
    ∃ p ∈ env.branches, (fun x : ℝ => p.eval x) = poly.eval := by
  let factors := env.branches.map fun p => asPolynomial p - poly
  have vanishes : factors.prod = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioo_infinite hlr).mono
    intro y hy
    obtain ⟨p, hp, score⟩ := env.eval_winner y
    change factors.prod.eval y = 0
    rw [Polynomial.eval_list_prod]
    apply List.prod_eq_zero
    have hFactor : asPolynomial p - poly ∈ factors :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    exact List.mem_map.mpr ⟨_, hFactor, by
      rw [Polynomial.eval_sub, eval_asPolynomial, ← score]
      exact sub_eq_zero.mpr (agrees hy)⟩
  obtain ⟨p, hp, equal⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp vanishes)
  refine ⟨p, hp, funext fun x => ?_⟩
  rw [← eval_asPolynomial p, sub_eq_zero.mp equal]

/-- The supported formulas, identified by their values on the whole real line. -/
noncomputable def activeFormulas (env : Envelope) : Finset (ℝ → ℝ) := by
  classical
  exact (env.branches.toFinset.filter env.Active).image fun q x => q.eval x

/-- Any real polynomial coinciding with the envelope on an open interval is
counted by its whole-line evaluation function. -/
theorem mem_activeFormulas_iff {env : Envelope} {poly : Polynomial ℝ} :
    poly.eval ∈ env.activeFormulas ↔
      ∃ l r : ℝ, l < r ∧ Set.EqOn (fun y : ℝ => env.eval y) poly.eval (Set.Ioo l r) := by
  classical
  simp only [activeFormulas, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨p, ⟨_, active⟩, same⟩
    obtain ⟨l, r, hlr, agrees⟩ := active
    exact ⟨l, r, hlr, fun y hy => (agrees hy).trans (congrFun same y)⟩
  · rintro ⟨l, r, hlr, agrees⟩
    obtain ⟨p, hp, same⟩ := branch_of_polynomial_support hlr agrees
    have activeP : env.Active p :=
      ⟨l, r, hlr, fun y hy => (agrees hy).trans (congrFun same y).symm⟩
    exact ⟨p, ⟨hp, activeP⟩, same⟩

noncomputable def activeCount (env : Envelope) : ℕ := env.activeFormulas.card

private theorem witness_of_check {env : Envelope} {points : List ℚ}
    (check : env.checkWitnesses points = true) {q : Response} (mem : q ∈ env.branches) :
    ∃ x : ℚ, env.strictWitness q x = true := by
  rcases (Bool.and_eq_true _ _).mp check with ⟨lengths, wins⟩
  have sizes : env.branches.length = points.length := of_decide_eq_true lengths
  obtain ⟨i, hi, hq⟩ := List.getElem_of_mem mem
  have hz : i < (env.branches.zip points).length := by
    simpa only [List.length_zip, ← sizes, min_self] using hi
  have valid := List.all_eq_true.mp wins _ (List.getElem_mem (l := env.branches.zip points) hz)
  rw [List.getElem_zip, hq] at valid
  exact ⟨_, valid⟩

/-- Exact count from a complete branch list and one strict sample per response. -/
theorem activeCount_eq_card_of_witnesses {env : Envelope} {points : List ℚ}
    (check : env.checkWitnesses points = true) :
    env.activeCount = env.branches.toFinset.card := by
  classical
  have allActive (q : Response) (mem : q ∈ env.branches.toFinset) : env.Active q := by
    obtain ⟨_, valid⟩ := witness_of_check check (List.mem_toFinset.mp mem)
    obtain ⟨l, r, interior, agrees⟩ := strictWitness_openInterval valid
    exact ⟨l, r, interior.1.trans interior.2, fun y hy => (agrees y hy).1⟩
  have allKept : env.branches.toFinset.filter env.Active = env.branches.toFinset := by
    ext q
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact allActive q
  rw [activeCount, activeFormulas, allKept]
  apply Finset.card_image_of_injOn
  intro p hp q hq same
  by_contra different
  obtain ⟨x, valid⟩ := witness_of_check check (List.mem_toFinset.mp hp)
  obtain ⟨l, r, interior, agrees⟩ := strictWitness_openInterval valid
  exact (ne_of_lt ((agrees _ interior).2 q (List.mem_toFinset.mp hq) (Ne.symm different)))
    (congrFun same (x : ℝ))

end Envelope

namespace ReturnCount

open Envelope

/-- Five separate edges of stiffness 2 to zero pins, with the listed charges. -/
def zeroPinEnergy (y : ℝ) : ℝ :=
  min (y ^ 2) 1 + min (y ^ 2) 4 + min (y ^ 2) 9 + min (y ^ 2) 16 + min (y ^ 2) 25

/-- Cap prefixes of the five pin branches. Each branch is a full-line quadratic or constant. -/
def star : Envelope := ⟨.constant 55, [
  .quadratic 10 0 0 (by decide), .quadratic 8 0 1 (by decide),
  .quadratic 6 0 5 (by decide), .quadratic 4 0 14 (by decide),
  .quadratic 2 0 30 (by decide)]⟩

private theorem prefixStep (t cap rest upper : ℝ) (bound : rest ≤ upper)
    (equal : t ≤ cap → rest = upper) :
    min (t + upper) (cap + rest) = min t cap + rest := by
  rcases le_total t cap with intact | ruptured
  · rw [equal intact, min_eq_left (add_le_add intact (le_refl upper)), min_eq_left intact]
  · rw [min_eq_right (add_le_add ruptured bound), min_eq_right ruptured]

private theorem capPrefixes (t : ℝ) :
    min (5*t) (min (4*t+1) (min (3*t+5) (min (2*t+14) (min (t+30) 55)))) =
      min t 1 + min t 4 + min t 9 + min t 16 + min t 25 := by
  have last : min (t+30) 55 = min t 25 + 30 := by
    rw [← min_add_add_right]
    norm_num
  have fourth : min (2*t+14) (min t 25 + 30) = min t 16 + min t 25 + 14 := by
    have h := prefixStep t 16 (min t 25) t (min_le_left _ _) fun ht =>
      min_eq_left (show t ≤ 25 by linarith)
    rw [show 2*t+14 = (t+t)+14 by ring, show min t 25+30 = (16+min t 25)+14 by ring,
      min_add_add_right, h]
  have third : min (3*t+5) (min t 16 + min t 25 + 14) =
      min t 9 + min t 16 + min t 25 + 5 := by
    have h := prefixStep t 9 (min t 16 + min t 25) (2*t)
      (by linarith [min_le_left t 16, min_le_left t 25]) fun ht => by
        rw [min_eq_left (show t ≤ 16 by linarith), min_eq_left (show t ≤ 25 by linarith)]
        ring
    rw [show 3*t+5 = (t+2*t)+5 by ring,
      show min t 16 + min t 25 + 14 = (9 + (min t 16 + min t 25)) + 5 by ring,
      min_add_add_right, h]
    ring
  have second : min (4*t+1) (min t 9 + min t 16 + min t 25 + 5) =
      min t 4 + min t 9 + min t 16 + min t 25 + 1 := by
    have h := prefixStep t 4 (min t 9 + min t 16 + min t 25) (3*t)
      (by linarith [min_le_left t 9, min_le_left t 16, min_le_left t 25]) fun ht => by
        rw [min_eq_left (show t ≤ 9 by linarith), min_eq_left (show t ≤ 16 by linarith),
          min_eq_left (show t ≤ 25 by linarith)]
        ring
    rw [show 4*t+1 = (t+3*t)+1 by ring,
      show min t 9 + min t 16 + min t 25 + 5 = (4 + (min t 9 + min t 16 + min t 25)) + 1 by ring,
      min_add_add_right, h]
    ring
  have first : min (5*t) (min t 4 + min t 9 + min t 16 + min t 25 + 1) =
      min t 1 + min t 4 + min t 9 + min t 16 + min t 25 := by
    have h := prefixStep t 1 (min t 4 + min t 9 + min t 16 + min t 25) (4*t)
      (by linarith [min_le_left t 4, min_le_left t 9, min_le_left t 16, min_le_left t 25]) fun ht => by
        rw [min_eq_left (show t ≤ 4 by linarith), min_eq_left (show t ≤ 9 by linarith),
          min_eq_left (show t ≤ 16 by linarith), min_eq_left (show t ≤ 25 by linarith)]
        ring
    rw [show 5*t = t+4*t by ring,
      show min t 4 + min t 9 + min t 16 + min t 25 + 1 =
        1 + (min t 4 + min t 9 + min t 16 + min t 25) by ring, h]
    ring
  rw [last, fourth, third, second, first]

/-- The six prefix branches give exactly the cap sum at every real coordinate. -/
theorem star_eval (y : ℝ) : star.eval y = zeroPinEnergy y := by
  unfold zeroPinEnergy
  change min ((Response.quadratic 10 0 0 (by decide)).eval y)
    (min ((Response.quadratic 8 0 1 (by decide)).eval y)
      (min ((Response.quadratic 6 0 5 (by decide)).eval y)
        (min ((Response.quadratic 4 0 14 (by decide)).eval y)
          (min ((Response.quadratic 2 0 30 (by decide)).eval y) ((Response.constant 55).eval y))))) = _
  simp only [Response.eval_quadratic, Response.eval_constant]
  norm_num [← div_mul_eq_mul_div]
  exact capPrefixes (y ^ 2)

theorem star_minimum : star.minimum = 0 := by decide +kernel

theorem zeroPinEnergy_minimum : IsLeast (Set.range zeroPinEnergy) 0 := by
  refine ⟨⟨0, by norm_num [zeroPinEnergy]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  simpa only [star_minimum, Rat.cast_zero, star_eval] using star.minimum_le_eval y

def concentric : Envelope := star.retain 200 (by decide)

theorem concentric_physical (x : ℝ) :
    concentric.eval x = (star.advance 200 (by decide) 55).eval x := by
  rw [advance_eval, star_minimum]
  have bound := concentric.eval_le_of_mem (q := .constant 55) (by decide) x
  simpa only [concentric, Response.eval_constant, Rat.cast_zero, add_zero, min_eq_left]
    using (min_eq_left bound).symm

def shiftedPin : Envelope := ⟨.quadratic 2 (-6) 0 (by decide), [.constant 36]⟩

theorem shiftedPin_eval (x : ℝ) : shiftedPin.eval x = min ((x + 6) ^ 2) 36 := by
  change min ((Response.constant 36).eval x) ((Response.quadratic 2 (-6) 0 (by decide)).eval x) = _
  simp only [Response.eval_constant, Response.eval_quadratic]
  norm_num [sub_neg_eq_add, min_comm]

def joined : Envelope := concentric.add shiftedPin

/-- Internal free coordinates are x at the join and y at the five-pin parent. -/
noncomputable def joinedEnergy (x y : ℝ) : ℝ :=
  zeroPinEnergy y + min (200 * (x - y) ^ 2 / 2) 55 + min ((x + 6) ^ 2) 36

/-- Exact conditional energy for the two physical children, with the join fixed at x. -/
theorem joined_physical (x : ℝ) : IsLeast (Set.range (joinedEnergy x)) (joined.eval x) := by
  rw [joined, eval_add, concentric_physical, shiftedPin_eval]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, score⟩ := star.advance_attained 200 (by decide) 55 x
    exact ⟨y, by rw [joinedEnergy, score, star_eval]; norm_num⟩
  · rintro _ ⟨y, rfl⟩
    have bound := star.advance_le 200 (by decide) 55 x y
    simpa only [joinedEnergy, star_eval, Rat.cast_ofNat] using
      add_le_add bound (le_refl (min ((x + 6) ^ 2) 36))

private def joinedPoints : List ℚ :=
  [-6, 18, -1/2, 1/2, -3/2, 3/2, -5/2, 5/2, -7/2, 7/2, -9/2, 9/2]

set_option maxRecDepth 4096 in
theorem joined_witnesses : joined.checkWitnesses joinedPoints = true := by decide +kernel

theorem active_counts :
    concentric.activeCount = 6 ∧ shiftedPin.activeCount = 2 ∧ joined.activeCount = 12 := by
  have hc : concentric.checkWitnesses [6, 1/2, 3/2, 5/2, 7/2, 9/2] = true := by decide +kernel
  have hp : shiftedPin.checkWitnesses [-6, 18] = true := by decide +kernel
  exact ⟨(activeCount_eq_card_of_witnesses hc).trans (by decide +kernel),
    (activeCount_eq_card_of_witnesses hp).trans (by decide +kernel),
    (activeCount_eq_card_of_witnesses joined_witnesses).trans (by decide +kernel)⟩

theorem joined_minimum : joined.minimum = 207/7 := by decide +kernel

theorem joined_minimum_at : joined.eval (-26/21 : ℝ) = 207/7 := by
  have score : joined.eval (-26/21 : ℚ) = 207/7 := by decide +kernel
  simpa only [coe_eval, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
    congrArg (fun c : ℚ => (c : ℝ)) score

theorem joinedEnergy_minimum :
    IsLeast (Set.range (fun xy : ℝ × ℝ => joinedEnergy xy.1 xy.2)) (207/7) := by
  obtain ⟨y, hy⟩ := (joined_physical (-26/21)).1
  refine ⟨⟨(-26/21, y), hy.trans joined_minimum_at⟩, ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have lower : (207/7 : ℝ) ≤ joined.eval x := by
    simpa only [joined_minimum, Rat.cast_div, Rat.cast_ofNat] using joined.minimum_le_eval x
  exact lower.trans ((joined_physical x).2 (Set.mem_range_self y))

def outgoing : Envelope := joined.advance 112896 (by decide) (430/7)

theorem outgoing_reset : (430/7 : ℚ) + joined.minimum = 91 := by decide +kernel

/-- The full tree energy, with the root coordinate fixed and the two internal
free coordinates given in order from the root. -/
noncomputable def treeEnergy (x : ℝ) (internal : ℝ × ℝ) : ℝ :=
  joinedEnergy internal.1 internal.2 +
    min (112896 * (x - internal.1) ^ 2 / 2) (430/7)

theorem outgoing_physical (x : ℝ) : IsLeast (Set.range (treeEnergy x)) (outgoing.eval x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := joined.advance_attained 112896 (by decide) (430/7) x
    obtain ⟨y, hy⟩ := (joined_physical z).1
    refine ⟨(z, y), ?_⟩
    simpa only [treeEnergy, hy, outgoing, Rat.cast_ofNat, Rat.cast_div] using hz.symm
  · rintro _ ⟨⟨z, y⟩, rfl⟩
    have lower : joined.eval z ≤ joinedEnergy z y :=
      (joined_physical z).2 (Set.mem_range_self y)
    have edge := joined.advance_le 112896 (by decide) (430/7) x z
    simpa only [outgoing, treeEnergy, Rat.cast_ofNat, Rat.cast_div] using
      edge.trans (add_le_add lower le_rfl)

set_option maxRecDepth 4096 in
theorem outgoing_witnesses : outgoing.checkWitnesses (joinedPoints ++ [18]) = true := by
  decide +kernel

theorem outgoing_leftTail_witness : outgoing.strictWitness (.constant 91) (-18) = true := by
  decide +kernel

theorem outgoing_activeCount : outgoing.activeCount = 12 :=
  (activeCount_eq_card_of_witnesses outgoing_witnesses).trans (by decide +kernel)

/-- The proposed square-root inequality fails with an exact arithmetic gap. -/
theorem activeCount_join_counterexample :
    (Real.sqrt ((concentric.activeCount : ℝ) - 1) +
      Real.sqrt ((shiftedPin.activeCount : ℝ) - 1)) ^ 2 < (joined.activeCount : ℝ) - 1 := by
  rcases active_counts with ⟨hc, hp, hj⟩
  rw [hc, hp, hj]
  norm_num
  have square : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have gap : (20 : ℝ) < 25 := by norm_num
  have positive : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  nlinarith

end ReturnCount

end Max.CollectiveFracture

/-- info: 'Max.CollectiveFracture.Envelope.strictWitness_openInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.Envelope.strictWitness_openInterval

/-- info: 'Max.CollectiveFracture.Envelope.mem_activeFormulas_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.Envelope.mem_activeFormulas_iff

/-- info: 'Max.CollectiveFracture.Envelope.activeCount_eq_card_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.Envelope.activeCount_eq_card_of_witnesses

/-- info: 'Max.CollectiveFracture.ReturnCount.activeCount_join_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.ReturnCount.activeCount_join_counterexample

/-- info: 'Max.CollectiveFracture.ReturnCount.outgoing_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.ReturnCount.outgoing_physical

/-- info: 'Max.CollectiveFracture.ReturnCount.outgoing_activeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.ReturnCount.outgoing_activeCount
