import Navier.ProbeImpedance.Source
import Navier.ProbeImpedance.Closure

/-! Sparse assembly from the checked point updates of the impedance checker. -/

namespace Navier.ProbeImpedance

open LocalVelocity Aeneas Aeneas.Std Result
open NavierProbeImpedanceSource.local_velocity.impedance_words
open scoped BigOperators

variable {V E : Type*}

/-- The sparse edge order and its two signed current columns, extended by zero. -/
structure SparseCurrentWords (E : Type*) where
  edges : List E
  nodup : edges.Nodup
  left : E → I64
  right : E → I64
  omitted : ∀ e, e ∉ edges → (left e).val = 0 ∧ (right e).val = 0

/-- The initial value of the native Gram accumulator. -/
def zeroGram : ImpedanceGramWords := ⟨0#i128, 0#i128, 0#i128⟩

/-- A successful chain of the extracted Gram updates in the listed edge order.
The words and outlet flag in each call are fixed by that edge. -/
inductive CheckedGramFold (G : GroundedGraph V E) (left right : E → I64) :
    List E → ImpedanceGramWords → ImpedanceGramWords → Prop
  | nil (initial : ImpedanceGramWords) : CheckedGramFold G left right [] initial initial
  | cons {e : E} {edges : List E} {initial next final : ImpedanceGramWords}
      (step : accumulate_current_gram initial (left e) (right e) (G.head e).isNone =
        ok (some next))
      (rest : CheckedGramFold G left right edges next final) :
      CheckedGramFold G left right (e :: edges) initial final

private theorem CheckedGramFold.values {G : GroundedGraph V E} {left right : E → I64}
    {edges : List E} {initial final : ImpedanceGramWords}
    (checked : CheckedGramFold G left right edges initial final) :
    final.lower.val = initial.lower.val +
      (edges.map fun e => doubledResistance G e * ((left e).val * (left e).val)).sum ∧
    final.cross.val = initial.cross.val +
      (edges.map fun e => doubledResistance G e * ((left e).val * (right e).val)).sum ∧
    final.upper.val = initial.upper.val +
      (edges.map fun e => doubledResistance G e * ((right e).val * (right e).val)).sum := by
  induction checked with
  | nil initial => simp
  | @cons e edges initial next final step _ ih =>
    obtain ⟨lower, cross, upper⟩ :=
      accumulate_current_gram_accepted initial next (left e) (right e) (G.head e).isNone step
    obtain ⟨lowerRest, crossRest, upperRest⟩ := ih
    simp only [List.map_cons, List.sum_cons, ← add_assoc, doubledResistance]
    exact ⟨by rw [lowerRest, lower]; rfl, by rw [crossRest, cross]; rfl,
      by rw [upperRest, upper]; rfl⟩

private theorem sparse_sum [Fintype E] (edges : List E) (nodup : edges.Nodup)
    (term : E → ℤ) (omitted : ∀ e, e ∉ edges → term e = 0) :
    (edges.map term).sum = ∑ e, term e := by
  classical
  rw [← List.sum_toFinset term nodup]
  exact Finset.sum_subset (Finset.subset_univ _) fun e _ missing =>
    omitted e (by simpa only [List.mem_toFinset] using missing)

private theorem SparseCurrentWords.gram_sum [Fintype E] (words : SparseCurrentWords E)
    (G : GroundedGraph V E) (left right : E → I64)
    (leftZero : ∀ e, e ∉ words.edges → (left e).val = 0) :
    (words.edges.map fun e => doubledResistance G e * ((left e).val * (right e).val)).sum =
      gramWord G (fun e => (left e).val) (fun e => (right e).val) := by
  apply sparse_sum words.edges words.nodup
  intro e missing
  simp [leftZero e missing]

/-- Starting from zero, the actual checked updates compute the full graph Gram sums.
This includes an empty traversal and any order in which all checked calls succeed. -/
theorem SparseCurrentWords.gram_values [Fintype E] (words : SparseCurrentWords E)
    {G : GroundedGraph V E} {gram : ImpedanceGramWords}
    (checked : CheckedGramFold G words.left words.right words.edges zeroGram gram) :
    gram.lower.val = gramWord G (fun e => (words.left e).val) (fun e => (words.left e).val) ∧
    gram.cross.val = gramWord G (fun e => (words.left e).val) (fun e => (words.right e).val) ∧
    gram.upper.val = gramWord G (fun e => (words.right e).val) (fun e => (words.right e).val) := by
  have zero : (0#i128 : I128).val = 0 := rfl
  have lower := words.gram_sum G words.left words.left fun e h => (words.omitted e h).1
  have cross := words.gram_sum G words.left words.right fun e h => (words.omitted e h).1
  have upper := words.gram_sum G words.right words.right fun e h => (words.omitted e h).2
  simpa only [zeroGram, zero, zero_add, lower, cross, upper] using checked.values

/-- The Gram correspondence used by the impedance goal witness follows from the
checked sparse traversal and identification of its two current columns. -/
theorem SparseCurrentWords.gram_correspondence [DecidableEq V] [Fintype E]
    (words : SparseCurrentWords E) {G : GroundedGraph V E} (columns : CurrentColumns G)
    (left : columns.left = fun e => (words.left e).val)
    (right : columns.right = fun e => (words.right e).val) {gram : ImpedanceGramWords}
    (checked : CheckedGramFold G words.left words.right words.edges zeroGram gram) :
    GramCorrespondence columns gram := by
  obtain ⟨lower, cross, upper⟩ := words.gram_values checked
  exact ⟨by simpa only [left] using lower, by simpa only [left, right] using cross,
    by simpa only [right] using upper⟩

theorem CheckedGramFold.empty {G : GroundedGraph V E} {left right : E → I64}
    {initial final : ImpedanceGramWords} (checked : CheckedGramFold G left right [] initial final) :
    final = initial := by
  cases checked
  rfl

/-- The Gram words are identical for any two accepted orders of the same columns,
even if the orders list different zero-current edges. -/
theorem SparseCurrentWords.gram_eq_of_accepted [Fintype E] {G : GroundedGraph V E}
    (first second : SparseCurrentWords E) (left : first.left = second.left)
    (right : first.right = second.right) {firstGram secondGram : ImpedanceGramWords}
    (firstChecked : CheckedGramFold G first.left first.right first.edges zeroGram firstGram)
    (secondChecked : CheckedGramFold G second.left second.right second.edges zeroGram secondGram) :
    firstGram = secondGram := by
  obtain ⟨firstLower, firstCross, firstUpper⟩ := first.gram_values firstChecked
  obtain ⟨secondLower, secondCross, secondUpper⟩ := second.gram_values secondChecked
  simp only [left, right] at firstLower firstCross firstUpper
  have lower := IScalar.eq_of_val_eq (firstLower.trans secondLower.symm)
  have cross := IScalar.eq_of_val_eq (firstCross.trans secondCross.symm)
  have upper := IScalar.eq_of_val_eq (firstUpper.trans secondUpper.symm)
  cases firstGram
  cases secondGram
  congr 1

private def vertexContribution [DecidableEq V] (G : GroundedGraph V E)
    (v : V) (e : E) (current : ℤ) : ℤ :=
  (if G.head e = some v then current else 0) - (if G.tail e = v then current else 0)

/-- At a fixed vertex, an edge contributes the checked tail subtraction followed by
the checked head addition, for whichever endpoints are that vertex. -/
def CheckedVertexUpdate [DecidableEq V] (G : GroundedGraph V E) (v : V) (e : E)
    (current : I64) (initial final : I128) : Prop :=
  ∃ afterTail : I128,
    (if G.tail e = v then accumulate_current_balance initial current false = ok (some afterTail)
     else afterTail = initial) ∧
    (if G.head e = some v then accumulate_current_balance afterTail current true = ok (some final)
     else final = afterTail)

private theorem CheckedVertexUpdate.value [DecidableEq V] {G : GroundedGraph V E}
    {v : V} {e : E} {current : I64} {initial final : I128}
    (checked : CheckedVertexUpdate G v e current initial final) :
    final.val = initial.val + vertexContribution G v e current.val := by
  obtain ⟨afterTail, tailStep, headStep⟩ := checked
  have tailValue : afterTail.val = initial.val - (if G.tail e = v then current.val else 0) := by
    by_cases tail : G.tail e = v
    · rw [if_pos tail] at tailStep ⊢
      simpa only [Bool.false_eq_true, if_false, sub_eq_add_neg] using
        accumulate_current_balance_accepted initial current false afterTail tailStep
    · rw [if_neg tail] at tailStep ⊢
      simp [tailStep]
  have headValue : final.val = afterTail.val + (if G.head e = some v then current.val else 0) := by
    by_cases head : G.head e = some v
    · rw [if_pos head] at headStep ⊢
      simpa only [if_true] using
        accumulate_current_balance_accepted afterTail current true final headStep
    · rw [if_neg head] at headStep ⊢
      simp [headStep]
  rw [headValue, tailValue, vertexContribution]
  ring

/-- The extracted sparse balance updates projected to one column and one vertex. -/
inductive CheckedBalanceFold [DecidableEq V] (G : GroundedGraph V E) (v : V) (words : E → I64) :
    List E → I128 → I128 → Prop
  | nil (initial : I128) : CheckedBalanceFold G v words [] initial initial
  | cons {e : E} {edges : List E} {initial next final : I128}
      (step : CheckedVertexUpdate G v e (words e) initial next)
      (rest : CheckedBalanceFold G v words edges next final) :
      CheckedBalanceFold G v words (e :: edges) initial final

private theorem CheckedBalanceFold.value [DecidableEq V] {G : GroundedGraph V E}
    {v : V} {words : E → I64} {edges : List E} {initial final : I128}
    (checked : CheckedBalanceFold G v words edges initial final) :
    final.val = initial.val + (edges.map fun e => vertexContribution G v e (words e).val).sum := by
  induction checked with
  | nil initial => simp
  | cons step _ ih =>
    simp only [List.map_cons, List.sum_cons, ← add_assoc, ← step.value]
    exact ih

/-- The reference load at an active vertex. A shared face has the unit positive
current word and an outlet has twice that word. Inlets and sealed faces are absent. -/
def referenceLoadWord [DecidableEq V] (G : GroundedGraph V E) (face : Option E) (v : V) : ℤ :=
  face.elim 0 fun e =>
    vertexContribution G v e (if (G.head e).isNone then 2 * (scale : ℤ) else (scale : ℤ))

private theorem referenceLoad_decode [DecidableEq V] (G : GroundedGraph V E) (e : E)
    (conductance : G.conductance e = if (G.head e).isNone then 2 else 1) :
    decodeLoad (referenceLoadWord G (some e)) = fun v => -faceLoad G e v := by
  funext v
  simp only [decodeLoad, referenceLoadWord, Option.elim_some, vertexContribution,
    faceLoad, conductance, GroundedGraph.incidence]
  cases ground : (G.head e).isNone <;>
    by_cases head : G.head e = some v <;>
    by_cases tail : G.tail e = v <;>
    norm_num [ground, head, tail, scale]

/-- The word added by the reference pass to subtract the load of an active face. -/
def subtractReferenceWord (G : GroundedGraph V E) (e : E) : I64 :=
  if (G.head e).isNone then (- (2 * (scale : ℤ)))#i64 else (- (scale : ℤ))#i64

private theorem subtractReferenceWord_value (G : GroundedGraph V E) (e : E) :
    (subtractReferenceWord G e).val = - (if (G.head e).isNone then 2 * (scale : ℤ) else (scale : ℤ)) := by
  unfold subtractReferenceWord
  split <;> rfl

/-- For a present face the native reference pass sends a subtracting word in
its column and a zero word in the other column. An absent face is skipped. -/
def CheckedReferenceUpdate [DecidableEq V] (G : GroundedGraph V E) (v : V)
    (face : Option E) (sameColumn : Bool) (initial final : I128) : Prop :=
  match face with
  | none => final = initial
  | some e =>
    CheckedVertexUpdate G v e (if sameColumn then subtractReferenceWord G e else 0#i64) initial final

private theorem CheckedReferenceUpdate.value [DecidableEq V] {G : GroundedGraph V E}
    {v : V} {face : Option E} {sameColumn : Bool} {initial final : I128}
    (checked : CheckedReferenceUpdate G v face sameColumn initial final) :
    final.val = initial.val - (if sameColumn then referenceLoadWord G face v else 0) := by
  cases face with
  | none =>
    change final = initial at checked
    simp [checked, referenceLoadWord]
  | some e =>
    change CheckedVertexUpdate G v e
      (if sameColumn then subtractReferenceWord G e else 0#i64) initial final at checked
    rw [checked.value]
    cases sameColumn
    · have zero : (0#i64 : I64).val = 0 := rfl
      simp [zero, vertexContribution]
    · simp only [if_true, subtractReferenceWord_value, referenceLoadWord, Option.elim_some,
        vertexContribution, sub_eq_add_neg, neg_add, neg_ite, neg_zero, neg_neg]

/-- The successful local balance trace starts from a default zero, subtracts the two
reference face loads in native order, adds the listed currents, and ends at zero. -/
def CheckedColumnBalance [DecidableEq V] (G : GroundedGraph V E) (v : V)
    (lowerFace upperFace : Option E) (lowerColumn : Bool) (words : E → I64) (edges : List E) : Prop :=
  ∃ afterLower afterUpper : I128,
    CheckedReferenceUpdate G v lowerFace lowerColumn 0#i128 afterLower ∧
    CheckedReferenceUpdate G v upperFace (!lowerColumn) afterLower afterUpper ∧
    CheckedBalanceFold G v words edges afterUpper 0#i128

/-- A checked final zero at this vertex identifies the full-graph divergence word
with its reference face load, including when the face or listed currents are absent. -/
theorem CheckedColumnBalance.balance_eq [DecidableEq V] [Fintype E] {G : GroundedGraph V E}
    {v : V} {lowerFace upperFace : Option E} {lowerColumn : Bool} {words : E → I64} {edges : List E}
    (checked : CheckedColumnBalance G v lowerFace upperFace lowerColumn words edges)
    (nodup : edges.Nodup) (omitted : ∀ e, e ∉ edges → (words e).val = 0) :
    balanceWord G (fun e => (words e).val) v =
      referenceLoadWord G (if lowerColumn then lowerFace else upperFace) v := by
  obtain ⟨afterLower, afterUpper, lowerStep, upperStep, currentSteps⟩ := checked
  have sum : (edges.map fun e => vertexContribution G v e (words e).val).sum =
      balanceWord G (fun e => (words e).val) v := by
    apply sparse_sum edges nodup
    intro e missing
    simp [vertexContribution, omitted e missing]
  have zero : (0#i128 : I128).val = 0 := rfl
  have final := currentSteps.value
  rw [sum, upperStep.value, lowerStep.value, zero] at final
  cases lowerColumn <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
    if_true, zero_sub, sub_zero] at final ⊢ <;> omega

/-- Two successful pointwise balance traces give the feasible signed columns used in the
impedance goal witness. The two optional edges denote the corresponding physical faces. -/
def SparseCurrentWords.currentColumns [DecidableEq V] [Fintype E] (words : SparseCurrentWords E)
    {G : GroundedGraph V E} (lowerFace upperFace : Option E)
    (left : ∀ v, CheckedColumnBalance G v lowerFace upperFace true words.left words.edges)
    (right : ∀ v, CheckedColumnBalance G v lowerFace upperFace false words.right words.edges) :
    CurrentColumns G where
  left e := (words.left e).val
  right e := (words.right e).val
  leftLoad := referenceLoadWord G lowerFace
  rightLoad := referenceLoadWord G upperFace
  leftBalance := funext fun v => (left v).balance_eq words.nodup fun e missing => (words.omitted e missing).1
  rightBalance := funext fun v => (right v).balance_eq words.nodup fun e missing => (words.omitted e missing).2

/-- Checked sparse Gram and balance updates supply the impedance route's goal-energy
witness once the graph, physical faces and observation row have been identified. -/
theorem sparse_impedance_goal_witness [DecidableEq V] [Fintype E] (P : Problem V E)
    (conductance : ∀ e, P.graph.conductance e = if (P.graph.head e).isNone then 2 else 1)
    (words : SparseCurrentWords E) (lowerFace upperFace : Option E)
    (left : ∀ v, CheckedColumnBalance P.graph v lowerFace upperFace true words.left words.edges)
    (right : ∀ v, CheckedColumnBalance P.graph v lowerFace upperFace false words.right words.edges)
    (gram : ImpedanceGramWords)
    (checked : CheckedGramFold P.graph words.left words.right words.edges zeroGram gram)
    (fraction : U32) (sign : ℝ) (unit : sign ^ 2 = 1)
    (row : P.dualResidual = combine (sign * lowerWeight fraction.val) (sign * upperWeight fraction.val)
      (decodeLoad (referenceLoadWord P.graph lowerFace)) (decodeLoad (referenceLoadWord P.graph upperFace)))
    (result : Option U128) (called : interpolate_goal_energy gram fraction = ok result) :
    ∀ energy, result = some energy → GoalEnergyWitness P energy :=
  impedance_goal_witness P conductance (words.currentColumns lowerFace upperFace left right) gram
    (words.gram_correspondence _ rfl rfl checked) fraction sign unit row result called

/-- An entry of the physical Gram of the checked current columns. -/
noncomputable def gramEntryValue (word : I128) : ℝ := (word.val : ℝ) / (2 * (scale : ℝ) ^ 2)

/-- Use two present reference faces and their checked signed Gram to bound every sealed
trial under the fixed load. The correction uses the exact nominal face currents. -/
theorem sparse_sealed_trial_work_le [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (G : GroundedGraph V E) (faces : SealPair E)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    (words : SparseCurrentWords E)
    (left : ∀ v, CheckedColumnBalance G v (some faces.left) (some faces.right) true words.left words.edges)
    (right : ∀ v, CheckedColumnBalance G v (some faces.left) (some faces.right) false words.right words.edges)
    (gram : ImpedanceGramWords)
    (checked : CheckedGramFold G words.left words.right words.edges zeroGram gram)
    {load nominal : V → ℝ} (nominalSolves : G.apply nominal = load)
    (correction : SealingCorrection
      (G.conductance faces.left - gramEntryValue gram.lower)
      (-gramEntryValue gram.cross)
      (G.conductance faces.right - gramEntryValue gram.upper)
      (G.ohmicCurrent nominal faces.left) (G.ohmicCurrent nominal faces.right))
    (trial : V → ℝ) :
    2 * pairing trial load - (faces.openGraph G).potentialEnergy trial ≤
      pairing nominal load + correction.work := by
  let columns := words.currentColumns (some faces.left) (some faces.right) left right
  have correspondence := words.gram_correspondence columns rfl rfl checked
  -- The reference loads use head-positive incidence. Both signs reverse before sealing.
  let leftFlow := fun e => -decodeCurrent columns.left e
  let rightFlow := fun e => -decodeCurrent columns.right e
  have balance (values : E → ℤ) (face : E)
      (row : balanceWord G values = referenceLoadWord G (some face)) :
      G.divergence (fun e => -decodeCurrent values e) = faceLoad G face := by
    have decoded := divergence_decodeCurrent G values
    rw [row, referenceLoad_decode G face (conductance face)] at decoded
    funext v
    calc
      _ = -G.divergence (decodeCurrent values) v := by
        simp only [GroundedGraph.divergence, mul_neg, Finset.sum_neg_distrib]
      _ = _ := by simpa only [neg_neg] using congrArg (fun f : V → ℝ => -f v) decoded
  have decodedEnergy (values : E → ℤ) :
      G.currentEnergy (fun e => -decodeCurrent values e) =
        (gramWord G values values : ℝ) / (2 * (scale : ℝ) ^ 2) := by
    calc
      _ = transfer G (decodeCurrent values) (decodeCurrent values) := by
        simp [GroundedGraph.currentEnergy, transfer, pow_two]
      _ = _ := transfer_eq_gramWord G values values conductance
  have leftEnergy : G.currentEnergy leftFlow = gramEntryValue gram.lower := by
    dsimp only [leftFlow]
    rw [decodedEnergy, gramEntryValue, correspondence.lower]
  have rightEnergy : G.currentEnergy rightFlow = gramEntryValue gram.upper := by
    dsimp only [rightFlow]
    rw [decodedEnergy, gramEntryValue, correspondence.upper]
  have crossEnergy : transfer G leftFlow rightFlow = gramEntryValue gram.cross := by
    calc
      _ = transfer G (decodeCurrent columns.left) (decodeCurrent columns.right) := by
        simp [leftFlow, rightFlow, transfer]
      _ = _ := by
        rw [transfer_eq_gramWord G _ _ conductance, gramEntryValue, correspondence.cross]
  have bounded := sealed_trial_work_le G faces nominalSolves
    (leftFlow := leftFlow) (rightFlow := rightFlow)
    (balance columns.left faces.left columns.leftBalance)
    (balance columns.right faces.right columns.rightBalance)
  -- Normalize the margin parameters before passing the checked solve.
  rw [leftEnergy, crossEnergy, rightEnergy] at bounded
  exact bounded correction trial

end Navier.ProbeImpedance
