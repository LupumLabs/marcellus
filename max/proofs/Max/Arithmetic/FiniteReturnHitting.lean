import Max.Arithmetic.FiniteReturnCalibration
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators

/-!
# Exact finite-horizon hitting receipts

The recurrence works backwards from an outside-target indicator. A finite path sum
links its output to the experiment that observes time zero and the next `horizon` states.
-/

namespace Max.FiniteReturnHitting

open Finset
open scoped BigOperators

variable {X Y : Type*}

/-- A word `Fin n → X` lists the next `n` states after the given initial state. -/
def pathWeight (P : X → X → ℚ) : (n : ℕ) → X → (Fin n → X) → ℚ
  | 0, _, _ => 1
  | n + 1, first, word => P first (word 0) * pathWeight P n (word 0) (Fin.tail word)

section PathMass

variable [Fintype X]

/-- The path sum from a fixed initial state. -/
def conditionalMass (P : X → X → ℚ) (n : ℕ) (first : X)
    (event : (Fin n → X) → Bool) : ℚ :=
  ∑ word, if event word then pathWeight P n first word else 0

/-- The mass of the named path event from the supplied initial law. -/
def historyMass (P : X → X → ℚ) (μ : X → ℚ) (n : ℕ)
    (event : X → (Fin n → X) → Bool) : ℚ :=
  ∑ first, μ first * conditionalMass P n first (event first)

private theorem conditionalMass_zero (P : X → X → ℚ) (first : X)
    (event : (Fin 0 → X) → Bool) :
    conditionalMass P 0 first event = if event Fin.elim0 then 1 else 0 := by
  unfold conditionalMass
  rw [Fintype.sum_unique]
  rw [show (default : Fin 0 → X) = Fin.elim0 from Subsingleton.elim _ _]
  rfl

private theorem conditionalMass_succ (P : X → X → ℚ) (n : ℕ) (first : X)
    (event : (Fin (n + 1) → X) → Bool) :
    conditionalMass P (n + 1) first event =
      ∑ next, P first next * conditionalMass P n next (fun rest => event (Fin.cons next rest)) := by
  unfold conditionalMass
  calc
    _ = ∑ pair : X × (Fin n → X),
        if event (Fin.cons pair.1 pair.2) then pathWeight P (n + 1) first (Fin.cons pair.1 pair.2)
        else 0 := (Fintype.sum_equiv (Fin.consEquiv (fun _ => X)) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [pathWeight, Fin.cons_zero, Fin.tail_cons, Finset.mul_sum, mul_ite, mul_zero]

private theorem conditionalMass_const_false (P : X → X → ℚ) (n : ℕ) (first : X) :
    conditionalMass P n first (fun _ => false) = 0 := by
  simp [conditionalMass]

theorem conditionalMass_const_true (P : X → X → ℚ) (hP : ∀ i, ∑ j, P i j = 1)
    (n : ℕ) (first : X) : conditionalMass P n first (fun _ => true) = 1 := by
  induction n generalizing first with
  | zero => simp [conditionalMass_zero]
  | succ n ih => simp [conditionalMass_succ, ih, hP]

private theorem conditionalMass_complement (P : X → X → ℚ) (hP : ∀ i, ∑ j, P i j = 1)
    (n : ℕ) (first : X) (event : (Fin n → X) → Bool) :
    conditionalMass P n first (fun word => !(event word)) =
      1 - conditionalMass P n first event := by
  apply eq_sub_of_add_eq
  rw [← conditionalMass_const_true P hP n first]
  unfold conditionalMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro word _
  cases h : event word <;> simp [h]

end PathMass

/-- The target is avoided at time zero and every later time in the word. -/
def avoids (target : X → Bool) : (n : ℕ) → X → (Fin n → X) → Bool
  | 0, first, _ => !(target first)
  | n + 1, first, word => !(target first) && avoids target n (word 0) (Fin.tail word)

theorem avoids_iff (target : X → Bool) (n : ℕ) (first : X) (word : Fin n → X) :
    avoids target n first word = true ↔
      target first = false ∧ ∀ t, target (word t) = false := by
  induction n generalizing first with
  | zero => simp [avoids]
  | succ n ih => simp [avoids, ih, Fin.tail_def, Fin.forall_fin_succ]

section Survival

variable [Fintype X]

/-- Apply one step of the killed kernel, with target entries held at zero. -/
def killedStep (P : X → X → ℚ) (target : X → Bool) (prior : X → ℚ) (first : X) : ℚ :=
  if target first then 0 else ∑ next, P first next * prior next

/-- Backwards survival values after the specified number of transitions. -/
def survival (P : X → X → ℚ) (target : X → Bool) : ℕ → X → ℚ
  | 0 => fun first => if target first then 0 else 1
  | n + 1 => killedStep P target (survival P target n)

theorem survival_eq_pathMass (P : X → X → ℚ) (target : X → Bool) (n : ℕ) (first : X) :
    survival P target n first = conditionalMass P n first (avoids target n first) := by
  induction n generalizing first with
  | zero => cases h : target first <;> simp [survival, conditionalMass_zero, avoids, h]
  | succ n ih =>
    rw [survival, conditionalMass_succ]
    cases h : target first <;>
      simp [killedStep, avoids, h, ih, conditionalMass_const_false]

theorem historyMass_avoid (P : X → X → ℚ) (target : X → Bool) (n : ℕ) (μ : X → ℚ) :
    historyMass P μ n (avoids target n) = ∑ first, μ first * survival P target n first := by
  simp only [historyMass, survival_eq_pathMass]

theorem historyMass_hit (P : X → X → ℚ) (hP : ∀ i, ∑ j, P i j = 1)
    (target : X → Bool) (n : ℕ) (μ : X → ℚ) :
    historyMass P μ n (fun first word => !(avoids target n first word)) =
      ∑ first, μ first * (1 - survival P target n first) := by
  simp only [historyMass, conditionalMass_complement P hP, ← survival_eq_pathMass]

end Survival

section FiniteTables

private theorem vector_get_ofFn {A : Type*} {size : ℕ} (f : Fin size → A) (i : Fin size) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]

/-- Dense backward propagation for an indexed model. The runtime loop carries
the current vector of survival values. -/
def survivalTable {size : ℕ} (P : Fin size → Fin size → ℚ) (target : Fin size → Bool)
    (n : ℕ) : Vector ℚ size :=
  Nat.repeat (fun prior => Vector.ofFn (killedStep P target prior.get)) n
    (Vector.ofFn (survival P target 0))

theorem survivalTable_get {size : ℕ} (P : Fin size → Fin size → ℚ) (target : Fin size → Bool)
    (n : ℕ) (i : Fin size) : (survivalTable P target n).get i = survival P target n i := by
  induction n generalizing i with
  | zero => exact vector_get_ofFn _ _
  | succ n ih =>
    simp only [survivalTable, survival] at ih
    simp [survivalTable, Nat.repeat, vector_get_ofFn, survival, killedStep, ih]

end FiniteTables

section AdjacentFlips

variable [DecidableEq Y]

/-- A visible word witnesses two consecutive flips. `previous` records whether the
transition immediately before the current state was a flip. Use `false` at the start. -/
def adjacentFlips : (n : ℕ) → Bool → Y → (Fin n → Y) → Bool
  | 0, _, _, _ => false
  | n + 1, previous, first, word =>
    let flip := decide (first ≠ word 0)
    (previous && flip) || adjacentFlips n flip (word 0) (Fin.tail word)

/-- The transition indicators of the visible word, in temporal order. -/
def flipTrace : (n : ℕ) → Y → (Fin n → Y) → List Bool
  | 0, _, _ => []
  | n + 1, first, word => decide (first ≠ word 0) :: flipTrace n (word 0) (Fin.tail word)

private theorem consecutive_true_cons (a b : Bool) (rest : List Bool) :
    (∃ pre post, a :: b :: rest = pre ++ true :: true :: post) ↔
      (a = true ∧ b = true) ∨ (∃ pre post, b :: rest = pre ++ true :: true :: post) := by
  constructor
  · rintro ⟨pre, post, h⟩
    cases pre with
    | nil => exact Or.inl ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
    | cons c pre => exact Or.inr ⟨pre, post, (List.cons.inj h).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨pre, post, h⟩)
    · exact ⟨[], rest, rfl⟩
    · exact ⟨a :: pre, post, congrArg (List.cons a) h⟩

private theorem adjacentFlips_acc_iff (n : ℕ) (previous : Bool) (first : Y) (word : Fin n → Y) :
    adjacentFlips n previous first word = true ↔
      ∃ pre post, previous :: flipTrace n first word = pre ++ true :: true :: post := by
  induction n generalizing previous first with
  | zero =>
    constructor
    · simp [adjacentFlips]
    · rintro ⟨pre, post, h⟩
      have hlen := congrArg List.length h
      simp [flipTrace] at hlen
      omega
  | succ n ih =>
    simp only [adjacentFlips, Bool.or_eq_true, Bool.and_eq_true, ih, flipTrace, consecutive_true_cons]

/-- Starting with a clear flag, the witness means that two neighboring transitions
in the visible history were flips. -/
theorem adjacentFlips_iff (n : ℕ) (first : Y) (word : Fin n → Y) :
    adjacentFlips n false first word = true ↔
      ∃ pre post, flipTrace n first word = pre ++ true :: true :: post := by
  rw [adjacentFlips_acc_iff]
  constructor
  · rintro ⟨pre, post, h⟩
    cases pre with
    | nil => simp at h
    | cons c pre => exact ⟨pre, post, (List.cons.inj h).2⟩
  · rintro ⟨pre, post, h⟩
    exact ⟨false :: pre, post, congrArg (List.cons false) h⟩

variable [Fintype X]

private def adjacentStep (P : X → X → ℚ) (observe : X → Y) (prior : Bool → X → ℚ)
    (previous : Bool) (first : X) : ℚ :=
  ∑ next, P first next *
    (let flip := decide (observe first ≠ observe next)
     if previous && flip then 1 else prior flip next)

private def adjacentValue (P : X → X → ℚ) (observe : X → Y) : ℕ → Bool → X → ℚ
  | 0 => fun _ _ => 0
  | n + 1 => adjacentStep P observe (adjacentValue P observe n)

private theorem adjacentValue_eq_pathMass (P : X → X → ℚ) (hP : ∀ i, ∑ j, P i j = 1)
    (observe : X → Y) (n : ℕ) (previous : Bool) (first : X) :
    adjacentValue P observe n previous first = conditionalMass P n first
      (fun word => adjacentFlips n previous (observe first) (observe ∘ word)) := by
  induction n generalizing previous first with
  | zero => simp [adjacentValue, adjacentFlips, conditionalMass_const_false]
  | succ n ih =>
    rw [adjacentValue, adjacentStep, conditionalMass_succ]
    apply Finset.sum_congr rfl
    intro next _
    congr 1
    simp only [adjacentFlips, Function.comp_apply, Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
    cases (previous && decide (observe first ≠ observe next)) with
    | false => exact ih (decide (observe first ≠ observe next)) next
    | true => exact (conditionalMass_const_true P hP n next).symm

private def adjacentTableRead {size : ℕ} (values : Vector (ℚ × ℚ) size)
    (previous : Bool) (state : Fin size) : ℚ :=
  if previous then (values.get state).2 else (values.get state).1

/-- Two values per indexed state, for the two possible previous-transition flags. -/
private def adjacentTable {size : ℕ} (P : Fin size → Fin size → ℚ) (observe : Fin size → Y)
    (n : ℕ) : Vector (ℚ × ℚ) size :=
  let advance := fun prior =>
    let step := adjacentStep P observe (adjacentTableRead prior)
    Vector.ofFn (fun first => (step false first, step true first))
  Nat.repeat advance n (Vector.ofFn (fun _ => (0, 0)))

private theorem adjacentTableRead_eq {size : ℕ} (P : Fin size → Fin size → ℚ)
    (observe : Fin size → Y) (n : ℕ) (previous : Bool) (state : Fin size) :
    adjacentTableRead (adjacentTable P observe n) previous state =
      adjacentValue P observe n previous state := by
  induction n generalizing previous state with
  | zero => simp [adjacentTableRead, adjacentTable, Nat.repeat, adjacentValue, vector_get_ofFn]
  | succ n ih =>
    cases previous <;>
      simp [adjacentTableRead, adjacentTable, Nat.repeat, adjacentValue, vector_get_ofFn,
        adjacentStep, ← ih]

/-- Adjacent-flip path sum on a matrix whose rows sum to one. The recurrence
uses unit continuation mass once the event occurs. Nonnegative transitions
and an initial law give this sum its probability interpretation. -/
def adjacentMass {size : ℕ} (P : Fin size → Fin size → ℚ)
    (_rowSums : ∀ i, ∑ j, P i j = 1) (observe : Fin size → Y)
    (μ : Fin size → ℚ) (n : ℕ) : ℚ :=
  let table := adjacentTable P observe n
  ∑ state, μ state * adjacentTableRead table false state

theorem adjacentMass_eq_historyMass {size : ℕ} (P : Fin size → Fin size → ℚ)
    (hP : ∀ i, ∑ j, P i j = 1) (observe : Fin size → Y) (μ : Fin size → ℚ) (n : ℕ) :
    adjacentMass P hP observe μ n = historyMass P μ n
      (fun first word => adjacentFlips n false (observe first) (observe ∘ word)) := by
  simp only [adjacentMass, adjacentTableRead_eq, adjacentValue_eq_pathMass P hP, historyMass]

end AdjacentFlips

section InitialLaws

variable [Fintype X]

structure IsInitialLaw (μ : X → ℚ) : Prop where
  nonneg : ∀ i, 0 ≤ μ i
  sum_one : ∑ i, μ i = 1

instance (μ : X → ℚ) : Decidable (IsInitialLaw μ) :=
  decidable_of_iff ((∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.nonneg, h.sum_one⟩⟩

def pushforward [DecidableEq Y] (block : X → Y) (μ : X → ℚ) (b : Y) : ℚ :=
  ∑ i with block i = b, μ i

theorem pushforward_expectation [Fintype Y] [DecidableEq Y] (block : X → Y) (μ : X → ℚ)
    (f : Y → ℚ) : ∑ b, pushforward block μ b * f b = ∑ i, μ i * f (block i) := by
  calc
    _ = ∑ b, ∑ i with block i = b, μ i * f (block i) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [pushforward, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise univ block _

theorem pushforward_initialLaw [Fintype Y] [DecidableEq Y] (block : X → Y) (μ : X → ℚ)
    (hμ : IsInitialLaw μ) : IsInitialLaw (pushforward block μ) := by
  refine ⟨fun b => Finset.sum_nonneg (fun i _ => hμ.nonneg i), ?_⟩
  simpa only [mul_one] using (pushforward_expectation block μ (fun _ => 1)).trans
    (by simpa only [mul_one] using hμ.sum_one)

/-- A point law at a single registered hidden state. -/
def pointStart [DecidableEq X] (i : X) (j : X) : ℚ := if j = i then 1 else 0

theorem pointStart_initialLaw [DecidableEq X] (i : X) : IsInitialLaw (pointStart i) := by
  constructor
  · intro j
    by_cases h : j = i <;> simp [pointStart, h]
  · simp [pointStart]

end InitialLaws

section Calibrated

open Max.FiniteReturnLumping

variable [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The initial law obtained by conditioning stationarity on the named block. -/
def conditionalStart (M : Model X Y) (b : Y) (i : X) : ℚ :=
  if M.block i = b then M.pi i / M.m b else 0

omit [Fintype Y] in
theorem conditionalStart_initialLaw (M : Model X Y) (b : Y) :
    IsInitialLaw (conditionalStart M b) := by
  constructor
  · intro i
    unfold conditionalStart
    split
    · exact div_nonneg (M.pi_pos i).le (M.m_pos b).le
    · rfl
  · simp only [conditionalStart, ← Finset.sum_filter, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (M.m_pos b).ne'

def targetIndicator (target : Finset Y) (b : Y) : Bool := decide (b ∈ target)

/-- Fine hitting minus calibrated coarse hitting from a single hidden state. -/
def stateGap (M : Model X Y) (target : Finset Y) (n : ℕ) (i : X) : ℚ :=
  survival M.K (targetIndicator target) n (M.block i) -
    survival M.P (targetIndicator target ∘ M.block) n i

/-- Linear combination of point-start gaps. For an initial law, this is the signed
hitting discrepancy from that law and its block marginal. -/
def signedGap (M : Model X Y) (target : Finset Y) (n : ℕ) (μ : X → ℚ) : ℚ :=
  ∑ i, μ i * stateGap M target n i

theorem signedGap_eq_hitting_diff (M : Model X Y) (target : Finset Y) (n : ℕ) (μ : X → ℚ) :
    signedGap M target n μ =
      historyMass M.P μ n (fun first word =>
        !(avoids (targetIndicator target ∘ M.block) n first word)) -
      historyMass M.K (pushforward M.block μ) n (fun first word =>
        !(avoids (targetIndicator target) n first word)) := by
  rw [historyMass_hit M.P M.P_sum, historyMass_hit M.K M.K_sum, pushforward_expectation,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub, stateGap, sub_sub_sub_cancel_left]

theorem signedGap_zero (M : Model X Y) (target : Finset Y) (μ : X → ℚ) :
    signedGap M target 0 μ = 0 := by
  unfold signedGap
  apply Finset.sum_eq_zero
  intro i _
  change μ i * ((if targetIndicator target (M.block i) then 0 else 1) -
    (if targetIndicator target (M.block i) then 0 else 1)) = 0
  rw [sub_self, mul_zero]

omit [Fintype Y] [DecidableEq Y] in
private theorem model_univ_nonempty (M : Model X Y) : (univ : Finset X).Nonempty := by
  by_contra h
  have hsum := M.pi_sum
  rw [not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- Largest absolute point-start gap for this one hitting query. -/
def worstGap (M : Model X Y) (target : Finset Y) (n : ℕ) : ℚ :=
  univ.sup' (model_univ_nonempty M) fun i => |stateGap M target n i|

theorem abs_signedGap_le_worstGap (M : Model X Y) (target : Finset Y) (n : ℕ)
    (μ : X → ℚ) (hμ : IsInitialLaw μ) : |signedGap M target n μ| ≤ worstGap M target n := by
  calc
    _ ≤ ∑ i, |μ i * stateGap M target n i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, μ i * worstGap M target n := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hμ.nonneg i)]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => |stateGap M target n i|) hi)
        (hμ.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, hμ.sum_one, one_mul]

theorem worstGap_attained [DecidableEq X] (M : Model X Y) (target : Finset Y) (n : ℕ) :
    ∃ i, |signedGap M target n (pointStart i)| = worstGap M target n := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' (model_univ_nonempty M)
    (fun i => |stateGap M target n i|)
  refine ⟨i, ?_⟩
  simpa [signedGap, pointStart, ite_mul, worstGap] using h.symm

/-- The largest point-start gap is the least uniform bound over all hidden initial laws. -/
theorem worstGap_isLeast (M : Model X Y) (target : Finset Y) (n : ℕ) :
    IsLeast { bound : ℚ | ∀ μ, IsInitialLaw μ → |signedGap M target n μ| ≤ bound }
      (worstGap M target n) := by
  classical
  refine ⟨fun μ hμ => abs_signedGap_le_worstGap M target n μ hμ, ?_⟩
  intro bound hbound
  obtain ⟨i, hi⟩ := worstGap_attained M target n
  exact hi ▸ hbound (pointStart i) (pointStart_initialLaw i)

end Calibrated

/-- Share the hidden-to-block indices with the coarse propagation. Time zero
only needs the indices and outside-target indicator. -/
private def coarseSurvivalData {s b : ℕ} (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b))
    (target : Finset (Fin b)) : ℕ → Vector (Fin b) s × Vector ℚ b
  | 0 => (Vector.ofFn M.block, Vector.ofFn fun i => if targetIndicator target i then 0 else 1)
  | n + 1 =>
    let calibration := M.indexedCalibration ⟨id, Function.bijective_id⟩ (Equiv.refl (Fin b))
    let transitions := calibration.coarse
    (calibration.blockIndex,
      survivalTable (fun i j => (transitions.get i).get j) (targetIndicator target) (n + 1))

private theorem coarseSurvivalData_block {s b : ℕ}
    (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b)) (target : Finset (Fin b)) (n : ℕ) :
    (coarseSurvivalData M target n).1.get = M.block := by
  funext i
  cases n with
  | zero => exact vector_get_ofFn _ _
  | succ n => simp only [coarseSurvivalData, M.indexedCalibration_blockIndex_get, id_eq,
      Equiv.refl_apply]

private theorem coarseSurvivalData_get {s b : ℕ}
    (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b)) (target : Finset (Fin b))
    (n : ℕ) (i : Fin b) :
    (coarseSurvivalData M target n).2.get i = survival M.K (targetIndicator target) n i := by
  cases n with
  | zero => simp only [coarseSurvivalData, vector_get_ofFn, survival]
  | succ n => simp only [coarseSurvivalData, survivalTable_get, M.indexedCalibration_coarse_get,
      Equiv.refl_symm, Equiv.refl_apply]

/-- Raw linear calculation using both backwards value tables. -/
private def linearSignedGapTable {s b : ℕ} (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b))
    (target : Finset (Fin b)) (n : ℕ) (μ : Fin s → ℚ) : ℚ :=
  let (blocks, coarse) := coarseSurvivalData M target n
  let fine := survivalTable M.P (targetIndicator target ∘ blocks.get) n
  ∑ i, μ i * (coarse.get (blocks.get i) - fine.get i)

private theorem linearSignedGapTable_eq_signedGap {s b : ℕ}
    (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b)) (target : Finset (Fin b))
    (n : ℕ) (μ : Fin s → ℚ) : linearSignedGapTable M target n μ = signedGap M target n μ := by
  simp only [linearSignedGapTable, survivalTable_get, coarseSurvivalData_block,
    coarseSurvivalData_get, signedGap, stateGap]

inductive HittingReceiptError where
  /-- The starting weights must be nonnegative and sum exactly to one. -/
  | invalidStart
  deriving DecidableEq, Repr

/-- Check the supplied initial law, then evaluate its calibrated hitting discrepancy. -/
def signedGapTable {s b : ℕ} (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b))
    (target : Finset (Fin b)) (n : ℕ) (μ : Fin s → ℚ) : Except HittingReceiptError ℚ :=
  if IsInitialLaw μ then .ok (linearSignedGapTable M target n μ) else .error .invalidStart

theorem signedGapTable_eq_signedGap {s b : ℕ}
    (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b)) (target : Finset (Fin b))
    (n : ℕ) (μ : Fin s → ℚ) (hμ : IsInitialLaw μ) :
    signedGapTable M target n μ = .ok (signedGap M target n μ) := by
  simp only [signedGapTable, if_pos hμ, linearSignedGapTable_eq_signedGap]

theorem signedGapTable_invalidStart_iff {s b : ℕ}
    (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b)) (target : Finset (Fin b))
    (n : ℕ) (μ : Fin s → ℚ) :
    signedGapTable M target n μ = .error .invalidStart ↔ ¬ IsInitialLaw μ := by
  by_cases hμ : IsInitialLaw μ <;> simp [signedGapTable, hμ]

/-- A successful receipt certifies the given start and its exact fine-minus-coarse
hitting discrepancy, with the coarse chain started at the block marginal. -/
theorem signedGapTable_ok_iff_hitting_diff {s b : ℕ}
    (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b)) (target : Finset (Fin b))
    (n : ℕ) (μ : Fin s → ℚ) (gap : ℚ) :
    signedGapTable M target n μ = .ok gap ↔
      IsInitialLaw μ ∧
        historyMass M.P μ n (fun first word =>
          !(avoids (targetIndicator target ∘ M.block) n first word)) -
        historyMass M.K (pushforward M.block μ) n (fun first word =>
          !(avoids (targetIndicator target) n first word)) = gap := by
  by_cases hμ : IsInitialLaw μ
  · rw [signedGapTable_eq_signedGap M target n μ hμ, signedGap_eq_hitting_diff]
    simp only [Except.ok.injEq, hμ, true_and]
  · simp [signedGapTable, hμ]

/-- Evaluate the largest absolute point-start gap using one fine and one coarse
survival table for the given target and deadline. -/
def worstGapTable {s b : ℕ} (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b))
    (target : Finset (Fin b)) (n : ℕ) : ℚ :=
  let (blocks, coarse) := coarseSurvivalData M target n
  let fine := survivalTable M.P (targetIndicator target ∘ blocks.get) n
  univ.sup' (model_univ_nonempty M) fun i => |coarse.get (blocks.get i) - fine.get i|

theorem worstGapTable_eq_worstGap {s b : ℕ}
    (M : Max.FiniteReturnLumping.Model (Fin s) (Fin b)) (target : Finset (Fin b))
    (n : ℕ) : worstGapTable M target n = worstGap M target n := by
  simp only [worstGapTable, survivalTable_get, coarseSurvivalData_block,
    coarseSurvivalData_get, worstGap, stateGap]

end Max.FiniteReturnHitting
