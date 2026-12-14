import Navier.Endpoint.JointGuard.RetainedRecord.ReservoirRoutes
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The initializer precedes route revelation. Completeness concerns singleton first labels. -/

noncomputable section

namespace Navier.Endpoint.JointGuard.RetainedRecord.Reservoir

open Set Finset

variable {d m : ℕ} {Record Meta : Type*}

/-- Unresolved outputs are allowed at ties. Every unique physical first label must be returned. -/
def CompleteWithClock (E : ℝ) (store : Parameter d → Record)
    (update : Record → Fin d → ℝ → Option Bool) : Prop :=
  ∀ b, Admissible b → ∀ q t l, FirstContact (guards b q E) 0 t →
    contactLabels (guards b q E) t = {l} → update (store b) q t = some l

def Complete (E : ℝ) (store : Parameter d → Record) (update : Record → Fin d → Option Bool) : Prop :=
  CompleteWithClock E store (fun r q _ => update r q)

def storedFamily (store : Parameter d → Record) (b : Parameter d) (hb : Admissible b) :
    ReferenceFamily (Parameter d) b where
  members := {a | Admissible a ∧ store a = store b}
  reference_mem := ⟨hb,rfl⟩

theorem storedFamily_prefix (store : Parameter d → Record) (b : Parameter d) (hb : Admissible b)
    (q : Fin d) (E : ℝ) : AbsencePrefix (fun a => guards a q E) (storedFamily store b hb)
      0 E .closedCut := by
  intro a _ t ht l
  have hi := incoming_guards a q E ht.2
  change guards a q E t l < 0
  cases l
  · rw [hi.1]; norm_num
  · rw [hi.2.1]; norm_num

/-- A single fixed reference and a second feasible history in its attained record fiber. -/
structure Collision (store : Parameter d → Record) (E : ℝ) where
  plus : Parameter d
  minus : Parameter d
  q : Fin d
  plus_mem : Admissible plus
  minus_mem : Admissible minus
  same_store : store minus = store plus
  positive : 0 < plus q
  negative : minus q < 0
  same_time : firstTime (plus q) E = firstTime (minus q) E

theorem Collision.physical {store : Parameter d → Record} {E : ℝ} (h : Collision store E)
    (hE : 0 ≤ E) :
    h.minus ∈ (storedFamily store h.plus h.plus_mem).members ∧
    ∃ t, FirstContact (guards h.plus h.q E) 0 t ∧ contactLabels (guards h.plus h.q E) t = {false} ∧
      FirstContact (guards h.minus h.q E) 0 t ∧ contactLabels (guards h.minus h.q E) t = {true} := by
  refine ⟨⟨h.minus_mem,h.same_store⟩, firstTime (h.plus h.q) E, first_contact h.plus_mem h.q hE,
    ?_, h.same_time ▸ first_contact h.minus_mem h.q hE, ?_⟩
  · rw [physical_first_labels h.plus_mem, signLabels, if_pos h.positive]
  · rw [h.same_time, physical_first_labels h.minus_mem, signLabels, if_neg h.negative.not_gt,
      if_pos h.negative]

theorem Collision.refutes {store : Parameter d → Record} {E : ℝ} (h : Collision store E)
    (hE : 0 ≤ E) (update : Record → Fin d → ℝ → Option Bool) : ¬ CompleteWithClock E store update := by
  intro complete
  obtain ⟨_,t,hp,lp,hn,ln⟩ := h.physical hE
  have h₁ := complete h.plus h.plus_mem h.q t false hp lp
  have h₂ := complete h.minus h.minus_mem h.q t true hn ln
  rw [h.same_store, h₁] at h₂
  contradiction

/-- Tangents of the actual initial physical state along the reservoir coordinates. -/
def tangent (d : ℕ) : Parameter d →ₗ[ℝ] State d where
  toFun b
    | .inl _ => 0
    | .inr (r,false) => b r
    | .inr (r,true) => -b r
  map_add' b c := by
    funext k
    obtain l | ⟨r,l⟩ := k
    · simp
    · cases l <;> simp [add_comm]
  map_smul' s b := by
    funext k
    obtain l | ⟨r,l⟩ := k
    · simp
    · cases l <;> simp

theorem initial_eq_tangent (b : Parameter d) : initial b = initial 0 + tangent d b := by
  funext k
  obtain l | ⟨r,l⟩ := k <;> cases l <;> simp [initial, tangent, sub_eq_add_neg]

private theorem small_kernel_direction {R : Parameter d →ₗ[ℝ] (Fin m → ℝ)} {v : Parameter d}
    (hv : v ∈ R.ker) (hn : v ≠ 0) :
    ∃ (q : Fin d) (u : Parameter d), 0 < u q ∧ (∀ r, |u r| ≤ 1/1000) ∧ R u = 0 := by
  obtain ⟨q,hq⟩ : ∃ q, v q ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  let C : ℝ := 1 + ∑ r, |v r|
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  let e : ℝ := (1/1000) / C
  have he : 0 < e := div_pos (by norm_num) hC
  let w := e • v
  have bound (r : Fin d) : |w r| ≤ 1/1000 := by
    have ha : |v r| ≤ ∑ j, |v j| := single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ r)
    change |e*(v r)| ≤ _
    rw [abs_mul, abs_of_pos he]
    calc
      _ ≤ e*C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith only [ha]) he.le
      _ = _ := div_mul_cancel₀ _ hC.ne'
  have kernel : R w = 0 := by rw [show w = e • v from rfl, map_smul, LinearMap.mem_ker.mp hv, smul_zero]
  have hq' : w q ≠ 0 := mul_ne_zero he.ne' hq
  rcases lt_or_gt_of_ne hq' with neg | pos
  · exact ⟨q,-w, by simpa using neg, fun r => by simpa using bound r, by rw [map_neg, kernel, neg_zero]⟩
  · exact ⟨q,w,pos,bound,kernel⟩

/-- The collision survives disclosure of the exact first timestamp on the selected route. -/
theorem collision_of_kernel (rows : State d →ₗ[ℝ] (Fin m → ℝ)) (E : ℝ) {v : Parameter d}
    (hv : v ∈ (rows.comp (tangent d)).ker) (hn : v ≠ 0) :
    Nonempty (Collision (fun b => rows (initial b)) E) := by
  let R := rows.comp (tangent d)
  obtain ⟨q,u,hu,hsmall,hzero⟩ := small_kernel_direction hv hn
  let p := (19:ℝ) • u
  let n := (-21:ℝ) • u
  have hp : Admissible p := by
    intro r
    change |19*(u r)| < 1/20
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<19)]
    linarith only [hsmall r]
  have hn' : Admissible n := by
    intro r
    change |(-21)*(u r)| < 1/20
    rw [abs_mul, abs_of_neg (by norm_num : (-21:ℝ)<0)]
    linarith only [hsmall r]
  have rz : R u = 0 := hzero
  have fixed (c : ℝ) : rows (initial (c • u)) = rows (initial 0) := by
    rw [initial_eq_tangent, map_add]
    change rows (initial 0) + R (c • u) = _
    rw [map_smul, rz, smul_zero, add_zero]
  exact ⟨⟨p,n,q,hp,hn',(fixed _).trans (fixed _).symm,
    show 0 < 19*(u q) by positivity, show (-21)*(u q) < 0 by linarith,
    matched_firstTime E (u q) hu (hp q) (hn' q)⟩⟩

theorem subwidth_collision (rows : State d →ₗ[ℝ] (Fin m → ℝ)) (E : ℝ) (width : m < d) :
    Nonempty (Collision (fun b => rows (initial b)) E) := by
  by_contra empty
  have injective : Function.Injective (rows.comp (tangent d)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hn
    exact empty (collision_of_kernel rows E hv hn)
  have rank := LinearMap.finrank_le_finrank_of_injective injective
  exact width.not_ge (by simpa only [Module.finrank_fin_fun] using rank)

/-- Fixed metadata can include the common prefix clock, guards and inventory. -/
theorem linear_initial_injective (rows : State d →ₗ[ℝ] (Fin m → ℝ)) {E : ℝ} (hE : 0 ≤ E)
    (metadata : Meta) (update : Meta → (Fin m → ℝ) → Fin d → ℝ → Option Bool)
    (complete : CompleteWithClock E (fun b => rows (initial b)) (update metadata)) :
    Function.Injective (rows.comp (tangent d)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hn
  obtain ⟨bad⟩ := collision_of_kernel rows E hv hn
  exact bad.refutes hE _ complete

theorem linear_initial_rank_with_clock (rows : State d →ₗ[ℝ] (Fin m → ℝ)) {E : ℝ} (hE : 0 ≤ E)
    (metadata : Meta) (update : Meta → (Fin m → ℝ) → Fin d → ℝ → Option Bool)
    (complete : CompleteWithClock E (fun b => rows (initial b)) (update metadata)) :
    Module.finrank ℝ (rows.comp (tangent d)).range = d ∧ d ≤ m := by
  have inj := linear_initial_injective rows hE metadata update complete
  simpa only [Module.finrank_fin_fun] using
    And.intro (LinearMap.finrank_range_of_inj inj) (LinearMap.finrank_le_finrank_of_injective inj)

theorem linear_initial_width (rows : State d →ₗ[ℝ] (Fin m → ℝ)) {E : ℝ} (hE : 0 ≤ E)
    (metadata : Meta) (update : Meta → (Fin m → ℝ) → Fin d → Option Bool)
    (complete : Complete E (fun b => rows (initial b)) (update metadata)) : d ≤ m := by
  exact (linear_initial_rank_with_clock rows hE metadata (fun a r q _ => update a r q) complete).2

def decideSign (z : ℝ) : Option Bool :=
  if 0 < z then some false else if z < 0 then some true else none

private theorem decideSign_of_singleton {z : ℝ} {l : Bool} (h : signLabels z = {l}) :
    decideSign z = some l := by
  rcases lt_trichotomy z 0 with hn | hz | hp
  · simp [signLabels, hn, hn.not_gt] at h
    simp [decideSign,hn,hn.not_gt,h]
  · subst z
    cases l <;> have he := Set.ext_iff.mp h <;> simp [signLabels] at he
  · simp [signLabels, hp] at h
    simp [decideSign,hp,h]

private theorem sign_of_first {b : Parameter d} (hb : Admissible b) (q : Fin d) {E t : ℝ}
    (hE : 0 ≤ E) {l : Bool} (first : FirstContact (guards b q E) 0 t)
    (labels : contactLabels (guards b q E) t = {l}) : decideSign (b q) = some l := by
  rw [first_contact_time hb q hE first, physical_first_labels hb] at labels
  exact decideSign_of_singleton labels

/-- Reading each plus reservoir initially requires exactly one linear output per pair. -/
def plusRows (d : ℕ) : State d →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun q : Fin d => Sum.inr (q,false))

theorem linear_width_attained {E : ℝ} (hE : 0 ≤ E) :
    Complete E (fun b : Parameter d => plusRows d (initial b))
      (fun r q => decideSign (r q - 39/20)) := by
  intro b hb q t l first labels
  change decideSign (39/20 + b q - 39/20) = some l
  simpa using sign_of_first hb q hE first labels

/-- One fresh scalar at the revealed route suffices with an empty initial record. -/
theorem one_fresh_read {b : Parameter d} (hb : Admissible b) (q : Fin d) {E t : ℝ}
    (hE : 0 ≤ E) {l : Bool} (first : FirstContact (guards b q E) 0 t)
    (labels : contactLabels (guards b q E) t = {l}) :
    decideSign ((pairDifference q (history b q E E) + 1/10)/2) = some l := by
  rw [selected_read_recovers]
  exact sign_of_first hb q hE first labels

theorem fresh_read_including_ties {b : Parameter d} (hb : Admissible b) (q : Fin d) (E : ℝ) :
    contactLabels (guards b q E) (firstTime (b q) E) =
      signLabels ((pairDifference q (history b q E E) + 1/10)/2) := by
  rw [selected_read_recovers, physical_first_labels hb]

/-- Reading just the selected plus cell at revelation also distinguishes every case. -/
theorem one_fresh_cell_read {b : Parameter d} (hb : Admissible b) (q : Fin d) (E : ℝ) :
    contactLabels (guards b q E) (firstTime (b q) E) =
      signLabels (history b q E E (.inr (q,false)) - 39/20) := by
  rw [prefix_constant b q (le_refl E), physical_first_labels hb]
  simp [initial]

/-- A leading guard read one quarter into the suffix is strictly before every first contact. -/
theorem quarter_guard_read {b : Parameter d} (hb : Admissible b) (q : Fin d) (E : ℝ) :
    E+1/4 < firstTime (b q) E ∧ contactLabels (guards b q E) (firstTime (b q) E) =
      signLabels ((guards b q E (E+1/4) false + 19/40)/(1/4) - 19/20) := by
  refine ⟨by linarith only [(firstTime_bracket (E := E) (hb q)).1], ?_⟩
  rw [later_guard_recovers b q E (by norm_num : 0 < (1/4:ℝ)), physical_first_labels hb]

abbrev Signs (d : ℕ) := Fin d → Bool

/-- The sign code is chosen to equal the resulting physical first label. -/
def booleanParameter (s : Signs d) : Parameter d := fun r => if s r then -1/40 else 1/40

theorem boolean_admissible (s : Signs d) : Admissible (booleanParameter s) := by
  intro r
  cases h : s r <;> norm_num [booleanParameter,h]

theorem boolean_labels (s : Signs d) (q : Fin d) (E : ℝ) :
    contactLabels (guards (booleanParameter s) q E) (firstTime (booleanParameter s q) E) = {s q} := by
  rw [physical_first_labels (boolean_admissible s)]
  cases h : s q <;> norm_num [booleanParameter, signLabels, h]

def BooleanCompleteWithClock (E : ℝ) (store : Signs d → Record)
    (update : Record → Fin d → ℝ → Option Bool) : Prop :=
  ∀ s q t l, FirstContact (guards (booleanParameter s) q E) 0 t →
    contactLabels (guards (booleanParameter s) q E) t = {l} → update (store s) q t = some l

def BooleanComplete (E : ℝ) (store : Signs d → Record) (update : Record → Fin d → Option Bool) : Prop :=
  BooleanCompleteWithClock E store (fun r q _ => update r q)

theorem boolean_complete_iff {E : ℝ} (hE : 0 ≤ E) (store : Signs d → Record)
    (update : Record → Fin d → Option Bool) :
    BooleanComplete E store update ↔ ∀ s q, update (store s) q = some (s q) := by
  constructor
  · intro h s q
    exact h s q _ _ (first_contact (boolean_admissible s) q hE) (boolean_labels s q E)
  · intro h s q t l first labels
    rw [first_contact_time (boolean_admissible s) q hE first, boolean_labels] at labels
    exact (h s q).trans (congrArg some (Set.singleton_injective labels))

theorem boolean_store_injective {E : ℝ} (hE : 0 ≤ E) {store : Signs d → Record}
    {update : Record → Fin d → Option Bool} (h : BooleanComplete E store update) : Function.Injective store := by
  have queries := (boolean_complete_iff hE store update).1 h
  intro s t same
  funext q
  exact Option.some_injective _ ((queries s q).symm.trans (same ▸ queries t q))

theorem finite_record_capacity [Fintype Record] {E : ℝ} (hE : 0 ≤ E) {store : Signs d → Record}
    {update : Record → Fin d → Option Bool} (h : BooleanComplete E store update) :
    2^d ≤ Fintype.card Record := by
  simpa only [Signs, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective store (boolean_store_injective hE h)

theorem boolean_bit_width {bits : ℕ} {E : ℝ} (hE : 0 ≤ E) {store : Signs d → Signs bits}
    {update : Signs bits → Fin d → Option Bool} (h : BooleanComplete E store update) : d ≤ bits := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
  simpa only [Signs, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using finite_record_capacity hE h

theorem boolean_bit_width_attained {E : ℝ} (hE : 0 ≤ E) :
    BooleanComplete E (id : Signs d → Signs d) (fun s q => some (s q)) :=
  (boolean_complete_iff hE _ _).2 fun _ _ => rfl

/-- In the two-point alphabet the exact unlabeled timestamp alone reveals the label. -/
theorem boolean_clock_only {E : ℝ} (hE : 0 ≤ E) :
    BooleanCompleteWithClock E (fun _ : Signs d => ())
      (fun _ _ t => if t = E+19/39 then some false else some true) := by
  intro s q t l first labels
  rw [first_contact_time (boolean_admissible s) q hE first] at labels ⊢
  rw [boolean_labels] at labels
  obtain rfl : s q = l := Set.singleton_injective labels
  cases h : s q
  · norm_num [booleanParameter, h, firstTime, root, slope, deficit]
  · norm_num [booleanParameter, h, firstTime, root, slope, deficit]

end Navier.Endpoint.JointGuard.RetainedRecord.Reservoir
