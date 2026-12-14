import Max.Fracture.CollectiveFractureResponse
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-! Finite envelopes of full-line fracture responses. -/

namespace Max.CollectiveFracture

set_option autoImplicit false

/-- A nonempty collection of complete conditional responses. -/
structure Envelope where
  first : Response
  rest : List Response

namespace Envelope

def branches (env : Envelope) : List Response := env.first :: env.rest

def singleton (q : Response) : Envelope := ⟨q, []⟩

private def minFold {α β : Type*} [LinearOrder β] (score : α → β) (first : α)
    (rest : List α) : β :=
  rest.foldr (fun p value => min (score p) value) (score first)

private theorem minFold_spec {α β : Type*} [LinearOrder β] (score : α → β)
    (first : α) (rest : List α) :
    (∀ p ∈ first :: rest, minFold score first rest ≤ score p) ∧
      ∃ p ∈ first :: rest, minFold score first rest = score p := by
  induction rest with
  | nil => simp [minFold]
  | cons q rest ih =>
    have members (p : α) (mem : p ∈ first :: q :: rest) :
        p = q ∨ p ∈ first :: rest := by simpa [or_left_comm] using mem
    have enlarged (p : α) (mem : p ∈ first :: rest) : p ∈ first :: q :: rest := by
      rcases List.mem_cons.mp mem with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
    change (∀ p ∈ first :: q :: rest, min (score q) (minFold score first rest) ≤ score p) ∧
      ∃ p ∈ first :: q :: rest, min (score q) (minFold score first rest) = score p
    constructor
    · intro p mem
      rcases members p mem with rfl | old
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.1 p old)
    · rcases le_total (score q) (minFold score first rest) with smaller | earlier
      · exact ⟨q, by simp, min_eq_left smaller⟩
      · obtain ⟨p, mem, eq⟩ := ih.2
        exact ⟨p, enlarged p mem, (min_eq_right earlier).trans eq⟩

def eval {F : Type*} [Field F] [CharZero F] [LinearOrder F] (env : Envelope) (x : F) : F :=
  minFold (fun q => q.eval x) env.first env.rest

def minimum (env : Envelope) : ℚ := minFold Response.lower env.first env.rest

@[simp] theorem coe_eval (env : Envelope) (x : ℚ) :
    ((env.eval x : ℚ) : ℝ) = env.eval (x : ℝ) := by
  rcases env with ⟨first, rest⟩
  induction rest with
  | nil => exact first.coe_eval x
  | cons q tail ih =>
    change ((min (q.eval x) ((⟨first, tail⟩ : Envelope).eval x) : ℚ) : ℝ) =
      min (q.eval (x : ℝ)) ((⟨first, tail⟩ : Envelope).eval (x : ℝ))
    rw [Rat.cast_min, q.coe_eval, ih]

theorem eval_le_of_mem {F : Type*} [Field F] [CharZero F] [LinearOrder F] (env : Envelope)
    {q : Response} (mem : q ∈ env.branches) (x : F) : env.eval x ≤ q.eval x :=
  (minFold_spec (fun p => p.eval x) env.first env.rest).1 q mem

theorem eval_winner {F : Type*} [Field F] [CharZero F] [LinearOrder F] (env : Envelope) (x : F) :
    ∃ q ∈ env.branches, env.eval x = q.eval x :=
  (minFold_spec (fun q : Response => q.eval x) env.first env.rest).2

private theorem eval_eq_of_min (env : Envelope) (x value : ℝ)
    (lower : ∀ q ∈ env.branches, value ≤ q.eval x)
    (attained : ∃ q ∈ env.branches, value = q.eval x) : env.eval x = value := by
  obtain ⟨winner, hw, he⟩ := env.eval_winner x
  obtain ⟨q, hq, equal⟩ := attained
  exact le_antisymm ((env.eval_le_of_mem hq x).trans_eq equal.symm)
    ((lower winner hw).trans_eq he.symm)

theorem minimum_le_eval (env : Envelope) (x : ℝ) : (env.minimum : ℝ) ≤ env.eval x := by
  obtain ⟨q, member, score⟩ := env.eval_winner x
  have lower := (minFold_spec Response.lower env.first env.rest).1 q member
  have castLower : (env.minimum : ℝ) ≤ (q.lower : ℝ) := by exact_mod_cast lower
  rw [score]
  exact castLower.trans (q.lower_le_eval x)

theorem minimum_attained (env : Envelope) : ∃ x : ℚ, env.eval (x : ℝ) = (env.minimum : ℝ) := by
  obtain ⟨q, member, lower⟩ := (minFold_spec Response.lower env.first env.rest).2
  refine ⟨q.center, le_antisymm ?_ (env.minimum_le_eval _)⟩
  have equal : (env.minimum : ℝ) = (q.lower : ℝ) := by exact_mod_cast lower
  exact (env.eval_le_of_mem member _).trans_eq (q.eval_center.trans equal.symm)

theorem eval_singleton (q : Response) (x : ℝ) : (singleton q).eval x = q.eval x := rfl

def union (a b : Envelope) : Envelope := ⟨a.first, a.rest ++ b.branches⟩

@[simp] theorem branches_union (a b : Envelope) : (a.union b).branches = a.branches ++ b.branches :=
  rfl

theorem eval_union (a b : Envelope) (x : ℝ) :
    (a.union b).eval x = min (a.eval x) (b.eval x) := by
  apply eval_eq_of_min
  · intro q member
    rw [branches_union, List.mem_append] at member
    rcases member with left | right
    · exact (min_le_left _ _).trans (a.eval_le_of_mem left x)
    · exact (min_le_right _ _).trans (b.eval_le_of_mem right x)
  · rcases le_total (a.eval x) (b.eval x) with left | right
    · obtain ⟨q, mem, eq⟩ := a.eval_winner x
      exact ⟨q, by simp [mem], (min_eq_left left).trans eq⟩
    · obtain ⟨q, mem, eq⟩ := b.eval_winner x
      exact ⟨q, by simp [mem], (min_eq_right right).trans eq⟩

/-- Cartesian expansion is a reference operation for proving addition sound. -/
def add (a b : Envelope) : Envelope :=
  ⟨a.first.add b.first, b.rest.map (a.first.add ·) ++
    a.rest.flatMap (fun q => b.branches.map (q.add ·))⟩

@[simp] theorem branches_add (a b : Envelope) :
    (a.add b).branches = a.branches.flatMap (fun q => b.branches.map (q.add ·)) := rfl

theorem eval_add (a b : Envelope) (x : ℝ) :
    (a.add b).eval x = a.eval x + b.eval x := by
  apply eval_eq_of_min
  · intro q member
    rw [branches_add, List.mem_flatMap] at member
    obtain ⟨p, left, mem⟩ := member
    obtain ⟨r, right, rfl⟩ := List.mem_map.mp mem
    rw [Response.eval_add]
    exact add_le_add (a.eval_le_of_mem left x) (b.eval_le_of_mem right x)
  · obtain ⟨p, left, eqp⟩ := a.eval_winner x
    obtain ⟨r, right, eqr⟩ := b.eval_winner x
    refine ⟨p.add r, ?_, by rw [eqp, eqr, Response.eval_add]⟩
    rw [branches_add, List.mem_flatMap]
    exact ⟨p, left, List.mem_map.mpr ⟨r, right, rfl⟩⟩

def retain (env : Envelope) (k : ℚ) (hk : 0 < k) : Envelope :=
  ⟨env.first.retain k hk, env.rest.map (fun q => q.retain k hk)⟩

@[simp] theorem branches_retain (env : Envelope) (k : ℚ) (hk : 0 < k) :
    (env.retain k hk).branches = env.branches.map (fun q => q.retain k hk) := rfl

theorem retain_le (env : Envelope) (k : ℚ) (hk : 0 < k) (x y : ℝ) :
    (env.retain k hk).eval x ≤ env.eval y + (k : ℝ) * (x-y)^2/2 := by
  obtain ⟨q, member, eq⟩ := env.eval_winner y
  have retained : q.retain k hk ∈ (env.retain k hk).branches :=
    (branches_retain env k hk).symm ▸ List.mem_map.mpr ⟨q, member, rfl⟩
  rw [eq]
  exact ((env.retain k hk).eval_le_of_mem retained x).trans (q.retain_le k hk x y)

theorem retain_attained (env : Envelope) (k : ℚ) (hk : 0 < k) (x : ℝ) :
    ∃ y : ℝ, (env.retain k hk).eval x = env.eval y + (k : ℝ) * (x-y)^2/2 := by
  obtain ⟨q, member, score⟩ := (env.retain k hk).eval_winner x
  rw [branches_retain] at member
  obtain ⟨p, source, rfl⟩ := List.mem_map.mp member
  let y := p.retainArgmin k hk x
  refine ⟨y, le_antisymm (env.retain_le k hk x y) ?_⟩
  rw [score, p.retain_attained k hk x]
  exact add_le_add (env.eval_le_of_mem source y) le_rfl

theorem retain_congr {a b : Envelope} (same : ∀ x : ℝ, a.eval x = b.eval x)
    (k : ℚ) (hk : 0 < k) (x : ℝ) : (a.retain k hk).eval x = (b.retain k hk).eval x := by
  obtain ⟨y, left⟩ := a.retain_attained k hk x
  obtain ⟨z, right⟩ := b.retain_attained k hk x
  exact le_antisymm ((a.retain_le k hk x z).trans_eq (by rw [same, right]))
    ((b.retain_le k hk x y).trans_eq (by rw [← same, left]))

theorem eval_retain_union (a b : Envelope) (k : ℚ) (hk : 0 < k) (x : ℝ) :
    ((a.union b).retain k hk).eval x = min ((a.retain k hk).eval x) ((b.retain k hk).eval x) := by
  have distribute : (a.union b).retain k hk = (a.retain k hk).union (b.retain k hk) := by
    cases a
    cases b
    simp [retain, union, branches, List.map_append]
  rw [distribute, eval_union]

/-- A physical rupture resets using the complete unconstrained child minimum. -/
def advance (env : Envelope) (k : ℚ) (hk : 0 < k) (charge : ℚ) : Envelope :=
  (env.retain k hk).union (singleton (.constant (charge + env.minimum)))

theorem advance_eval (env : Envelope) (k : ℚ) (hk : 0 < k) (charge : ℚ) (x : ℝ) :
    (env.advance k hk charge).eval x =
      min ((env.retain k hk).eval x) ((charge : ℝ) + (env.minimum : ℝ)) := by
  simp [advance, eval_union, eval_singleton]

theorem advance_le (env : Envelope) (k : ℚ) (hk : 0 < k) (charge : ℚ) (x y : ℝ) :
    (env.advance k hk charge).eval x ≤
      env.eval y + min ((k : ℝ) * (x-y)^2/2) (charge : ℝ) := by
  rw [advance_eval, add_min]
  exact min_le_min (env.retain_le k hk x y) (by linarith [env.minimum_le_eval y])

/-- The capped recurrence attains the global value for some real child coordinate. -/
theorem advance_attained (env : Envelope) (k : ℚ) (hk : 0 < k) (charge : ℚ) (x : ℝ) :
    ∃ y : ℝ, (env.advance k hk charge).eval x =
      env.eval y + min ((k : ℝ) * (x-y)^2/2) (charge : ℝ) := by
  rcases le_total ((env.retain k hk).eval x) ((charge : ℝ) + (env.minimum : ℝ)) with intact | broken
  · obtain ⟨y, eq⟩ := env.retain_attained k hk x
    refine ⟨y, le_antisymm (env.advance_le k hk charge x y) ?_⟩
    rw [advance_eval, min_eq_left intact, eq]
    exact add_le_add le_rfl (min_le_left _ _)
  · obtain ⟨y, eq⟩ := env.minimum_attained
    refine ⟨(y : ℝ), le_antisymm (env.advance_le k hk charge x y) ?_⟩
    rw [advance_eval, min_eq_right broken, eq, add_comm (charge : ℝ)]
    exact add_le_add le_rfl (min_le_right _ _)

theorem continuous_eval (env : Envelope) : Continuous (fun x : ℝ => env.eval x) := by
  have response (q : Response) : Continuous (fun x : ℝ => q.eval x) := by
    cases q <;> unfold Response.eval <;> fun_prop
  rcases env with ⟨first, rest⟩
  induction rest with
  | nil => exact response first
  | cons q tail ih => exact (response q).min ih

/-- Kept branches remain global branches. Dense coverage recovers every tied endpoint. -/
theorem prune_eq_of_dense {original kept : Envelope} {cells : Set ℝ} (dense : Dense cells)
    (provenance : ∀ q ∈ kept.branches, q ∈ original.branches)
    (covered : ∀ x ∈ cells, ∀ q ∈ original.branches,
      ∃ p ∈ kept.branches, p.eval x ≤ q.eval x) :
    (fun x : ℝ => kept.eval x) = fun x : ℝ => original.eval x := by
  apply Continuous.ext_on dense kept.continuous_eval original.continuous_eval
  intro x inCell
  obtain ⟨q, memQ, orig⟩ := original.eval_winner x
  obtain ⟨p, memP, cover⟩ := covered x inCell q memQ
  obtain ⟨r, memR, minKept⟩ := kept.eval_winner x
  exact le_antisymm (((kept.eval_le_of_mem memP x).trans cover).trans_eq orig.symm)
    ((original.eval_le_of_mem (provenance r memR) x).trans_eq minKept.symm)

end Envelope

namespace EnvelopeControls

private def flat : Response := .constant 0
private def tangent : Response := .quadratic 1 0 0 (by decide +kernel)

theorem tie_only_branch_is_redundant :
    (∀ x : ℝ, tangent.eval x = flat.eval x ↔ x = 0) ∧
      (fun x : ℝ => (Envelope.singleton flat).eval x) =
        fun x : ℝ => (⟨flat, [tangent]⟩ : Envelope).eval x := by
  constructor
  · intro x
    norm_num [flat, tangent]
  · apply Envelope.prune_eq_of_dense (dense_compl_singleton (0 : ℝ))
    · intro q mem
      simp [Envelope.singleton, Envelope.branches] at mem ⊢
      exact Or.inl mem
    · intro x _ q mem
      refine ⟨flat, by simp [Envelope.singleton, Envelope.branches], ?_⟩
      have zero : q.lower = 0 := by
        simp [Envelope.branches] at mem
        rcases mem with rfl | rfl <;> rfl
      rw [show flat.eval x = 0 by simp [flat], ← Rat.cast_zero, ← zero]
      exact q.lower_le_eval x

/-- A zero branch on the half-line has a different retained value at parent −1
when its domain restriction is part of the physical cost. -/
theorem interval_branch_cannot_be_extended :
    ((flat.retain 1 (by decide +kernel)).eval (-1 : ℝ) = 0) ∧
      IsLeast ((fun y : ℝ => (-1-y)^2/2) '' Set.Ici 0) (1/2) := by
  constructor
  · simp [flat, Response.retain]
  · refine ⟨⟨0, Set.mem_Ici.mpr le_rfl, by norm_num⟩, ?_⟩
    rintro value ⟨y, nonneg, rfl⟩
    exact (show (1 : ℝ) / 2 ≤ (-1 - y) ^ 2 / 2 from
      by nlinarith only [show 0 ≤ y from nonneg, sq_nonneg y])

end EnvelopeControls

end Max.CollectiveFracture
