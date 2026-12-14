import Max.Remeshing.MovingPlanar

/-! Inherited pair and closed-time obligations for boundary certificates. -/

namespace Max.MovingPlanar

set_option autoImplicit false

inductive EdgeGroup (E : Type*) where
  | single (edge : E)
  | fork (left right : EdgeGroup E)

def EdgeGroup.Contains {E : Type*} : EdgeGroup E → E → Prop
  | .single item, e => e = item
  | .fork left right, e => left.Contains e ∨ right.Contains e

def EdgeGroup.containsEdge {E : Type*} [DecidableEq E] : EdgeGroup E → E → Bool
  | .single item, e => decide (e = item)
  | .fork left right, e => left.containsEdge e || right.containsEdge e

theorem EdgeGroup.containsEdge_eq_true_iff {E : Type*} [DecidableEq E] (group : EdgeGroup E)
    (edge : E) : group.containsEdge edge = true ↔ group.Contains edge := by
  induction group with
  | single item => simp [containsEdge, Contains]
  | fork left right ihLeft ihRight =>
    simp only [containsEdge, Bool.or_eq_true, ihLeft, ihRight, Contains]

inductive PairScope (E : Type*) where
  | within (group : EdgeGroup E)
  | cross (left right : EdgeGroup E)

def PairScope.Contains {E : Type*} (scope : PairScope E) (a b : E) : Prop :=
  a ≠ b ∧ match scope with
  | .within group => group.Contains a ∧ group.Contains b
  | .cross left right =>
    (left.Contains a ∧ right.Contains b) ∨ (right.Contains a ∧ left.Contains b)

def PairScope.SlabClaim {E : Type*} (scope : PairScope E) (lo hi : ℚ)
    (good : E → E → ℝ → Prop) : Prop :=
  ∀ a b, scope.Contains a b → ∀ t : ℝ, (lo : ℝ) ≤ t → t ≤ (hi : ℝ) → good a b t

/-- Each split supplies all children of its inherited pair and time scope. -/
inductive Coverage (Leaf : Type*) where
  | empty
  | withinSplit (left cross right : Coverage Leaf)
  | crossLeft (first second : Coverage Leaf)
  | crossRight (first second : Coverage Leaf)
  | timeSplit (atTime : ℚ) (before after : Coverage Leaf)
  | evidence (record : Leaf)

namespace Coverage

variable {E Leaf : Type*}

def check (checkLeaf : PairScope E → ℚ → ℚ → Leaf → Bool) :
    PairScope E → ℚ → ℚ → Coverage Leaf → Bool
  | .within (.single _), _, _, .empty => true
  | .within (.fork left right), lo, hi, .withinSplit first between last =>
    (check checkLeaf (.within left) lo hi first &&
      check checkLeaf (.cross left right) lo hi between) &&
      check checkLeaf (.within right) lo hi last
  | .cross (.fork first second) right, lo, hi, .crossLeft leftProof rightProof =>
    check checkLeaf (.cross first right) lo hi leftProof &&
      check checkLeaf (.cross second right) lo hi rightProof
  | .cross left (.fork first second), lo, hi, .crossRight leftProof rightProof =>
    check checkLeaf (.cross left first) lo hi leftProof &&
      check checkLeaf (.cross left second) lo hi rightProof
  | scope, lo, hi, .timeSplit cut before after =>
    (decide (lo < cut ∧ cut < hi) && check checkLeaf scope lo cut before) &&
      check checkLeaf scope cut hi after
  | scope, lo, hi, .evidence record => checkLeaf scope lo hi record
  | _, _, _, _ => false

theorem check_sound (checkLeaf : PairScope E → ℚ → ℚ → Leaf → Bool) (good : E → E → ℝ → Prop)
    (leaf_sound : ∀ scope lo hi record, checkLeaf scope lo hi record = true →
      scope.SlabClaim lo hi good) (scope : PairScope E) (lo hi : ℚ) (proof : Coverage Leaf)
    (passes : check checkLeaf scope lo hi proof = true) : scope.SlabClaim lo hi good := by
  induction proof generalizing scope lo hi with
  | empty =>
    cases scope with
    | cross left right => cases left <;> cases right <;> simp [check] at passes
    | within group =>
      cases group with
      | fork left right => simp [check] at passes
      | single edge =>
        rintro a b ⟨distinct, eqA, eqB⟩
        exact (distinct (eqA.trans eqB.symm)).elim
  | withinSplit first between last firstIH betweenIH lastIH =>
    cases scope with
    | cross left right => cases left <;> cases right <;> simp [check] at passes
    | within group =>
      cases group with
      | single e => simp [check] at passes
      | fork left right =>
        simp only [check, Bool.and_eq_true] at passes
        intro a b hab t low high
        rcases hab with ⟨distinct, aSide, bSide⟩
        rcases aSide with aL | aR <;> rcases bSide with bL | bR
        · exact firstIH (.within left) lo hi passes.1.1 _ _ ⟨distinct, aL, bL⟩ t low high
        · exact betweenIH (.cross left right) lo hi passes.1.2 _ _
            ⟨distinct, .inl ⟨aL, bR⟩⟩ t low high
        · exact betweenIH (.cross left right) lo hi passes.1.2 _ _
            ⟨distinct, .inr ⟨aR, bL⟩⟩ t low high
        · exact lastIH (.within right) lo hi passes.2 _ _ ⟨distinct, aR, bR⟩ t low high
  | crossLeft first second firstIH secondIH =>
    cases scope with
    | within group => cases group <;> simp [check] at passes
    | cross left right =>
      cases left with
      | single e => simp [check] at passes
      | fork left middle =>
        simp only [check, Bool.and_eq_true] at passes
        intro a b hab t low high
        rcases hab with ⟨different, ⟨aL | aM, bR⟩ | ⟨aR, bL | bM⟩⟩
        · exact firstIH (.cross left right) lo hi passes.1 _ _
            ⟨different, .inl ⟨aL, bR⟩⟩ t low high
        · exact secondIH (.cross middle right) lo hi passes.2 _ _
            ⟨different, .inl ⟨aM, bR⟩⟩ t low high
        · exact firstIH (.cross left right) lo hi passes.1 _ _
            ⟨different, .inr ⟨aR, bL⟩⟩ t low high
        · exact secondIH (.cross middle right) lo hi passes.2 _ _
            ⟨different, .inr ⟨aR, bM⟩⟩ t low high
  | crossRight first second firstIH secondIH =>
    cases scope with
    | within group => cases group <;> simp [check] at passes
    | cross left right =>
      cases right with
      | single e => simp [check] at passes
      | fork middle right =>
        simp only [check, Bool.and_eq_true] at passes
        intro a b hab t low high
        rcases hab with ⟨different, ⟨aL, bM | bR⟩ | ⟨aM | aR, bL⟩⟩
        · exact firstIH (.cross left middle) lo hi passes.1 _ _
            ⟨different, .inl ⟨aL, bM⟩⟩ t low high
        · exact secondIH (.cross left right) lo hi passes.2 _ _
            ⟨different, .inl ⟨aL, bR⟩⟩ t low high
        · exact firstIH (.cross left middle) lo hi passes.1 _ _
            ⟨different, .inr ⟨aM, bL⟩⟩ t low high
        · exact secondIH (.cross left right) lo hi passes.2 _ _
            ⟨different, .inr ⟨aR, bL⟩⟩ t low high
  | timeSplit cut before after beforeIH afterIH =>
    have children : check checkLeaf scope lo cut before = true ∧
        check checkLeaf scope cut hi after = true := by
      cases scope with
      | within group =>
        cases group <;> simp only [check, Bool.and_eq_true] at passes <;>
          exact ⟨passes.1.2, passes.2⟩
      | cross left right =>
        cases left <;> cases right <;> simp only [check, Bool.and_eq_true] at passes <;>
          exact ⟨passes.1.2, passes.2⟩
    intro a b contained t low high
    by_cases first : t ≤ (cut : ℝ)
    · exact beforeIH scope lo cut children.1 _ _ contained t low first
    · exact afterIH scope cut hi children.2 _ _ contained t (le_of_lt (lt_of_not_ge first)) high
  | evidence record =>
    apply leaf_sound scope lo hi record
    cases scope with
    | within group => cases group <;> simpa only [check] using passes
    | cross left right => cases left <;> cases right <;> simpa only [check] using passes

end Coverage

end Max.MovingPlanar
