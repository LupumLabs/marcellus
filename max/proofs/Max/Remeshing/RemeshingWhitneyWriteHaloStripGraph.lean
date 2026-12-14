import Max.Remeshing.RemeshingWhitneyWriteHaloStripGeometry

/-! Shortest paths in the face-dual graph of the actual oriented strip edge catalogue. -/

namespace Max.RemeshingWhitneyWriteHaloStrip

set_option autoImplicit false

variable {n : ℕ}

/-- Distinct faces sharing a full triangle edge. -/
def Adjacent (c d : Cell n) : Prop :=
  c ≠ d ∧ ∃ k l, (coarseIncidence c k).1 = (coarseIncidence d l).1

/-- Paths start at the unique bisected parent. The index counts full-edge crossings. -/
inductive Path (n : ℕ) : Cell n → ℕ → Prop
  | nil : Path n none 0
  | step {c d : Cell n} {k : ℕ} : Path n c k → Adjacent c d → Path n d (k+1)

def Shortest (c : Cell n) (k : ℕ) : Prop := Path n c k ∧ ∀ l, Path n c l → k ≤ l

def level : Cell n → ℕ
  | none => 0
  | some (.left _) => 1
  | some (.column i _ first) => 2*i.val + if first then 3 else 2
  | some (.right _) => 2*n+2
  | some .tip => 2*n+3

private def edgeLevel : CoarseEdge n → ℕ
  | .inl (.vertical i _) => 2*i.val+1
  | .inl (.horizontal i h) => 2*i.val + if h = 0 then 3 else 2
  | .inl (.diagonal i _) => 2*i.val+2
  | .inl (.leftSpoke _) | .inr () => 0
  | .inl (.leftSide _) => 1
  | .inl (.rightSpoke _) | .inl (.rightSide _) => 2*n+2
  | .inl .rightBase => 2*n+3

private theorem edge_level_bounds (c : Cell n) (k : Fin 3) :
    edgeLevel (coarseIncidence c k).1 ≤ level c ∧
      level c ≤ edgeLevel (coarseIncidence c k).1 + 1 := by
  cases c with
  | none => fin_cases k <;> exact ⟨by rfl, Nat.zero_le _⟩
  | some c =>
    cases c with
    | left t | right t => cases t <;> fin_cases k <;>
        simp [edgeLevel, coarseIncidence, ordinaryIncidence, level, Matrix.cons_val_two]
    | column i t f => cases t <;> cases f <;> fin_cases k <;>
        simp [edgeLevel, coarseIncidence, ordinaryIncidence, level, Matrix.cons_val_two, Fin.val_succ] <;> omega
    | tip => fin_cases k <;>
        simp [edgeLevel, coarseIncidence, ordinaryIncidence, level, Matrix.cons_val_two]

theorem level_le_path {c : Cell n} {k : ℕ} (h : Path n c k) : level c ≤ k := by
  induction h with
  | nil => exact Nat.zero_le _
  | @step c d k _ h ih =>
    obtain ⟨_, i, j, he⟩ := h
    have h₁ := (edge_level_bounds c i).1
    have h₂ := (edge_level_bounds d j).2
    rw [← he] at h₂
    omega

private def before (i : Fin (n+1)) (t : Bool) : Ordinary n :=
  Fin.cases (.left t) (fun j => .column j t true) i

private theorem before_level (i : Fin (n+1)) (t : Bool) :
    level (some (before i t)) = 2*i.val+1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change 2*j.val+3 = 2*(j.val+1)+1
    omega

private theorem before_edge (i : Fin (n+1)) (t : Bool) :
    ∃ k, (coarseIncidence (some (before i t)) k).1 = .inl (.vertical i t) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · cases t
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
  · cases t <;> exact ⟨1,rfl⟩

private theorem adj_of_edge {c d : Cell n} (h : level c + 1 = level d)
    (e : CoarseEdge n) (hc : ∃ k, (coarseIncidence c k).1 = e)
    (hd : ∃ l, (coarseIncidence d l).1 = e) : Adjacent c d := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, hj⟩ := hd
  refine ⟨?_, i, j, hi.trans hj.symm⟩
  rintro rfl
  omega

private theorem predecessor (c : Ordinary n) :
    ∃ d : Cell n, level d + 1 = level (some c) ∧ Adjacent d (some c) := by
  cases c with
  | left t =>
    refine ⟨none,rfl,adj_of_edge rfl (.inl (.leftSpoke t)) ?_ ?_⟩
    · cases t
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
    · cases t
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
  | column i t f =>
    cases f with
    | true =>
      have h : level (some (.column i t false)) + 1 = level (some (.column i t true)) := rfl
      refine ⟨_, h, adj_of_edge h (.inl (.diagonal i t)) ?_ ?_⟩
      · cases t <;> exact ⟨0,rfl⟩
      · cases t <;> exact ⟨2,rfl⟩
    | false =>
      have h : level (some (before i.castSucc t)) + 1 = level (some (.column i t false)) := by
        rw [before_level]
        rfl
      exact ⟨_, h, adj_of_edge h _ (before_edge _ _) (by cases t <;> exact ⟨2,rfl⟩)⟩
  | right t =>
    have h : level (some (before (Fin.last n) t)) + 1 = level (n := n) (some (.right t)) := by
      rw [before_level]
      rfl
    refine ⟨_,h,adj_of_edge h _ (before_edge _ _) ?_⟩
    cases t
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  | tip =>
    have h : level (some (Ordinary.right (n := n) false)) + 1 = level (some (.tip : Ordinary n)) := rfl
    exact ⟨_,h,adj_of_edge h _ ⟨2,rfl⟩ ⟨0,rfl⟩⟩

theorem path_at_level (c : Cell n) : Path n c (level c) := by
  induction c using (measure level).wf.induction with
  | h c ih =>
    cases c with
    | none => exact .nil
    | some c =>
      obtain ⟨d, he, ha⟩ := predecessor c
      rw [← he]
      exact .step (ih d (show level d < level (some c) by omega)) ha

/-- Every face is connected to the single split parent, with its exact face-dual distance. -/
theorem shortest_level (c : Cell n) : Shortest c (level c) :=
  ⟨path_at_level c, fun _ => level_le_path⟩

theorem far_incident (c : Cell n) :
    (∃ k, (coarseIncidence c k).1 = .inl (far n)) ↔
      c = some (.right false) ∨ c = some .tip := by
  cases c with
  | none =>
    constructor
    · rintro ⟨k,h⟩
      fin_cases k <;> simp [coarseIncidence, far, Matrix.cons_val_two] at h
    · simp
  | some c =>
    cases c with
    | right t =>
      cases t
      · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨2,rfl⟩⟩
      · constructor
        · rintro ⟨k,h⟩
          fin_cases k <;> simp [coarseIncidence, ordinaryIncidence, far, Matrix.cons_val_two] at h
        · simp
    | tip => exact ⟨fun _ => Or.inr rfl, fun _ => ⟨0,rfl⟩⟩
    | left t =>
      constructor
      · rintro ⟨k,h⟩
        cases t <;> fin_cases k <;> simp [coarseIncidence, ordinaryIncidence, far, Matrix.cons_val_two] at h
      · simp
    | column i t f =>
      constructor
      · rintro ⟨k,h⟩
        cases t <;> cases f <;> fin_cases k <;> simp [coarseIncidence, ordinaryIncidence, far, Matrix.cons_val_two] at h
      · simp

theorem far_distances (n : ℕ) :
    Shortest (some ((Ordinary.right false) : Ordinary n)) (2*n+2) ∧
      Shortest (some (.tip : Ordinary n)) (2*n+3) :=
  ⟨shortest_level _, shortest_level _⟩

theorem level_bound (c : Cell n) : level c ≤ 2*n+3 := by
  cases c with
  | none => exact Nat.zero_le _
  | some c =>
    cases c with
    | left _ | right _ | tip => simp [level]
    | column i t f =>
      have := i.isLt
      cases f
      · simp [level]
        omega
      · simp [level]

end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.shortest_level' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.shortest_level

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.far_distances' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.far_distances
