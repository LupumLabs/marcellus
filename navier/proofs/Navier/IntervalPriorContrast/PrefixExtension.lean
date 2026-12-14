import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact contraction of prefix difference constraints onto retained positions.
The distance table is verified by local arc inequalities and attained lengths
between retained positions. An extension copies every supplied retained value. -/

namespace Navier.IntervalPriorContrast.PrefixExtension

set_option autoImplicit false

variable {V I K : Type*} [Field K] [LinearOrder K]

/-- A source path has the sum of the bounds of its reached arcs. -/
inductive Path (arc : V → V → K → Prop) : V → V → K → Prop where
  | same (v : V) : Path arc v v 0
  | follow {u v w : V} {first rest : K} :
      arc u v first → Path arc v w rest → Path arc u w (first + rest)

def Satisfies (arc : V → V → K → Prop) (potential : V → K) : Prop :=
  ∀ u v bound, arc u v bound → potential v ≤ potential u + bound

theorem Path.bounds [IsStrictOrderedRing K] {arc : V → V → K → Prop} {potential : V → K}
    (valid : Satisfies arc potential) {u v : V} {bound : K} (path : Path arc u v bound) :
    potential v ≤ potential u + bound := by
  induction path with
  | same v => simp
  | follow given _ ih =>
    have first := valid _ _ _ given
    linarith only [ih, first]

section Retained

variable [Fintype I] [Nonempty I]

private def values (distance : I → V → K) (retained : I → K) (v : V) : Finset K :=
  Finset.univ.image (fun i => retained i + distance i v)

private theorem values_nonempty (distance : I → V → K) (retained : I → K) (v : V) :
    (values distance retained v).Nonempty :=
  Finset.image_nonempty.mpr Finset.univ_nonempty

/-- Extend with the minimum of the bounds from retained positions. -/
def extend (distance : I → V → K) (retained : I → K) (v : V) : K :=
  (values distance retained v).min' (values_nonempty distance retained v)

private theorem extend_le (distance : I → V → K) (retained : I → K) (i : I) (v : V) :
    extend distance retained v ≤ retained i + distance i v :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

private theorem extend_attains (distance : I → V → K) (retained : I → K) (v : V) :
    ∃ i, extend distance retained v = retained i + distance i v := by
  have member : extend distance retained v ∈ values distance retained v :=
    Finset.min'_mem _ _
  obtain ⟨i, _, minimizes⟩ := Finset.mem_image.mp member
  exact ⟨i, minimizes.symm⟩

theorem extend_satisfies [IsStrictOrderedRing K] (arc : V → V → K → Prop)
    (distance : I → V → K) (retained : I → K)
    (edgeBounds : ∀ i u v bound, arc u v bound → distance i v ≤ distance i u + bound) :
    Satisfies arc (extend distance retained) := by
  intro u v bound edge
  obtain ⟨i, atTail⟩ := extend_attains distance retained u
  exact (extend_le distance retained i v).trans (by linarith only [edgeBounds i u v bound edge, atTail])

theorem extend_agrees (keep : I → V) (distance : I → V → K) (retained : I → K)
    (diagonal : ∀ i, distance i (keep i) = 0)
    (closed : ∀ i j, retained j ≤ retained i + distance i (keep j)) (j : I) :
    extend distance retained (keep j) = retained j := by
  apply le_antisymm
  · simpa only [diagonal j, add_zero] using extend_le distance retained j (keep j)
  · obtain ⟨i, equal⟩ := extend_attains distance retained (keep j)
    rw [equal]
    exact closed i j

/-- Arc inequalities suffice for extension. Attained paths make the retained
inequalities necessary as well. -/
theorem retained_feasible_iff [IsStrictOrderedRing K] (arc : V → V → K → Prop)
    (keep : I → V) (distance : I → V → K) (retained : I → K)
    (diagonal : ∀ i, distance i (keep i) = 0)
    (edgeBounds : ∀ i u v bound, arc u v bound → distance i v ≤ distance i u + bound)
    (paths : ∀ i j, Path arc (keep i) (keep j) (distance i (keep j))) :
    (∃ potential, Satisfies arc potential ∧ ∀ i, potential (keep i) = retained i) ↔
      ∀ i j, retained j ≤ retained i + distance i (keep j) := by
  constructor
  · rintro ⟨potential, valid, copied⟩ i j
    simpa only [copied] using (paths i j).bounds valid
  · intro closed
    exact ⟨extend distance retained, extend_satisfies arc distance retained edgeBounds,
      extend_agrees keep distance retained diagonal closed⟩

end Retained

namespace Controls

private def twoRows (u v : Fin 3) (bound : ℚ) : Prop :=
  ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)) ∧ bound = 1 / 4

/-- The interior position can disappear from the readout and still constrain the endpoints. -/
theorem hidden_interval_constraint :
    (∀ u v : Fin 3, u ≠ 1 → v ≠ 1 → ∀ bound, ¬ twoRows u v bound) ∧
      ¬ ∃ potential : Fin 3 → ℚ, potential 0 = 0 ∧ potential 2 = 1 ∧ Satisfies twoRows potential := by
  constructor
  · intro u v notMiddleU notMiddleV bound row
    rcases row.1 with ⟨_, middle⟩ | ⟨middle, _⟩
    · exact notMiddleV middle
    · exact notMiddleU middle
  · rintro ⟨potential, left, right, valid⟩
    have first : twoRows 0 1 (1 / 4) := ⟨.inl ⟨rfl, rfl⟩, rfl⟩
    have second : twoRows 1 2 (1 / 4) := ⟨.inr ⟨rfl, rfl⟩, rfl⟩
    have joined := (Path.follow first (Path.follow second (Path.same 2))).bounds valid
    linarith only [joined, left, right]

end Controls

end Navier.IntervalPriorContrast.PrefixExtension

/-- info: 'Navier.IntervalPriorContrast.PrefixExtension.retained_feasible_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PrefixExtension.retained_feasible_iff

/-- info: 'Navier.IntervalPriorContrast.PrefixExtension.Controls.hidden_interval_constraint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.IntervalPriorContrast.PrefixExtension.Controls.hidden_interval_constraint
