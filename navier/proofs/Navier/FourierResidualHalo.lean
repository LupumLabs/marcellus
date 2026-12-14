import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# complete residual rows in strong coordinates

The edge arguments are input then output. The diagonal is implicit.
The two sets used for the residual and the observation need not agree.
-/

namespace Navier.FourierResidualHalo

variable {κ S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {m : ℕ}

/-- Locality of the full tail operator, independently of the proposed trial. -/
structure Stencil (coord : κ → T →L[ℝ] ℝ) (C W : S →L[ℝ] T) (H : T →L[ℝ] T) where
  source : Set κ
  buffer : Set κ
  edge : κ → κ → Prop
  source_zero : ∀ x k, k ∉ source → coord k (C x) = 0
  buffer_zero : ∀ x k, k ∉ buffer → coord k (W x) = 0
  locality : ∀ y k, coord k y = 0 → (∀ q, edge q k → coord q y = 0) → coord k (H y) = 0

theorem norm_sq_of_cover (coord : κ → T →L[ℝ] ℝ) (e : Fin m ↪ κ)
    (hparseval : ∀ y, HasSum (fun k => (coord k y) ^ 2) (‖y‖ ^ 2))
    (y : T) (hz : ∀ k, k ∉ Set.range e → coord k y = 0) :
    ‖y‖ ^ 2 = ∑ i, (coord (e i) y) ^ 2 := by
  have h : ∀ k, k ∉ Set.range e → (coord k y) ^ 2 = 0 := fun k hk => by simp [hz k hk]
  exact ((e.injective.hasSum_iff h).mpr (hparseval y)).unique (hasSum_fintype _)

namespace Stencil

variable {coord : κ → T →L[ℝ] ℝ} {C W : S →L[ℝ] T} {H : T →L[ℝ] T}
  (F : Stencil coord C W H)

def outgoing : Set κ := {k | k ∈ F.source ∨ k ∈ F.buffer ∨ ∃ q ∈ F.buffer, F.edge q k}

theorem residual_zero (x : S) {k : κ} (hk : k ∉ F.outgoing) :
    coord k ((C + H.comp W) x) = 0 := by
  have hc := F.source_zero x k (fun h => hk (.inl h))
  have hw := F.buffer_zero x k (fun h => hk (.inr (.inl h)))
  have hh := F.locality (W x) k hw fun q hq =>
    F.buffer_zero x q fun h => hk (.inr (.inr ⟨q, h, hq⟩))
  simp [hc, hh]

theorem residual_norm_sq (e : Fin m ↪ κ) (hcover : F.outgoing ⊆ Set.range e)
    (hparseval : ∀ y, HasSum (fun k => (coord k y) ^ 2) (‖y‖ ^ 2)) (x : S) :
    ‖(C + H.comp W) x‖ ^ 2 = ∑ i, (coord (e i) ((C + H.comp W) x)) ^ 2 :=
  norm_sq_of_cover coord e hparseval _ fun _ hk => F.residual_zero x (mt (@hcover _) hk)

end Stencil

theorem port_factor (coord : κ → T →L[ℝ] ℝ) (P : T →L[ℝ] S) (J : T →L[ℝ] T) (port : Set κ)
    (hP : ∀ y, (∀ k ∈ port, coord k y = 0) → P y = 0)
    (hJ : ∀ y, ∀ k ∈ port, coord k (J y) = coord k y) :
    P.comp J = P := by
  ext y
  have h := hP (J y - y) fun k hk => by rw [map_sub, hJ y k hk, sub_self]
  exact sub_eq_zero.mp ((P.map_sub (J y) y).symm.trans h)

theorem port_norm_sq (coord : κ → T →L[ℝ] ℝ) (J : T →L[ℝ] T) (e : Fin m ↪ κ)
    (hparseval : ∀ y, HasSum (fun k => (coord k y) ^ 2) (‖y‖ ^ 2))
    (hJ : ∀ y, ∀ k ∈ Set.range e, coord k (J y) = coord k y)
    (hz : ∀ y k, k ∉ Set.range e → coord k (J y) = 0) (y : T) :
    ‖J y‖ ^ 2 = ∑ i, (coord (e i) y) ^ 2 := by
  rw [norm_sq_of_cover coord e hparseval (J y) (hz y)]
  exact Finset.sum_congr rfl fun i _ => by rw [hJ y (e i) ⟨i, rfl⟩]

abbrev Wave := Fin 3 → ℤ
abbrev Row := Wave × Fin 3

def Cube (n : ℤ) (k : Wave) : Prop := ∀ i, -n ≤ k i ∧ k i ≤ n

def Step (q k : Wave) : Prop :=
  ∃ j, (k j = q j + 1 ∨ k j = q j - 1) ∧ ∀ i, i ≠ j → k i = q i

def Face (n : ℤ) (k : Wave) : Prop :=
  ∃ j, (k j = n + 1 ∨ k j = -(n + 1)) ∧ ∀ i, i ≠ j → -n ≤ k i ∧ k i ≤ n

variable {n : ℤ} {q k : Wave}

theorem Step.reverse (h : Step q k) : Step k q := by
  obtain ⟨j, hj, he⟩ := h
  exact ⟨j, by omega, fun i hi => (he i hi).symm⟩

theorem Step.grow (h : Step q k) (hq : Cube n q) : Cube (n + 1) k := by
  obtain ⟨j, hj, he⟩ := h
  intro i
  have := hq i
  by_cases hi : i = j
  · subst i
    omega
  · rw [he i hi]
    omega

/-- Crossing one face fixes every component of the inward wave. -/
theorem Step.crossing (h : Step q k) (hq : Cube n q) (hk : ¬Cube n k) :
    Face n k ∧ q = fun i => max (-n) (min n (k i)) := by
  obtain ⟨j, hj, he⟩ := h
  have ho : ∀ i, i ≠ j → -n ≤ k i ∧ k i ≤ n := fun i hi => he i hi ▸ hq i
  have hout : ¬(-n ≤ k j ∧ k j ≤ n) := fun hj' =>
    hk fun i => if hi : i = j then hi.symm ▸ hj' else ho i hi
  have := hq j
  refine ⟨⟨j, by omega, ho⟩, ?_⟩
  funext i
  by_cases hi : i = j
  · subst i
    omega
  · rw [he i hi]
    have := hq i
    omega

theorem face_iff (hn : 0 ≤ n) :
    Face n k ↔ ¬Cube n k ∧ ∃! q, Cube n q ∧ Step q k := by
  refine ⟨fun h => ?_, fun ⟨hk, q, ⟨hq, hs⟩, _⟩ => (hs.crossing hq hk).1⟩
  obtain ⟨j, hj, ho⟩ := h
  have hk : ¬Cube n k := fun hc => by have := hc j; omega
  refine ⟨hk, fun i => max (-n) (min n (k i)), ⟨fun i => ?_, j, ?_, ?_⟩,
    fun _ h => (h.2.crossing h.1 hk).2⟩
  all_goals dsimp only
  · omega
  · omega
  · intro i hi
    have := ho i hi
    omega

def tail (r : ℤ) : Set Row := {a | ¬Cube 2 a.1 ∧ Cube r a.1}

/-- The input is exterior and the output is in the core. -/
def port : Set Row := {a | ¬Cube 2 a.1 ∧ ∃ q, Cube 2 q ∧ Step a.1 q}

theorem port_iff_face (a : Row) : a ∈ port ↔ Face 2 a.1 := by
  constructor
  · rintro ⟨hk, q, hq, hs⟩
    exact (hs.reverse.crossing hq hk).1
  · intro h
    obtain ⟨hk, q, ⟨hq, hs⟩, _⟩ := (face_iff (by decide)).mp h
    exact ⟨hk, q, hq, hs.reverse⟩

theorem outside_buffer_not_observed (a : Row) (ha : ¬Cube 4 a.1) : a ∉ port := by
  rintro ⟨_, q, hq, hs⟩
  exact ha fun i => by have := hs.reverse.grow hq i; omega

namespace Stencil

variable {coord : Row → T →L[ℝ] ℝ} {C W : S →L[ℝ] T} {H : T →L[ℝ] T}
    (F : Stencil coord C W H)
    (hC : ∀ a ∈ F.source, ¬Cube 2 a.1 ∧ ∃ q, Cube 2 q ∧ Step q a.1)
    (hW : F.buffer ⊆ tail 4)
    (hH : ∀ b a, F.edge b a → ¬Cube 2 a.1 ∧ Step b.1 a.1)

include hC hW hH

/-- Enclose the stencil geometrically before any exact zero-block elimination. -/
theorem outgoing_cube : F.outgoing ⊆ tail 5 := by
  rintro a (hc | hw | ⟨b, hb, he⟩)
  · obtain ⟨ha, q, hq, hs⟩ := hC a hc
    exact ⟨ha, fun i => by have := hs.grow hq i; omega⟩
  · exact ⟨(hW hw).1, fun i => by have := (hW hw).2 i; omega⟩
  · obtain ⟨ha, hs⟩ := hH b a he
    exact ⟨ha, hs.grow (hW hb).2⟩

/-- Only a crossing edge can contribute on the exterior. -/
theorem outgoing_exterior {a : Row} (ha : a ∈ F.outgoing) (ho : ¬Cube 4 a.1) :
    Face 4 a.1 ∧ a ∉ port ∧ ∃ b ∈ F.buffer, F.edge b a := by
  rcases ha with hc | hw | ⟨b, hb, he⟩
  · obtain ⟨_, q, hq, hs⟩ := hC a hc
    exact (ho fun i => by have := hs.grow hq i; omega).elim
  · exact (ho (hW hw).2).elim
  · exact ⟨((hH b a he).2.crossing (hW hb).2 ho).1, outside_buffer_not_observed a ho, b, hb, he⟩

end Stencil
end Navier.FourierResidualHalo

/-- info: 'Navier.FourierResidualHalo.Stencil.residual_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierResidualHalo.Stencil.residual_norm_sq

/-- info: 'Navier.FourierResidualHalo.port_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierResidualHalo.port_factor

/-- info: 'Navier.FourierResidualHalo.port_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierResidualHalo.port_norm_sq

/-- info: 'Navier.FourierResidualHalo.face_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierResidualHalo.face_iff

/-- info: 'Navier.FourierResidualHalo.Stencil.outgoing_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierResidualHalo.Stencil.outgoing_cube

/-- info: 'Navier.FourierResidualHalo.Stencil.outgoing_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierResidualHalo.Stencil.outgoing_exterior
