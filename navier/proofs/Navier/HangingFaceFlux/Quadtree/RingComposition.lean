import Navier.HangingFaceFlux.Quadtree.Charts
import Navier.HangingFaceFlux.Quadtree.Conservation
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingBound

/-! Simultaneous one-ring coarsening of several parents, in exact rational normals. A ring
projection adds a multiple of the hanging-face split to the kept pair across one side of a
parent; on an east ring it is `NeighborPair.project` (`ringProject_eq_project`). Rings sharing a
kept cell interact through cross terms. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side Faces NeighborPair FreshRing)
open Cell

theorem side_child (B : Cell) (a b : Fin 2) : side (B.child a b) = side B / 2 := by
  simp only [side, child, pow_succ]
  field_simp

/-- Children of `P` along its side `s`, in tangential order. -/
def sideKids (s : Side) (P : Cell) : Cell × Cell :=
  match s with
  | .west => (P.child 0 0, P.child 0 1)
  | .east => (P.child 1 0, P.child 1 1)
  | .south => (P.child 0 0, P.child 1 0)
  | .north => (P.child 0 1, P.child 1 1)

/-- Coarsened parent normals: the means of the two child halves on each side. -/
def avgFaces (u : Field) (P : Cell) : Side → ℚ :=
  fun s => (u (sideKids s P).1 s + u (sideKids s P).2 s) / 2

/-- Normals on child `(a, b)` of the parent RT₀ field with normals `f`: each coordinate normal is
linear across the parent. -/
def prolong (f : Side → ℚ) (a b : Fin 2) : Side → ℚ :=
  sideVal (if a = 0 then f .west else (f .west + f .east) / 2)
    (if a = 0 then (f .west + f .east) / 2 else f .east)
    (if b = 0 then f .south else (f .south + f .north) / 2)
    (if b = 0 then (f .south + f .north) / 2 else f .north)

def kidIndex : List (Fin 2 × Fin 2) := [(0, 0), (1, 0), (1, 1), (0, 1)]

/-- Squared change on the four children of `P` from the fresh field to the parent with normals
`avgFaces u P`, read on the children by `prolong`. -/
def parentChange (u : Field) (P : Cell) : ℚ :=
  (kidIndex.map fun ab => side (P.child ab.1 ab.2) ^ 2 *
    meanSq fun σ => prolong (avgFaces u P) ab.1 ab.2 σ - u (P.child ab.1 ab.2) σ).sum

/-- A ring `(P, s, B)`: a parent, one of its sides, and the square whose near children
(`near s B`) form the kept pair. -/
abbrev Ring := Cell × Side × Cell

/-- Half the difference of the kept pair's normals on the faces facing the parent. -/
def ringAmp (u : Field) (r : Ring) : ℚ :=
  (u (near r.2.1 r.2.2).2 (opposite r.2.1) - u (near r.2.1 r.2.2).1 (opposite r.2.1)) / 2

def ringProject (u : Field) (r : Ring) : Field := u + ringAmp u r • split r.2.1 r.2.2

/-- The joint ring update: the sum over the rings of `ringAmp u r • split r.2.1 r.2.2`. -/
def jointDelta (u : Field) (R : List Ring) : Field :=
  (R.map fun r => ringAmp u r • split r.2.1 r.2.2).sum

/-- The cells of the kept pair of every ring, without repeats (`List.nodup_dedup`). -/
def ringKept (R : List Ring) : List Cell :=
  (R.flatMap fun r => [(near r.2.1 r.2.2).1, (near r.2.1 r.2.2).2]).dedup

/-- Ledger of a simultaneous coarsening: the parent changes plus the change of the cells of
`ringKept R` under the joint ring update, which vanishes off them (`jointDelta_off_ringKept`).
Under `FreshParents` and `RingSurvives` it is the change of `coarsenField` over the fresh mesh
(`jointChange_eq_energy`); without survival a ring can target removed children
(`reciprocal_rings_control`). -/
def jointChange (u : Field) (Ps : List Cell) (R : List Ring) : ℚ :=
  (Ps.map (parentChange u)).sum + energy (ringKept R) (jointDelta u R) 0

/-- The children of every parent are divergence-free and agree on their four shared faces, a parent
side without a ring has equal child halves, and every ring's parent is in `Ps` with its kept pair
carrying the child halves of the parent side. -/
def RingConsistent (u : Field) (Ps : List Cell) (R : List Ring) : Prop :=
  (∀ P ∈ Ps, (∀ c ∈ P.children, net u c = 0) ∧
    u (P.child 0 0) .east = u (P.child 1 0) .west ∧ u (P.child 0 1) .east = u (P.child 1 1) .west ∧
    u (P.child 0 0) .north = u (P.child 0 1) .south ∧
    u (P.child 1 0) .north = u (P.child 1 1) .south ∧
    ∀ s : Side, (∀ r ∈ R, r.1 = P → r.2.1 ≠ s) → u (sideKids s P).1 s = u (sideKids s P).2 s) ∧
  ∀ r ∈ R, r.1 ∈ Ps ∧ u (near r.2.1 r.2.2).1 (opposite r.2.1) = u (sideKids r.2.1 r.1).1 r.2.1 ∧
    u (near r.2.1 r.2.2).2 (opposite r.2.1) = u (sideKids r.2.1 r.1).2 r.2.1

instance (u : Field) (Ps : List Cell) (R : List Ring) : Decidable (RingConsistent u Ps R) := by
  unfold RingConsistent; infer_instance

/-! ## Bridge to `Ring.lean` -/

/-- On an east ring the projection is exactly `NeighborPair.project` on the kept pair. -/
theorem ringProject_eq_project (u : Field) (P B : Cell) :
    toFaces (ringProject u (P, .east, B) (B.child 0 0)) =
        (NeighborPair.project ⟨toFaces (u (B.child 0 0)), toFaces (u (B.child 0 1))⟩).lower ∧
      toFaces (ringProject u (P, .east, B) (B.child 0 1)) =
        (NeighborPair.project ⟨toFaces (u (B.child 0 0)), toFaces (u (B.child 0 1))⟩).upper := by
  constructor <;> ext <;>
    simp [ringProject, ringAmp, split, near, opposite, toFaces, NeighborPair.project,
      NeighborPair.mean, NeighborPair.delta] <;> ring

/-- The energy of `δ • split s B` on the kept pair is `side B ^ 2 * δ ^ 2 / 3`. -/
theorem ringCost_eq (s : Side) (B : Cell) (δ : ℚ) :
    energy [(near s B).1, (near s B).2] (δ • split s B) 0 = side B ^ 2 * δ ^ 2 / 3 := by
  cases s <;> simp [energy, near, split, side_child, meanSq] <;> ring

/-! ## H9 -/

theorem split_off_children {s : Side} {B c : Cell} (h : ∀ a b, c ≠ B.child a b) (σ : Side) :
    split s B c σ = 0 := by
  cases s <;> simp [split, h]

/-- A ring's split vanishes on the facing faces of every ring with another kept pair. -/
theorem split_facing_zero {s₁ s₂ : Side} {B₁ B₂ : Cell} (h : (s₁, B₁) ≠ (s₂, B₂)) :
    split s₁ B₁ (near s₂ B₂).1 (opposite s₂) = 0 ∧ split s₁ B₁ (near s₂ B₂).2 (opposite s₂) = 0 := by
  by_cases hB : B₁ = B₂
  · subst hB
    have hs : s₁ ≠ s₂ := fun e => h (by rw [e])
    cases s₁ <;> cases s₂ <;> first | exact absurd rfl hs | simp [split, near, opposite]
  · have off : ∀ c ∈ B₂.children, ∀ a b, c ≠ B₁.child a b := by
      intro c hc a b e
      obtain ⟨a', b', rfl⟩ := mem_children.1 hc
      exact hB (child_injective e).1.symm
    constructor <;> apply split_off_children <;> apply off <;> cases s₂ <;> simp [near, children]

theorem ringAmp_project {r₁ r₂ : Ring} (h : r₁.2 ≠ r₂.2) (u : Field) :
    ringAmp (ringProject u r₁) r₂ = ringAmp u r₂ := by
  obtain ⟨z1, z2⟩ := split_facing_zero (s₁ := r₁.2.1) (B₁ := r₁.2.2) (s₂ := r₂.2.1) (B₂ := r₂.2.2)
    (by simpa using h)
  simp only [ringAmp, ringProject, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z1, z2]
  ring

/-- H9. Two ring projections whose kept pairs `(side, square)` differ commute and equal the
simultaneous projection. -/
theorem ring_projections_commute {r₁ r₂ : Ring} (h : r₁.2 ≠ r₂.2) (u : Field) :
    ringProject (ringProject u r₁) r₂ = ringProject (ringProject u r₂) r₁ ∧
      ringProject (ringProject u r₁) r₂ = u + jointDelta u [r₁, r₂] := by
  have e1 := ringAmp_project h u
  have e2 := ringAmp_project (Ne.symm h) u
  constructor
  · unfold ringProject at *
    rw [e1, e2]
    abel
  · unfold ringProject at *
    rw [e1]
    simp only [jointDelta, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    abel

/-! ## H8*: the per-cell cross term and the single-ring bound -/

/-- On a child of `B`, the four side splits of `B` with coefficients `x` cost together at most
`3/2` of their separate costs. -/
theorem corner_update_le (B : Cell) (a b : Fin 2) (x : Side → ℚ) :
    meanSq (fun σ => x .west * split .west B (B.child a b) σ + x .east * split .east B (B.child a b) σ +
        x .south * split .south B (B.child a b) σ + x .north * split .north B (B.child a b) σ) ≤
      3 / 2 * (meanSq (fun σ => x .west * split .west B (B.child a b) σ) +
        meanSq (fun σ => x .east * split .east B (B.child a b) σ) +
        meanSq (fun σ => x .south * split .south B (B.child a b) σ) +
        meanSq (fun σ => x .north * split .north B (B.child a b) σ)) := by
  fin_cases a <;> fin_cases b <;> simp [split, meanSq] <;>
    nlinarith [sq_nonneg (x .west - x .south), sq_nonneg (x .west + x .south),
      sq_nonneg (x .west - x .north), sq_nonneg (x .west + x .north),
      sq_nonneg (x .east - x .south), sq_nonneg (x .east + x .south),
      sq_nonneg (x .east - x .north), sq_nonneg (x .east + x .north)]

/-- Half difference of the two child normals of `P` on side `s`. -/
def halfDefect (u : Field) (P : Cell) (s : Side) : ℚ :=
  (u (sideKids s P).2 s - u (sideKids s P).1 s) / 2

private theorem corner_ws (w e s n : ℚ) : w ^ 2 + s ^ 2 ≤ 4 * meanSq (sideVal w e s n) := by
  simp only [meanSq, sideVal_west, sideVal_east, sideVal_south, sideVal_north]
  nlinarith [sq_nonneg (w + 2 * e), sq_nonneg (s + 2 * n)]

private theorem corner_es (w e s n : ℚ) : e ^ 2 + s ^ 2 ≤ 4 * meanSq (sideVal w e s n) := by
  simp only [meanSq, sideVal_west, sideVal_east, sideVal_south, sideVal_north]
  nlinarith [sq_nonneg (2 * w + e), sq_nonneg (s + 2 * n)]

private theorem corner_wn (w e s n : ℚ) : w ^ 2 + n ^ 2 ≤ 4 * meanSq (sideVal w e s n) := by
  simp only [meanSq, sideVal_west, sideVal_east, sideVal_south, sideVal_north]
  nlinarith [sq_nonneg (w + 2 * e), sq_nonneg (2 * s + n)]

private theorem corner_en (w e s n : ℚ) : e ^ 2 + n ^ 2 ≤ 4 * meanSq (sideVal w e s n) := by
  simp only [meanSq, sideVal_west, sideVal_east, sideVal_south, sideVal_north]
  nlinarith [sq_nonneg (2 * w + e), sq_nonneg (2 * s + n)]

private theorem meanSq_eq_sideVal (f : Side → ℚ) :
    meanSq f = meanSq (sideVal (f .west) (f .east) (f .south) (f .north)) := by
  simp [meanSq]

/-- The costs `side P ^ 2 * d ^ 2 / 3` of the four half defects `d` of a parent sum to at most `8/3`
of its change. -/
theorem ring_costs_le_parent (u : Field) (P : Cell) :
    side P ^ 2 * (halfDefect u P .west ^ 2 + halfDefect u P .east ^ 2 +
      halfDefect u P .south ^ 2 + halfDefect u P .north ^ 2) / 3 ≤ 8 / 3 * parentChange u P := by
  have hs := side_child P
  have h00 := corner_ws (prolong (avgFaces u P) 0 0 .west - u (P.child 0 0) .west)
    (prolong (avgFaces u P) 0 0 .east - u (P.child 0 0) .east)
    (prolong (avgFaces u P) 0 0 .south - u (P.child 0 0) .south)
    (prolong (avgFaces u P) 0 0 .north - u (P.child 0 0) .north)
  have h10 := corner_es (prolong (avgFaces u P) 1 0 .west - u (P.child 1 0) .west)
    (prolong (avgFaces u P) 1 0 .east - u (P.child 1 0) .east)
    (prolong (avgFaces u P) 1 0 .south - u (P.child 1 0) .south)
    (prolong (avgFaces u P) 1 0 .north - u (P.child 1 0) .north)
  have h11 := corner_en (prolong (avgFaces u P) 1 1 .west - u (P.child 1 1) .west)
    (prolong (avgFaces u P) 1 1 .east - u (P.child 1 1) .east)
    (prolong (avgFaces u P) 1 1 .south - u (P.child 1 1) .south)
    (prolong (avgFaces u P) 1 1 .north - u (P.child 1 1) .north)
  have h01 := corner_wn (prolong (avgFaces u P) 0 1 .west - u (P.child 0 1) .west)
    (prolong (avgFaces u P) 0 1 .east - u (P.child 0 1) .east)
    (prolong (avgFaces u P) 0 1 .south - u (P.child 0 1) .south)
    (prolong (avgFaces u P) 0 1 .north - u (P.child 0 1) .north)
  simp only [parentChange, kidIndex, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    side_child]
  rw [meanSq_eq_sideVal (fun σ => prolong (avgFaces u P) 0 0 σ - u (P.child 0 0) σ),
    meanSq_eq_sideVal (fun σ => prolong (avgFaces u P) 1 0 σ - u (P.child 1 0) σ),
    meanSq_eq_sideVal (fun σ => prolong (avgFaces u P) 1 1 σ - u (P.child 1 1) σ),
    meanSq_eq_sideVal (fun σ => prolong (avgFaces u P) 0 1 σ - u (P.child 0 1) σ)]
  simp only [prolong, avgFaces, sideKids, halfDefect, sideVal_west, sideVal_east, sideVal_south,
    sideVal_north, if_true, Fin.isValue, one_ne_zero, if_false] at h00 h10 h11 h01 ⊢
  have hP := side_pos P
  nlinarith [h00, h10, h11, h01, sq_nonneg (side P)]

/-! ## H8* on the discrete model -/

/-- Distinct parents, at most one ring per kept pair and per parent side, and every kept square
at its parent's level. -/
def RingStructured (Ps : List Cell) (R : List Ring) : Prop :=
  Ps.Nodup ∧ (R.map fun r => r.2).Nodup ∧ (R.map fun r => (r.1, r.2.1)).Nodup ∧
    ∀ r ∈ R, r.2.2.l = r.1.l

instance (Ps : List Cell) (R : List Ring) : Decidable (RingStructured Ps R) := by
  unfold RingStructured; infer_instance

theorem sum_side (f : Side → ℚ) : ∑ s, f s = f .west + f .east + f .south + f .north := by
  rw [univ_side]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

theorem jointDelta_apply (u : Field) (R : List Ring) (c : Cell) (σ : Side) :
    jointDelta u R c σ = (R.map fun r => ringAmp u r * split r.2.1 r.2.2 c σ).sum := by
  induction R with
  | nil => simp [jointDelta]
  | cons r R ih =>
    simp only [jointDelta, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at ih ⊢
    rw [ih]

theorem sum_fiber {α : Type*} (l : List α) (k : α → Side) (f : α → ℚ) :
    (l.map f).sum = ∑ s : Side, ((l.filter fun a => k a = s).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : ∀ s, (((a :: l).filter fun b => k b = s).map f).sum =
        (if k a = s then f a else 0) + ((l.filter fun b => k b = s).map f).sum := by
      intro s; by_cases h : k a = s <;> simp [h]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      List.map_cons, List.sum_cons, ih]

theorem sum_filter_of_zero {α : Type*} (l : List α) (p : α → Bool) (f : α → ℚ)
    (h : ∀ a ∈ l, p a = false → f a = 0) : (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    by_cases hp : p a = true
    · simp [hp, ih']
    · have := h a List.mem_cons_self (by simpa using hp)
      simp [hp, ih', this]

theorem length_le_one_of_nodup_const {β : Type*} {l : List β} {b : β} (h : l.Nodup)
    (hc : ∀ x ∈ l, x = b) : l.length ≤ 1 := by
  match l, h, hc with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: t, h, hc =>
    exfalso
    have hx := hc x (by simp)
    have hy := hc y (by simp)
    rw [List.nodup_cons] at h
    exact h.1 (by simp [hx, hy])

/-- For `c = B.child a b`, `up c = B` (`eq_up`). -/
def up (c : Cell) : Cell := ⟨c.l - 1, c.i / 2, c.j / 2⟩

theorem eq_up {B c : Cell} {a b : Fin 2} (h : c = B.child a b) : B = up c := by
  subst h
  have := a.isLt; have := b.isLt
  simp only [up, child]
  exact Cell.ext (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

theorem split_off_up {s : Side} {B c : Cell} (h : B ≠ up c) (σ : Side) : split s B c σ = 0 :=
  split_off_children (fun _ _ e => h (eq_up e)) σ

theorem split_off_near {s : Side} {B c : Cell} (h0 : c ≠ (near s B).1) (h1 : c ≠ (near s B).2)
    (σ : Side) : split s B c σ = 0 := by
  cases s <;> simp only [near] at h0 h1 <;> simp [split, h0, h1]

theorem near_ne (s : Side) (B : Cell) : (near s B).1 ≠ (near s B).2 := by
  cases s <;> simp [near]

/-- The joint update vanishes on every cell outside `ringKept`. -/
theorem jointDelta_off_ringKept (u : Field) (R : List Ring) {c : Cell} (h : c ∉ ringKept R) :
    jointDelta u R c = 0 := by
  funext σ
  rw [jointDelta_apply]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have h0 : c ≠ (near r.2.1 r.2.2).1 := fun e => h (List.mem_dedup.2 (List.mem_flatMap.2
    ⟨r, hr, by simp [e]⟩))
  have h1 : c ≠ (near r.2.1 r.2.2).2 := fun e => h (List.mem_dedup.2 (List.mem_flatMap.2
    ⟨r, hr, by simp [e]⟩))
  simp [split_off_near h0 h1]

/-- On every cell, given distinct kept pairs, the joint update costs at most `3/2` of the sum of
the separate ring updates. -/
theorem cell_joint_le (u : Field) {R : List Ring} (hR : (R.map fun r => r.2).Nodup) (c : Cell) :
    meanSq (jointDelta u R c) ≤
      3 / 2 * (R.map fun r => meanSq fun σ => ringAmp u r * split r.2.1 r.2.2 c σ).sum := by
  set B₀ := up c
  set R' := R.filter fun r => r.2.2 = B₀
  have off : ∀ r ∈ R, (decide (r.2.2 = B₀)) = false → ∀ σ, split r.2.1 r.2.2 c σ = 0 :=
    fun r _ hr σ => split_off_up (by simpa using hr) σ
  have hJ : ∀ σ, jointDelta u R c σ =
      (R'.map fun r => ringAmp u r * split r.2.1 r.2.2 c σ).sum := fun σ => by
    rw [jointDelta_apply]
    exact sum_filter_of_zero _ _ _ fun r hr h => by rw [off r hr h σ, mul_zero]
  have hS : (R.map fun r => meanSq fun σ => ringAmp u r * split r.2.1 r.2.2 c σ).sum =
      (R'.map fun r => meanSq fun σ => ringAmp u r * split r.2.1 r.2.2 c σ).sum :=
    sum_filter_of_zero _ _ _ fun r hr h => by simp [meanSq, off r hr h]
  -- fibres of `R'` by side carry at most one ring
  have hsub : ∀ s, ((R'.filter fun r => r.2.1 = s).map fun r => r.2).Nodup := fun s =>
    hR.sublist (List.Sublist.map _ (List.filter_sublist.trans List.filter_sublist))
  have hone : ∀ s, (R'.filter fun r => r.2.1 = s).length ≤ 1 := fun s => by
    have := length_le_one_of_nodup_const (b := (s, B₀)) (hsub s) (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      have h1 := (List.mem_filter.1 hr).2
      have h2 := (List.mem_filter.1 (List.mem_filter.1 hr).1).2
      simp only [decide_eq_true_eq] at h1 h2
      exact Prod.ext h1 h2)
    simpa using this
  have hmem : ∀ s, ∀ r ∈ R'.filter (fun r => r.2.1 = s), r.2.1 = s ∧ r.2.2 = B₀ := by
    intro s r hr
    have h1 := (List.mem_filter.1 hr).2
    have h2 := (List.mem_filter.1 (List.mem_filter.1 hr).1).2
    simp only [decide_eq_true_eq] at h1 h2
    exact ⟨h1, h2⟩
  let x : Side → ℚ := fun s => ((R'.filter fun r => r.2.1 = s).map (ringAmp u)).sum
  have hJx : ∀ σ, jointDelta u R c σ = ∑ s, x s * split s B₀ c σ := fun σ => by
    rw [hJ σ, sum_fiber _ (fun r => r.2.1)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [List.map_congr_left (fun r hr => by rw [(hmem s r hr).1, (hmem s r hr).2]),
      List.sum_map_mul_right]
  have hSx : (R'.map fun r => meanSq fun σ => ringAmp u r * split r.2.1 r.2.2 c σ).sum =
      ∑ s, meanSq fun σ => x s * split s B₀ c σ := by
    rw [sum_fiber _ (fun r => r.2.1)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 := hone s
    have hm := hmem s
    simp only [x]
    generalize R'.filter (fun r => r.2.1 = s) = F at h1 hm
    match F, h1, hm with
    | [], _, _ => simp [meanSq]
    | [r], _, hm =>
      obtain ⟨e1, e2⟩ := hm r (by simp)
      simp [e1, e2]
  rw [hS, hSx, show jointDelta u R c = fun σ => ∑ s, x s * split s B₀ c σ from funext hJx]
  by_cases hl : c.l = 0
  · have z : ∀ s σ, split s B₀ c σ = 0 := fun s σ => split_off_children (fun a b e => by
      have := congrArg Cell.l e; simp only [child] at this; omega) σ
    simp [z, meanSq]
  · have hc : c = B₀.child ⟨c.i % 2, by omega⟩ ⟨c.j % 2, by omega⟩ := by
      simp only [B₀, up, child]
      exact Cell.ext (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    rw [hc]
    have := corner_update_le B₀ ⟨c.i % 2, by omega⟩ ⟨c.j % 2, by omega⟩ x
    simp only [sum_side]
    convert this using 2

/-- Over any finite set of cells, the update of one ring costs at most
`side B ^ 2 * δ ^ 2 / 3`. -/
theorem kept_ring_le {Kept : Finset Cell} (u : Field) (r : Ring) :
    ∑ c ∈ Kept, side c ^ 2 * meanSq (fun σ => ringAmp u r * split r.2.1 r.2.2 c σ) ≤
      side r.2.2 ^ 2 * ringAmp u r ^ 2 / 3 := by
  set n := near r.2.1 r.2.2
  let f : Cell → ℚ := fun c => side c ^ 2 * meanSq (fun σ => ringAmp u r * split r.2.1 r.2.2 c σ)
  have f0 : ∀ c, 0 ≤ f c := fun c => mul_nonneg (sq_nonneg _) (meanSq_nonneg _)
  have fz : ∀ c, c ≠ n.1 → c ≠ n.2 → f c = 0 := fun c h0 h1 => by
    simp only [f, split_off_near h0 h1, mul_zero]
    simp [meanSq]
  calc ∑ c ∈ Kept, f c ≤ ∑ c ∈ Kept ∪ {n.1, n.2}, f c :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun c _ _ => f0 c
    _ = ∑ c ∈ ({n.1, n.2} : Finset Cell), f c := by
        refine (Finset.sum_subset Finset.subset_union_right fun c _ hc => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact fz c hc.1 hc.2
    _ = f n.1 + f n.2 := Finset.sum_pair (near_ne _ _)
    _ = side r.2.2 ^ 2 * ringAmp u r ^ 2 / 3 := by
        rw [← ringCost_eq r.2.1 r.2.2 (ringAmp u r)]
        simp [energy, f, n]

/-- H8* on the ledger from the ring conditions alone: if every ring's parent is in `Ps` and its
kept pair carries the child halves of the parent side, and `RingStructured Ps R` holds, then
`jointChange` is at most five times the parent changes. No condition on the children of a parent
is assumed. -/
theorem jointChange_le_five_of_matched (u : Field) {Ps : List Cell} {R : List Ring}
    (hc : ∀ r ∈ R, r.1 ∈ Ps ∧
      u (near r.2.1 r.2.2).1 (opposite r.2.1) = u (sideKids r.2.1 r.1).1 r.2.1 ∧
      u (near r.2.1 r.2.2).2 (opposite r.2.1) = u (sideKids r.2.1 r.1).2 r.2.1)
    (hs : RingStructured Ps R) :
    jointChange u Ps R ≤ 5 * (Ps.map (parentChange u)).sum := by
  obtain ⟨hPs, hkey, hside, hlev⟩ := hs
  set Kept := ringKept R
  have hK : Kept.Nodup := List.nodup_dedup _
  have hRn : R.Nodup := hkey.of_map _
  -- every kept cell
  have e1 : energy Kept (jointDelta u R) 0 ≤ 3 / 2 *
      (Kept.map fun c => side c ^ 2 *
        (R.map fun r => meanSq fun σ => ringAmp u r * split r.2.1 r.2.2 c σ).sum).sum := by
    unfold energy
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun c _ => ?_
    have h := cell_joint_le u hkey c
    have : (fun s => jointDelta u R c s - (0 : Field) c s) = jointDelta u R c := by
      funext s; simp
    rw [this]
    nlinarith [sq_nonneg (side c)]
  -- regroup by ring
  have e2 : (Kept.map fun c => side c ^ 2 *
        (R.map fun r => meanSq fun σ => ringAmp u r * split r.2.1 r.2.2 c σ).sum).sum ≤
      (R.map fun r => side r.2.2 ^ 2 * ringAmp u r ^ 2 / 3).sum := by
    rw [← List.sum_toFinset _ hK, ← List.sum_toFinset _ hRn]
    simp only [← List.sum_toFinset _ hRn, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun r _ => kept_ring_le u r
  -- regroup by parent
  have amp : ∀ r ∈ R, ringAmp u r = halfDefect u r.1 r.2.1 := fun r hr => by
    obtain ⟨-, h0, h1⟩ := hc r hr
    simp only [ringAmp, halfDefect, h0, h1]
  have hsd : ∀ r ∈ R, side r.2.2 = side r.1 := fun r hr => by simp only [side, hlev r hr]
  let g : Cell × Side → ℚ := fun p => side p.1 ^ 2 * halfDefect u p.1 p.2 ^ 2 / 3
  have e3 : (R.map fun r => side r.2.2 ^ 2 * ringAmp u r ^ 2 / 3).sum ≤
      (Ps.map fun P => ∑ s, g (P, s)).sum := by
    rw [List.map_congr_left (fun r hr => by rw [amp r hr, hsd r hr]),
      ← List.sum_toFinset _ hRn, ← List.sum_toFinset _ hPs, ← Finset.sum_product]
    have inj : Set.InjOn (fun r : Ring => (r.1, r.2.1)) ↑R.toFinset := fun a ha b hb e =>
      List.inj_on_of_nodup_map hside (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) e
    rw [show (∑ r ∈ R.toFinset, side r.1 ^ 2 * halfDefect u r.1 r.2.1 ^ 2 / 3) =
        ∑ p ∈ R.toFinset.image (fun r : Ring => (r.1, r.2.1)), g p by
      rw [Finset.sum_image inj]]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by
      simp only [g]; positivity
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_product.2 ⟨List.mem_toFinset.2 (hc r (List.mem_toFinset.1 hr)).1,
      Finset.mem_univ _⟩
  have e4 : (Ps.map fun P => ∑ s, g (P, s)).sum ≤ 8 / 3 * (Ps.map (parentChange u)).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun P _ => ?_
    have := ring_costs_le_parent u P
    rw [sum_side]
    simp only [g]
    linarith
  unfold jointChange
  linarith

/-- H8* on the ledger. Under `RingConsistent u Ps R` and `RingStructured Ps R`, `jointChange` is at
most five times the parent changes: `cell_joint_le` bounds every kept cell by `3/2` of the
separate ring updates and `ring_costs_le_parent` bounds the rings of each parent by `8/3` of its
change. `coarsenField_change_le_five` is the statement for the coarsened field. -/
theorem jointChange_le_five (u : Field) {Ps : List Cell} {R : List Ring}
    (hc : RingConsistent u Ps R) (hs : RingStructured Ps R) :
    jointChange u Ps R ≤ 5 * (Ps.map (parentChange u)).sum := by
  exact jointChange_le_five_of_matched u hc.2 hs

/-! ## The simultaneous coarsening on fields -/

/-- The fresh leaf list `L` repeats no cell, the parents are distinct, and every parent is refined
in `L`: it is not a member and its four children are. -/
def FreshParents (L Ps : List Cell) : Prop :=
  L.Nodup ∧ Ps.Nodup ∧ ∀ P ∈ Ps, P ∉ L ∧ ∀ c ∈ P.children, c ∈ L

instance (L Ps : List Cell) : Decidable (FreshParents L Ps) := by
  unfold FreshParents; infer_instance

/-- Every kept cell of every ring is a member of `L` and a child of no parent, so it survives the
coarsening. -/
def RingSurvives (L Ps : List Cell) (R : List Ring) : Prop :=
  ∀ c ∈ ringKept R, c ∈ L ∧ ∀ P ∈ Ps, c ∉ P.children

instance (L Ps : List Cell) (R : List Ring) : Decidable (RingSurvives L Ps R) := by
  unfold RingSurvives; infer_instance

/-- The simultaneous coarsening on fields: each parent of `Ps` carries the means of its child
halves (`avgFaces`), every other cell the fresh field plus the joint ring update. -/
def coarsenField (u : Field) (Ps : List Cell) (R : List Ring) : Field := fun c =>
  if c ∈ Ps then avgFaces u c else u c + jointDelta u R c

/-- `c` is a child of a member of `Ps`. -/
def ChildOf (Ps : List Cell) (c : Cell) : Prop := 0 < c.l ∧ up c ∈ Ps

instance (Ps : List Cell) (c : Cell) : Decidable (ChildOf Ps c) := by
  unfold ChildOf; infer_instance

theorem childOf_iff {Ps : List Cell} {c : Cell} : ChildOf Ps c ↔ ∃ P ∈ Ps, c ∈ P.children := by
  constructor
  · rintro ⟨hl, hP⟩
    refine ⟨up c, hP, mem_children.2 ⟨⟨c.i % 2, by omega⟩, ⟨c.j % 2, by omega⟩, ?_⟩⟩
    simp only [up, child]
    exact Cell.ext (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · rintro ⟨P, hP, hc⟩
    obtain ⟨a, b, rfl⟩ := mem_children.1 hc
    refine ⟨by simp only [child]; omega, ?_⟩
    rw [← eq_up rfl]
    exact hP

/-- A field `v` on the coarsened mesh read on the fresh mesh: on a child of a parent, the
parent's normals restricted by `prolong`; elsewhere `v` itself. -/
def onFresh (Ps : List Cell) (v : Field) : Field := fun c =>
  if ChildOf Ps c then
    prolong (v (up c)) ⟨c.i % 2, Nat.mod_lt _ two_pos⟩ ⟨c.j % 2, Nat.mod_lt _ two_pos⟩
  else v c

theorem onFresh_child {Ps : List Cell} {P : Cell} (hP : P ∈ Ps) (v : Field) (a b : Fin 2) :
    onFresh Ps v (P.child a b) = prolong (v P) a b := by
  have hc : ChildOf Ps (P.child a b) := childOf_iff.2 ⟨P, hP, mem_children.2 ⟨a, b, rfl⟩⟩
  have hu : up (P.child a b) = P := (eq_up rfl).symm
  have ha := a.isLt
  have hb := b.isLt
  have ea : (⟨(P.child a b).i % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a :=
    Fin.ext (by simp only [child]; omega)
  have eb : (⟨(P.child a b).j % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b :=
    Fin.ext (by simp only [child]; omega)
  simp only [onFresh, if_pos hc, hu, ea, eb]

/-- The bridge to the energy forms of `Flux`. Under `FreshParents L Ps` and `RingSurvives L Ps R`
the ledger `jointChange` is the squared change over `L` from the fresh field to `coarsenField`,
read on the fresh mesh. -/
theorem jointChange_eq_energy (u : Field) {L Ps : List Cell} {R : List Ring}
    (hf : FreshParents L Ps) (hs : RingSurvives L Ps R) :
    energy L (onFresh Ps (coarsenField u Ps R)) u = jointChange u Ps R := by
  classical
  obtain ⟨hL, hPs, hP⟩ := hf
  set w := onFresh Ps (coarsenField u Ps R)
  let f : Cell → ℚ := fun K => side K ^ 2 * meanSq fun s => w K s - u K s
  have hE : energy L w u = ∑ K ∈ L.toFinset, f K := (List.sum_toFinset f hL).symm
  rw [hE, ← Finset.sum_filter_add_sum_filter_not L.toFinset (ChildOf Ps)]
  unfold jointChange
  congr 1
  · have himg : L.toFinset.filter (ChildOf Ps) =
        (Ps.toFinset ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2))).image
          fun p => p.1.child p.2.1 p.2.2 := by
      ext c
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true, Prod.exists]
      constructor
      · rintro ⟨-, hch⟩
        obtain ⟨P, hP', hcP⟩ := childOf_iff.1 hch
        obtain ⟨a, b, rfl⟩ := mem_children.1 hcP
        exact ⟨P, a, b, hP', rfl⟩
      · rintro ⟨P, a, b, hP', rfl⟩
        have hm : P.child a b ∈ P.children := mem_children.2 ⟨a, b, rfl⟩
        exact ⟨(hP P hP').2 _ hm, childOf_iff.2 ⟨P, hP', hm⟩⟩
    have inj : Set.InjOn (fun p : Cell × Fin 2 × Fin 2 => p.1.child p.2.1 p.2.2)
        ↑(Ps.toFinset ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2))) := by
      rintro ⟨P, a, b⟩ - ⟨P', a', b'⟩ - e
      obtain ⟨h1, h2, h3⟩ := child_injective e
      exact Prod.ext h1 (Prod.ext h2 h3)
    rw [himg, Finset.sum_image inj, Finset.sum_product, List.sum_toFinset _ hPs]
    congr 1
    refine List.map_congr_left fun P hPm => ?_
    simp only [f, w, onFresh_child hPm, coarsenField, if_pos hPm, parentChange, kidIndex,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    ring
  · have hw : ∀ K ∈ L, ¬ ChildOf Ps K → w K = u K + jointDelta u R K := by
      intro K hK hch
      have hKP : K ∉ Ps := fun h => (hP K h).1 hK
      simp only [w, onFresh, if_neg hch, coarsenField, if_neg hKP]
    have hf0 : ∀ K ∈ L, ¬ ChildOf Ps K → f K = side K ^ 2 * meanSq (jointDelta u R K) := by
      intro K hK hch
      simp only [f, hw K hK hch, Pi.add_apply, add_sub_cancel_left]
    have hsub : (ringKept R).toFinset ⊆ L.toFinset.filter fun K => ¬ ChildOf Ps K := by
      intro c hc
      obtain ⟨hcL, hcP⟩ := hs c (List.mem_toFinset.1 hc)
      refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 hcL, fun hch => ?_⟩
      obtain ⟨P, hP', hcP'⟩ := childOf_iff.1 hch
      exact hcP P hP' hcP'
    have hK : (ringKept R).Nodup := List.nodup_dedup _
    have hz : ∀ K ∈ L.toFinset.filter (fun K => ¬ ChildOf Ps K), K ∉ (ringKept R).toFinset →
        f K = 0 := by
      intro K hK' hK''
      obtain ⟨hKL, hch⟩ := Finset.mem_filter.1 hK'
      rw [hf0 K (List.mem_toFinset.1 hKL) hch,
        jointDelta_off_ringKept u R (fun h => hK'' (List.mem_toFinset.2 h))]
      simp [meanSq]
    have he : ∀ K ∈ (ringKept R).toFinset,
        f K = side K ^ 2 * meanSq fun s => jointDelta u R K s - (0 : Field) K s := by
      intro K hK'
      obtain ⟨hKL, hch⟩ := Finset.mem_filter.1 (hsub hK')
      rw [hf0 K (List.mem_toFinset.1 hKL) hch]
      simp
    unfold energy
    rw [← List.sum_toFinset _ hK, ← Finset.sum_subset hsub hz]
    exact Finset.sum_congr rfl he

/-- H8* for the coarsened field. Under `FreshParents L Ps`, `RingSurvives L Ps R`,
`RingConsistent u Ps R` and `RingStructured Ps R`, the squared change over `L` from the fresh
field to `coarsenField`, read on the fresh mesh, is at most five times the parent changes. -/
theorem coarsenField_change_le_five (u : Field) {L Ps : List Cell} {R : List Ring}
    (hf : FreshParents L Ps) (hs : RingSurvives L Ps R) (hc : RingConsistent u Ps R)
    (hst : RingStructured Ps R) :
    energy L (onFresh Ps (coarsenField u Ps R)) u ≤ 5 * (Ps.map (parentChange u)).sum := by
  rw [jointChange_eq_energy u hf hs]
  exact jointChange_le_five u hc hst

/-! ## H8* reusing `FreshRing.changeSq_le` -/

/-- Arithmetic reduction on `FreshRing` objects: a joint neighbour cost within `3/2` of the
separate neighbour costs gives at most five times the parent changes, by `changeSq_le`. The
cost `J` is free; `coarsenField_change_le_five` is the statement for the rational coarsened
field. -/
theorem five_of_cross_budget {ι : Type*} (S : Finset ι) {fine : ι → Set Side}
    (r : ∀ k, FreshRing (fine k)) {f : ι → ℝ} (h : ∀ k, (r k).Admissible (f k)) (J : ℝ)
    (hJ : J ≤ 3 / 2 * ∑ k ∈ S, ((r k).neighborCost (h k) .west + (r k).neighborCost (h k) .east +
      (r k).neighborCost (h k) .south + (r k).neighborCost (h k) .north)) :
    ∑ k ∈ S, ‖RepairContract.PhysicalRT0.fluxField ((r k).coarsen (h k)).parent.restrict -
        RepairContract.PhysicalRT0.fluxField (r k).patch‖ ^ 2 + J ≤
      5 * ∑ k ∈ S, ‖RepairContract.PhysicalRT0.fluxField ((r k).coarsen (h k)).parent.restrict -
        RepairContract.PhysicalRT0.fluxField (r k).patch‖ ^ 2 := by
  have single : ∀ k, ((r k).neighborCost (h k) .west + (r k).neighborCost (h k) .east +
      (r k).neighborCost (h k) .south + (r k).neighborCost (h k) .north) ≤
      8 / 3 * ‖RepairContract.PhysicalRT0.fluxField ((r k).coarsen (h k)).parent.restrict -
        RepairContract.PhysicalRT0.fluxField (r k).patch‖ ^ 2 := by
    intro k
    have := FreshRing.changeSq_le (h k)
    unfold FreshRing.changeSq at this
    linarith
  have sum_le := Finset.sum_le_sum (s := S) fun k _ => single k
  rw [← Finset.mul_sum] at sum_le
  linarith

/-! ## Exact witnesses -/

/-- Patch of `sharpRing`, with four fine sides. -/
noncomputable def sharpPatch : RepairContract.PhysicalRT0.Coeff :=
  ![1/4, -3/4, -1/4, 3/4, -1/4, 3/4, -1/4, -3/4, 1/4, 3/4, 1/4, -3/4, -1/4, -3/4, 1/4, 3/4]

noncomputable def sharpData : RepairContract.PhysicalRT0.Data :=
  ⟨fun _ => 0, ![1, -1], ![1, -1], ![-1, 1], ![-1, 1]⟩

noncomputable def sharpRing : FreshRing Set.univ :=
  ⟨sharpPatch, sharpData, fun s _ =>
    ⟨⟨s.halfNormal sharpData 0, 0, 0, 0⟩, ⟨s.halfNormal sharpData 1, 0, 0, 0⟩⟩⟩

theorem sharpRing_admissible : sharpRing.Admissible 0 where
  patch := by
    constructor <;> intro i <;> try intro j
    all_goals fin_cases i <;> (try fin_cases j) <;>
      norm_num [sharpRing, sharpPatch, sharpData,
        RepairContract.FiniteComparison.SplitRT0.cellDivergence,
        RepairContract.FiniteComparison.SplitRT0.horizontalComponent,
        RepairContract.FiniteComparison.SplitRT0.verticalComponent,
        RepairContract.FiniteComparison.SplitRT0.coefficientIndex]
  source _ := rfl
  whole _ hs := absurd (Set.mem_univ _) hs
  inner _ _ := ⟨rfl, rfl⟩
  shared _ _ := rfl

/-- The constant `11/3` of `FreshRing.changeSq_le` is attained: on `sharpRing` the ring change is
`11/3` times the parent change `1/2`. -/
theorem changeSq_le_sharp :
    sharpRing.changeSq sharpRing_admissible = 11 / 3 *
        ‖RepairContract.PhysicalRT0.fluxField (sharpRing.coarsen sharpRing_admissible).parent.restrict -
          RepairContract.PhysicalRT0.fluxField sharpRing.patch‖ ^ 2 ∧
      ‖RepairContract.PhysicalRT0.fluxField (sharpRing.coarsen sharpRing_admissible).parent.restrict -
          RepairContract.PhysicalRT0.fluxField sharpRing.patch‖ ^ 2 = 1 / 2 := by
  have hm : ‖RepairContract.PhysicalRT0.fluxField (sharpRing.coarsen sharpRing_admissible).parent.restrict -
      RepairContract.PhysicalRT0.fluxField sharpRing.patch‖ ^ 2 = 1 / 2 := by
    rw [RepairContract.OldOptimum.patch_difference_mass]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [FreshRing.coarsen, RepairContract.OldOptimum.averagedFaces,
      RepairContract.OldOptimum.halfMean, RepairContract.OldOptimum.Faces.parent,
      RepairContract.PhysicalRT0.ParentRT0.restrict, RepairContract.OldOptimum.childFaces,
      RepairContract.OldOptimum.Faces.difference, RepairContract.OldOptimum.Faces.meanSq,
      RepairContract.FiniteComparison.SplitRT0.horizontalComponent,
      RepairContract.FiniteComparison.SplitRT0.verticalComponent,
      RepairContract.FiniteComparison.SplitRT0.coefficientIndex, sharpRing, sharpPatch, sharpData]
  refine ⟨?_, hm⟩
  rw [FreshRing.changeSq_eq, hm]
  norm_num [RepairContract.OldOptimum.averagedFaces, RepairContract.OldOptimum.halfMean, sharpRing,
    sharpData]

end Navier.HangingFaceFlux.Quadtree
