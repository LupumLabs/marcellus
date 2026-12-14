import Max.BackwardEuler.AttenuatedRotationReset
import Max.Remeshing.RemeshingQuadraticEnvelope
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Size

/-! # Exact sparse polygon replay for attenuated rotation and reset

The checker takes decoded integer fields. A separate precision input determines the damping.
Shape and encoded integer widths are checked before rational arithmetic. The physical piece
is included automatically, alongside one square of a linear form per stored vertex.
-/

namespace Max.AttenuatedPolygonCertificate

set_option autoImplicit false

open scoped BigOperators
open RemeshingQuadraticEnvelope (maxValue maxValue_le_iff piece_le_maxValue)
open NeutralQuadraticEnvelope (State Label energy reset)

structure EncodedRat where
  numerator : ℤ
  denominator : ℕ

namespace EncodedRat

/-- Signed numerator magnitude and unsigned denominator widths, before reduction. -/
def Fits (r : EncodedRat) (bits : ℕ) : Prop :=
  r.numerator.natAbs.size ≤ bits ∧ r.denominator.size ≤ bits

instance (r : EncodedRat) (bits : ℕ) : Decidable (r.Fits bits) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _))

def Bounded (r : EncodedRat) (bits : ℕ) : Prop :=
  0 < r.denominator ∧ r.Fits bits

instance (r : EncodedRat) (bits : ℕ) : Decidable (r.Bounded bits) :=
  inferInstanceAs (Decidable (0 < r.denominator ∧ r.Fits bits))

def value (r : EncodedRat) : ℚ := (r.numerator : ℚ) / r.denominator

end EncodedRat

abbrev Vertex := ℚ × ℚ
abbrev EncodedVertex := EncodedRat × EncodedRat

structure Entry where
  index : ℕ
  weight : EncodedRat

structure Candidate where
  precision : ℕ
  vertices : Array EncodedVertex
  rotation : Array (Array Entry)

structure Budget where
  maxPrecision : ℕ
  maxVertices : ℕ
  coefficientBits : ℕ

def damping (b : ℕ) : ℚ := 1 - 1 / (2 : ℚ) ^ b

theorem damping_bounds (b : ℕ) : 0 ≤ damping b ∧ damping b ≤ 1 := by
  unfold damping
  exact ⟨sub_nonneg.mpr ((div_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))),
    sub_le_self _ (by positivity)⟩

def anchor : Vertex := (1 / 4, 0)

def InDisk (v : Vertex) : Prop := v.1 ^ 2 + v.2 ^ 2 ≤ (1 / 4 : ℚ) ^ 2

instance (v : Vertex) : Decidable (InDisk v) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The coordinates of the transformed row are those of \(\rho R^{\mathsf T}\). -/
def transform (ρ : ℚ) (v : Vertex) : Vertex :=
  (ρ * (3 * v.1 + 4 * v.2) / 5, ρ * (-4 * v.1 + 3 * v.2) / 5)

/-- An exact convex combination using stored vertices, with repetitions permitted. -/
structure ExactRow (vertices : Array Vertex) (target : Vertex)
    (terms : List (ℚ × Vertex)) : Prop where
  in_vertices : ∀ t ∈ terms, t.2 ∈ vertices
  weight_nonneg : ∀ t ∈ terms, 0 ≤ t.1
  sum_weight : (terms.map Prod.fst).sum = 1
  sum_x : (terms.map (fun t => t.1 * t.2.1)).sum = target.1
  sum_y : (terms.map (fun t => t.1 * t.2.2)).sum = target.2

/-- The geometry needed for comparison and descent, independent of the wire format. -/
structure ExactReplay (vertices : Array Vertex) (b : ℕ) : Prop where
  disk : ∀ v ∈ vertices, InDisk v
  has_anchor : anchor ∈ vertices
  rotation : ∀ v ∈ vertices, ∃ terms, ExactRow vertices (transform (damping b) v) terms

namespace Candidate

def coordinates (c : Candidate) : Array Vertex :=
  c.vertices.map fun v => (v.1.value, v.2.value)

@[simp] theorem coordinates_size (c : Candidate) : c.coordinates.size = c.vertices.size := by
  simp [coordinates]

def pieceCount (c : Candidate) : ℕ := c.vertices.size + 1

theorem pieceCount_eq_card (c : Candidate) :
    c.pieceCount = Fintype.card (Option (Fin c.coordinates.size)) := by
  simp [pieceCount]

structure HasShape (c : Candidate) (budget : Budget) (b : ℕ) : Prop where
  precision_pos : 1 ≤ b
  precision_le : b ≤ budget.maxPrecision
  header : c.precision = b
  nonempty : 0 < c.vertices.size
  count_le : c.vertices.size ≤ budget.maxVertices
  row_count : c.rotation.size = c.vertices.size
  vertex_bounds :
    ∀ v ∈ c.vertices, v.1.Bounded budget.coefficientBits ∧ v.2.Bounded budget.coefficientBits
  row_bounds : ∀ r ∈ c.rotation, (1 ≤ r.size ∧ r.size ≤ 3) ∧
    ∀ e ∈ r, e.index < c.vertices.size ∧ e.weight.Bounded budget.coefficientBits

def shapeAccepted (c : Candidate) (budget : Budget) (b : ℕ) : Bool :=
  decide (1 ≤ b ∧ b ≤ budget.maxPrecision ∧ c.precision = b ∧ 0 < c.vertices.size ∧
    c.vertices.size ≤ budget.maxVertices ∧ c.rotation.size = c.vertices.size) &&
  c.vertices.all (fun v => decide (v.1.Bounded budget.coefficientBits ∧
    v.2.Bounded budget.coefficientBits)) &&
  c.rotation.all (fun r => decide (1 ≤ r.size ∧ r.size ≤ 3) &&
    r.all fun e => decide (e.index < c.vertices.size ∧ e.weight.Bounded budget.coefficientBits))

theorem shapeAccepted_iff {c : Candidate} {budget : Budget} {b : ℕ} :
    c.shapeAccepted budget b = true ↔ c.HasShape budget b := by
  simp only [shapeAccepted, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem]
  constructor
  · rintro ⟨⟨⟨hpos, hprecision, hheader, hnonempty, hcount, hrows⟩, hvertex⟩, hrow⟩
    exact ⟨hpos, hprecision, hheader, hnonempty, hcount, hrows, hvertex, hrow⟩
  · intro h
    exact ⟨⟨⟨h.precision_pos, h.precision_le, h.header, h.nonempty, h.count_le, h.row_count⟩,
      h.vertex_bounds⟩, h.row_bounds⟩

/-- The default keeps this function total. Accepted shape proves every lookup in range. -/
private def terms (v : Array Vertex) (r : Array Entry) : Array (ℚ × Vertex) :=
  r.map fun e => (e.weight.value, v[e.index]?.getD (0, 0))

private def weightedCoordinate (proj : Vertex → ℚ) (p : Array (ℚ × Vertex)) : ℚ :=
  (p.toList.map (fun e => e.1 * proj e.2)).sum

private def rowAccepted (v : Array Vertex) (target : Vertex) (r : Array Entry) : Bool :=
  let p := terms v r
  p.all (fun e => decide (0 ≤ e.1)) &&
    decide ((p.toList.map Prod.fst).sum = 1) &&
    decide (weightedCoordinate Prod.fst p = target.1 ∧ weightedCoordinate Prod.snd p = target.2)

/-- This stage assumes shape has already been checked. -/
private def geometryAccepted (c : Candidate) (b : ℕ) : Bool :=
  let v := c.coordinates
  let ρ := damping b
  v.all (fun s => decide (InDisk s)) &&
    v.any (fun s => decide (s = anchor)) &&
    (v.zip c.rotation).all fun (s, r) => rowAccepted v (transform ρ s) r

/-- Replay on integer fields, using the external problem precision rather than the header. -/
def accepts (c : Candidate) (budget : Budget) (b : ℕ) : Bool :=
  if c.shapeAccepted budget b then c.geometryAccepted b else false

theorem accepts_hasShape {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) : c.HasShape budget b := by
  unfold accepts at h
  split at h
  · rename_i hs
    exact shapeAccepted_iff.mp hs
  · contradiction

private theorem accepts_geometry {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) : c.geometryAccepted b = true := by
  simpa [accepts, shapeAccepted_iff.mpr (accepts_hasShape h)] using h

private theorem geometry_disk {c : Candidate} {b : ℕ} (h : c.geometryAccepted b = true)
    (i : Fin c.coordinates.size) : InDisk c.coordinates[i] := by
  have h' : ∀ v ∈ c.coordinates, InDisk v := by
    simpa only [geometryAccepted, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] using
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  exact h' _ (Array.getElem_mem i.isLt)

private theorem geometry_anchor {c : Candidate} {b : ℕ} (h : c.geometryAccepted b = true) :
    ∃ i : Fin c.coordinates.size, c.coordinates[i] = anchor := by
  have h' : ∃ i, ∃ hi : i < c.coordinates.size, c.coordinates[i] = anchor := by
    simpa only [Array.any_eq_true, decide_eq_true_eq] using
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  obtain ⟨i, hi, hget⟩ := h'
  exact ⟨⟨i, hi⟩, hget⟩

private theorem geometry_row {c : Candidate} {budget : Budget} {b : ℕ}
    (hs : c.HasShape budget b) (h : c.geometryAccepted b = true)
    (i : Fin c.coordinates.size) :
    rowAccepted c.coordinates (transform (damping b) c.coordinates[i])
      (getElem c.rotation i.val (by simpa [hs.row_count] using i.isLt)) = true := by
  have hall : ∀ p ∈ c.coordinates.zip c.rotation,
      rowAccepted c.coordinates (transform (damping b) p.1) p.2 = true :=
    Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp h).2
  have hi : i.val < (c.coordinates.zip c.rotation).size := by
    simpa [hs.row_count] using i.isLt
  simpa using hall _ (Array.getElem_mem (xs := c.coordinates.zip c.rotation) hi)

private theorem sum_map_toList {α β : Type*} [AddCommMonoid β] (a : Array α) (f : α → β) :
    (a.toList.map f).sum = ∑ i : Fin a.size, f a[i] := by
  have ha : a.toList = List.ofFn (fun i : Fin a.size => a[i.val]) := by
    simpa only [Array.toList_ofFn] using congrArg Array.toList (Array.ofFn_getElem (xs := a)).symm
  conv_lhs => rw [ha, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem terms_vertex {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.HasShape budget b) {r : Array Entry} (hr : r ∈ c.rotation)
    (i : Fin (terms c.coordinates r).size) :
    ∃ j : Fin c.coordinates.size, (terms c.coordinates r)[i].2 = c.coordinates[j] := by
  have hi : i.val < r.size := by simpa [terms] using i.isLt
  have hj : r[i.val].index < c.coordinates.size := by
    simpa using ((h.row_bounds r hr).2 _ (Array.getElem_mem hi)).1
  refine ⟨⟨r[i.val].index, hj⟩, ?_⟩
  change (r.map fun e => (e.weight.value, c.coordinates[e.index]?.getD (0, 0)))[i.val].2 = _
  rw [Array.getElem_map, Array.getD_getElem?, dif_pos hj]
  rfl

private theorem exact_row {c : Candidate} {budget : Budget} {b : ℕ}
    (hs : c.HasShape budget b) {r : Array Entry} (hr : r ∈ c.rotation) {target : Vertex}
    (h : rowAccepted c.coordinates target r = true) :
    ExactRow c.coordinates target (terms c.coordinates r).toList := by
  obtain ⟨hweights, ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hw⟩ := Bool.and_eq_true_iff.mp hweights
  have hxy : weightedCoordinate Prod.fst (terms c.coordinates r) = target.1 ∧
      weightedCoordinate Prod.snd (terms c.coordinates r) = target.2 := decide_eq_true_eq.mp ha
  refine ⟨?_, ?_, decide_eq_true_eq.mp hw, hxy.1, hxy.2⟩
  · intro t ht
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ht
    have hb : i < (terms c.coordinates r).size := by simpa using hi
    obtain ⟨j, hj⟩ := terms_vertex hs hr ⟨i, hb⟩
    change (terms c.coordinates r)[i].2 = c.coordinates[j] at hj
    rw [← heq, Array.getElem_toList, hj]
    exact Array.getElem_mem j.isLt
  · simpa only [Array.mem_toList_iff, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] using hn

theorem accepts_exactReplay {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) : ExactReplay c.coordinates b := by
  have hs := c.accepts_hasShape h
  have hg := c.accepts_geometry h
  constructor
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    exact c.geometry_disk hg ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := c.geometry_anchor hg
    rw [← hi]
    exact Array.getElem_mem i.isLt
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    have hr : i < c.rotation.size := by simpa [hs.row_count] using hi
    exact ⟨_, exact_row hs (Array.getElem_mem hr) (c.geometry_row hs hg ⟨i, hi⟩)⟩

end Candidate

noncomputable section

/-- The form whose square is attached to the given row. -/
def form (s : Vertex) (x : State) : ℝ :=
  x.2 + (s.1 : ℝ) * x.1.re + (s.2 : ℝ) * x.1.im

def piece (c : Candidate) : Option (Fin c.coordinates.size) → State → ℝ
  | none, x => energy x
  | some i, x => form c.coordinates[i] x ^ 2

def envelope (c : Candidate) : State → ℝ := maxValue (piece c)

theorem piece_nonneg (c : Candidate) (i : Option (Fin c.coordinates.size)) (x : State) :
    0 ≤ piece c i x := by
  cases i <;> simp [piece, energy] <;> positivity

theorem energy_le_envelope (c : Candidate) (x : State) : energy x ≤ envelope c x :=
  piece_le_maxValue (piece c) x none

private theorem vertex_le_envelope (c : Candidate) (i : Fin c.coordinates.size) (x : State) :
    form c.coordinates[i] x ^ 2 ≤ envelope c x :=
  piece_le_maxValue (piece c) x (some i)

private theorem sq_le_gain {v : Vertex} (h : InDisk v) (x : State) :
    form v x ^ 2 ≤ (17 / 16) * energy x := by
  have hv : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr (show _ ≤ _ from h)
    simpa using hc
  have he : energy x = x.1.re ^ 2 + x.1.im ^ 2 + x.2 ^ 2 := by
    rw [energy, Complex.sq_norm, Complex.normSq_apply]
    ring
  calc
    form v x ^ 2 ≤ (1 + (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) * energy x := by
      rw [form, he]
      nlinarith [sq_nonneg (x.1.re - (v.1 : ℝ) * x.2),
        sq_nonneg (x.1.im - (v.2 : ℝ) * x.2),
        sq_nonneg ((v.1 : ℝ) * x.1.im - (v.2 : ℝ) * x.1.re)]
    _ ≤ (17 / 16) * energy x :=
      mul_le_mul_of_nonneg_right (by linarith) (by unfold energy; positivity)

private theorem envelope_le_gain_of_disk {c : Candidate}
    (h : ∀ v ∈ c.coordinates, InDisk v) (x : State) :
    envelope c x ≤ (17 / 16) * energy x := by
  apply (maxValue_le_iff (piece c) x _).2
  intro i
  cases i with
  | none =>
    change energy x ≤ _
    have : 0 ≤ energy x := by unfold energy; positivity
    linarith
  | some i => exact sq_le_gain (h _ (Array.getElem_mem i.isLt)) x

theorem envelope_le_gain {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) (x : State) :
    envelope c x ≤ (17 / 16) * energy x :=
  envelope_le_gain_of_disk (c.accepts_exactReplay h).disk x

private theorem form_rotate (ρ : ℚ) (v : Vertex) (x : State) :
    form v (AttenuatedRotationReset.rotate (ρ : ℝ) x) = form (transform ρ v) x := by
  simp [form, transform, AttenuatedRotationReset.rotate_coordinates]
  ring

private theorem energy_rotate_le (b : ℕ) (x : State) :
    energy (AttenuatedRotationReset.rotate (damping b : ℝ) x) ≤ energy x := by
  have h0 : (0 : ℝ) ≤ (damping b : ℝ) := by exact_mod_cast (damping_bounds b).1
  have h1 : (damping b : ℝ) ≤ (1 : ℝ) := by exact_mod_cast (damping_bounds b).2
  exact AttenuatedRotationReset.energy_rotate _ x (by simpa [abs_of_nonneg h0] using h1)

private theorem row_le_envelope {c : Candidate} {target : Vertex} {terms : List (ℚ × Vertex)}
    (h : ExactRow c.coordinates target terms) (x : State) :
    form target x ^ 2 ≤ envelope c x := by
  let p := terms.toArray
  let weight (i : Fin p.size) : ℝ := (p[i].1 : ℝ)
  have hn (i : Fin p.size) : 0 ≤ weight i := by
    exact Rat.cast_nonneg.mpr (h.weight_nonneg p[i] (by simp [p]))
  have hw : ∑ i, weight i = 1 := by
    have hq : (∑ i : Fin p.size, p[i].1) = 1 := by
      rw [← Candidate.sum_map_toList p Prod.fst]
      simpa [p] using h.sum_weight
    have hq := congrArg (fun w : ℚ => (w : ℝ)) hq
    simpa [weight] using hq
  have hc₁ : ∑ i : Fin p.size, weight i * (p[i].2.1 : ℝ) = (target.1 : ℝ) := by
    have hq : (∑ i : Fin p.size, p[i].1 * p[i].2.1) = target.1 := by
      rw [← Candidate.sum_map_toList p (fun t => t.1 * t.2.1)]
      simpa [p] using h.sum_x
    have hq := congrArg (fun w : ℚ => (w : ℝ)) hq
    simpa [weight] using hq
  have hc₂ : ∑ i : Fin p.size, weight i * (p[i].2.2 : ℝ) = (target.2 : ℝ) := by
    have hq : (∑ i : Fin p.size, p[i].1 * p[i].2.2) = target.2 := by
      rw [← Candidate.sum_map_toList p (fun t => t.1 * t.2.2)]
      simpa [p] using h.sum_y
    have hq := congrArg (fun w : ℚ => (w : ℝ)) hq
    simpa [weight] using hq
  have hf (y : State) : ∑ i : Fin p.size, weight i * form p[i].2 y = form target y := by
    simp only [form, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, hw, hc₁,
      hc₂, one_mul]
  have hjensen (y : State) :
      form target y ^ 2 ≤ ∑ i : Fin p.size, weight i * form p[i].2 y ^ 2 := by
    rw [← hf y]
    exact (Even.convexOn_pow (by decide : Even 2)).map_sum_le (fun i _ => hn i) hw
      (fun _ _ => Set.mem_univ _)
  calc
    form target x ^ 2 ≤ ∑ i : Fin p.size, weight i * form p[i].2 x ^ 2 := hjensen x
    _ ≤ ∑ i : Fin p.size, weight i * envelope c x := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hn i)
      have hi := h.in_vertices p[i] (by simp [p])
      obtain ⟨j, hj, heq⟩ := Array.mem_iff_getElem.mp hi
      rw [← heq]
      exact vertex_le_envelope c ⟨j, hj⟩ x
    _ = envelope c x := by rw [← Finset.sum_mul, hw, one_mul]

private theorem rotation_descent_of_rows {c : Candidate} {b : ℕ}
    (h : ExactReplay c.coordinates b) (x : State) :
    envelope c (AttenuatedRotationReset.rotate (damping b : ℝ) x) ≤ envelope c x := by
  apply (maxValue_le_iff (piece c) _ _).2
  intro i
  cases i with
  | none => exact (energy_rotate_le b x).trans (energy_le_envelope c x)
  | some i =>
    change form c.coordinates[i] (AttenuatedRotationReset.rotate (damping b : ℝ) x) ^ 2 ≤ _
    rw [form_rotate]
    obtain ⟨_, hrow⟩ := h.rotation _ (Array.getElem_mem i.isLt)
    exact row_le_envelope hrow x

theorem rotation_descent {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) (x : State) :
    envelope c (AttenuatedRotationReset.rotate (damping b : ℝ) x) ≤ envelope c x :=
  rotation_descent_of_rows (c.accepts_exactReplay h) x

@[simp] theorem envelope_axis (c : Candidate) (t : ℝ) : envelope c (0, t) = t ^ 2 := by
  apply le_antisymm
  · apply (maxValue_le_iff (piece c) _ _).2
    intro i
    cases i <;> simp [piece, energy, form]
  · simpa [energy] using energy_le_envelope c (0, t)

private theorem reset_descent_of_anchor {c : Candidate}
    (h : anchor ∈ c.coordinates) (x : State) : envelope c (reset x) ≤ envelope c x := by
  obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp h
  rw [NeutralQuadraticEnvelope.reset, NeutralQuadraticEnvelope.resetWith, envelope_axis]
  simpa [heq, form, anchor] using vertex_le_envelope c ⟨i, hi⟩ x

theorem reset_descent {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) (x : State) : envelope c (reset x) ≤ envelope c x :=
  reset_descent_of_anchor (c.accepts_exactReplay h).has_anchor x

private theorem step_descent_of_exactReplay {c : Candidate} {b : ℕ}
    (h : ExactReplay c.coordinates b) (l : Label) (x : State) :
    envelope c (AttenuatedRotationReset.step (damping b : ℝ) l x) ≤ envelope c x := by
  cases l
  · exact rotation_descent_of_rows h x
  · exact reset_descent_of_anchor h.has_anchor x

theorem step_descent {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) (l : Label) (x : State) :
    envelope c (AttenuatedRotationReset.step (damping b : ℝ) l x) ≤ envelope c x :=
  step_descent_of_exactReplay (c.accepts_exactReplay h) l x

private theorem word_descent_of_exactReplay {c : Candidate} {b : ℕ}
    (h : ExactReplay c.coordinates b) (w : List Label) (x : State) :
    envelope c (AttenuatedRotationReset.run (damping b : ℝ) w x) ≤ envelope c x := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons l w ih =>
    exact (ih (AttenuatedRotationReset.step (damping b : ℝ) l x)).trans
      (step_descent_of_exactReplay h l x)

theorem word_descent {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) (w : List Label) (x : State) :
    envelope c (AttenuatedRotationReset.run (damping b : ℝ) w x) ≤ envelope c x :=
  word_descent_of_exactReplay (c.accepts_exactReplay h) w x

/-- Integer or rational evaluators can supply the exact checked geometry directly. -/
theorem exact_replay_sound {c : Candidate} {b : ℕ}
    (h : ExactReplay c.coordinates b) (w : List Label) (x : State) :
    energy (AttenuatedRotationReset.run (damping b : ℝ) w x) ≤
      envelope c (AttenuatedRotationReset.run (damping b : ℝ) w x) ∧
    envelope c (AttenuatedRotationReset.run (damping b : ℝ) w x) ≤ envelope c x ∧
    envelope c x ≤ (17 / 16) * energy x :=
  ⟨energy_le_envelope c _, word_descent_of_exactReplay h w x, envelope_le_gain_of_disk h.disk x⟩

/-- Successful replay yields comparison and descent on every real state and finite word. -/
theorem accepts_sound {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) (w : List Label) (x : State) :
    energy (AttenuatedRotationReset.run (damping b : ℝ) w x) ≤
      envelope c (AttenuatedRotationReset.run (damping b : ℝ) w x) ∧
    envelope c (AttenuatedRotationReset.run (damping b : ℝ) w x) ≤ envelope c x ∧
    envelope c x ≤ (17 / 16) * energy x :=
  exact_replay_sound (c.accepts_exactReplay h) w x

theorem energy_word_le {c : Candidate} {budget : Budget} {b : ℕ}
    (h : c.accepts budget b = true) (w : List Label) (x : State) :
    energy (AttenuatedRotationReset.run (damping b : ℝ) w x) ≤ (17 / 16) * energy x :=
  let gain := accepts_sound h w x
  gain.1.trans (gain.2.1.trans gain.2.2)

end

end Max.AttenuatedPolygonCertificate

/-- info: 'Max.AttenuatedPolygonCertificate.accepts_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedPolygonCertificate.accepts_sound

/-- info: 'Max.AttenuatedPolygonCertificate.exact_replay_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedPolygonCertificate.exact_replay_sound
