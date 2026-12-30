import Max.Field.Yee
import Max.Field.Stencil

/-! Transposition of padded Yee rows and exact Poynting balance. -/

namespace Max.Field.Backward

open Aeneas Aeneas.Std Result WP
open MaxFieldYeeSource.field
open MaxFieldFrameSource.field.domain
open Boundary Yee Stencil

set_option autoImplicit false

variable {n stride : Usize}

def faceSource (e : Ends) (n stride : Usize) (i : ℕ) : Result ℕ :=
  match e with
  | .Periodic => do
    let plan ← yee.wrap_faces n stride
    ok (source plan i)
  | _ => ok i

theorem face_copy (l : Slab n stride) :
    ∃ plan, yee.wrap_faces n stride = ok plan ∧ plan.slab.val = l.width ∧
      plan.source.start.val = n.val * stride.val ∧
      plan.source.end.val = (n.val + 1) * stride.val ∧ plan.target.val = 0 := by
  have room := l.room
  have cap := (Nat.le_mul_of_pos_right (n.val + 2) l.positive).trans room
  obtain ⟨n₂, h₂, v₂⟩ := spec_imp_exists (Usize.add_spec (x := n) (y := 2#usize) cap)
  obtain ⟨width, hw, vw⟩ := spec_imp_exists
    (Usize.mul_spec (x := n₂) (y := stride) (by rwa [v₂]))
  obtain ⟨base, hb, vb⟩ := spec_imp_exists (Usize.mul_spec (x := n) (y := stride)
    ((Nat.mul_le_mul_right stride.val (by omega : n.val ≤ n.val + 2)).trans room))
  obtain ⟨n₁, h₁, v₁⟩ := spec_imp_exists
    (Usize.add_spec (x := n) (y := 1#usize) (by change n.val + 1 ≤ _; omega))
  obtain ⟨last, hl, vl⟩ := spec_imp_exists (Usize.mul_spec (x := n₁) (y := stride)
    ((Nat.mul_le_mul_right stride.val (by rw [v₁]; change n.val + 1 ≤ n.val + 2; omega)).trans room))
  simp only [yee.wrap_faces, h₂, hw, hb, h₁, hl, bind_tc_ok, ok.injEq]
  exact ⟨_, rfl, by rw [vw, v₂]; rfl, vb, by rw [vl, v₁]; rfl, rfl⟩

/-- Only the low ghost is overwritten. At openings both ghosts stay empty. -/
def lower (e : Ends) (n i : ℕ) :=
  match i, e with
  | 0, .Periodic => n
  | _, _ => i

theorem faces (l : Slab n stride) (e : Ends) (i : ℕ) (plane : i ≤ n.val) :
    faceSource e n stride (l.slot i) = ok (l.slot (lower e n.val i)) ∧
    faceSource e n stride (l.slot (i + 1)) = ok (l.slot (i + 1)) := by
  obtain ⟨plan, run, slab, first, last, dest⟩ := face_copy l
  have lane := l.inside
  cases e with
  | Conducting | Open => cases i <;> simp [faceSource, lower]
  | Periodic =>
    simp only [faceSource, run, bind_tc_ok, ok.injEq, source, first, last, slab, dest,
      l.chunk_at i (by omega), l.chunk_at (i + 1) (by omega)]
    cases i <;> simp only [Slab.slot, lower, Nat.succ_mul, Nat.zero_mul, Nat.add_zero,
      Nat.zero_add] <;> split_ifs <;> omega

def backward (e : Ends) (n stride start len : Usize) (k : ℕ) (carried : Bool) :
    Result (Option (ℕ × ℕ)) := do
  let pair ← yee.behind start len stride carried
  match pair with
  | none => ok none
  | some (lo, hi) =>
    let x ← laneIndex lo k
    let y ← laneIndex hi k
    let low ← faceSource e n stride x
    let high ← faceSource e n stride y
    ok (some (low, high))

theorem backward_exact (l : Slab n stride) (e : Ends) (start len : Usize) (k i : ℕ)
    (inside : k < len.val) (plane : i ≤ n.val) (position : start.val + k = l.slot (i + 1))
    (pad : stride.val ≤ start.val) (fit : start.val + len.val ≤ Usize.max) :
    backward e n stride start len k true =
      ok (some (l.slot (lower e n.val i), l.slot (i + 1))) := by
  have nz : stride ≠ 0#usize := by
    intro h
    have pos := l.positive
    rw [h] at pos
    exact (Nat.lt_irrefl 0) pos
  obtain ⟨down, hd, dv, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := start) (y := stride) pad)
  obtain ⟨lo, hlo, lv⟩ := spec_imp_exists (Usize.add_spec (x := down) (y := len) (by omega))
  obtain ⟨hi, hhi, hv⟩ := spec_imp_exists (Usize.add_spec (x := start) (y := len) fit)
  have a : down.val + k < lo.val := by omega
  have b : start.val + k < hi.val := by omega
  have belowSlot : down.val + k = l.slot i := by
    unfold Slab.slot at position ⊢
    rw [Nat.succ_mul] at position
    omega
  obtain ⟨low, high⟩ := faces l e i plane
  simp [backward, yee.behind, nz, hd, hlo, hhi, laneIndex, a, b]
  simp [position, belowSlot, low, high]

/-- Empty components and collapsed directions produce no row in either sweep. -/
theorem skipped (e : Ends) (n stride start len : Usize) (k : ℕ) (carried : Bool)
    (h : stride = 0#usize ∨ carried = false) :
    forward e n stride start len k carried = ok none ∧
    backward e n stride start len k carried = ok none := by
  rcases h with rfl | rfl <;> simp [forward, backward, yee.ahead, yee.behind]

noncomputable section
open scoped Classical
variable {E F L : Type}

/-- The same geometric line appears once in each sweep, with the output
and input components exchanged. -/
structure Layout (l : Line E F) where
  cells : Usize
  size : cells.val = l.cells
  p : Pitch
  normal : Usize
  along : Usize
  edge : Usize
  axis : Cartesian normal
  order : MaxFieldEnergySource.field.grid.curl_axes normal =
    ok (if l.reverse then Energy.axes edge along else Energy.axes along edge)
  origin : Flux.Site
  slab : Slab cells (p along)
  align : address p origin = slab.slot (origin along + 1)
  faceRow : ∀ j, j < l.cells → Row p (Function.update origin along j)
  room : ∀ j (h : j < l.cells),
    address p (coord (faceRow j h).first) + (p along).val + (faceRow j h).len.val ≤ Usize.max
  edgeRow : ∀ i, Active l.ends true l.cells i → Row p (Function.update origin along i)
  edges : ℕ → Option E
  faces : ℕ → Option F
  edgeAt : ∀ i, i ≤ l.cells → (i = l.cells → l.ends ≠ .Periodic) →
    edges (slab.slot (i + 1)) = l.edge i
  faceAt : ∀ j, j < l.cells → faces (slab.slot (j + 1)) = some (l.face j)
  low : l.ends ≠ .Periodic → faces (slab.slot 0) = none
  high : l.ends = .Open → faces (slab.slot (cells.val + 1)) = none

namespace Layout

variable {l : Line E F} (b : Layout l)

private theorem axes_eq {i j x y : Usize} (h : Energy.axes i j = Energy.axes x y) :
    i = x ∧ j = y := by
  have e := congrArg (fun a => a.val.map (fun t => t.val)) h
  simp [Energy.axes, Array.make] at e
  exact ⟨e.1, e.2.1⟩

theorem swap : Cartesian b.along ∧ b.along ≠ b.edge ∧ b.along ≠ b.normal ∧
    MaxFieldEnergySource.field.grid.curl_axes b.edge =
      ok (if l.reverse then Energy.axes b.along b.normal else Energy.axes b.normal b.along) := by
  obtain ⟨x, y, z⟩ := Energy.curl_axes
  have h := b.order
  rcases b.axis with a | a | a <;> cases r : l.reverse <;>
    simp only [a, x, y, z, r, Bool.false_eq_true, if_false, if_true, ok.injEq] at h ⊢ <;>
    obtain ⟨i, j⟩ := axes_eq h <;> rw [← i, ← j] <;>
    simp [Cartesian, x, y, z]

theorem slot (i : ℕ) :
    address b.p (Function.update b.origin b.along i) = b.slab.slot (i + 1) := by
  have h := shifted b.p b.origin b.along i b.swap.1
  rw [b.align] at h
  simp only [Slab.slot, Nat.succ_mul] at h ⊢
  omega

theorem padding (first : Pitch) :
    (b.p b.along).val ≤ address b.p (coord first) := by
  rcases b.swap.1 with a | a | a <;> rw [a] <;> unfold address <;>
    simp only [Nat.succ_mul] <;> omega

/-- Read the sign of an oriented incidence in the two-term curl. -/
def signed (a d c : Usize) (value : ℝ) : Result ℝ := do
  let order ← MaxFieldEnergySource.field.grid.curl_axes a
  if order = Energy.axes d c then ok value
  else if order = Energy.axes c d then ok (-value)
  else fail .arrayOutOfBounds

theorem signs (v : ℝ) :
    signed b.normal b.along b.edge v = ok (l.sign * v) ∧
    signed b.edge b.along b.normal v = ok (-l.sign * v) := by
  obtain ⟨_, edge, normal, swap⟩ := b.swap
  have e : Energy.axes b.edge b.along ≠ Energy.axes b.along b.edge :=
    fun eq => edge (axes_eq eq).1.symm
  have n : Energy.axes b.normal b.along ≠ Energy.axes b.along b.normal :=
    fun eq => normal (axes_eq eq).1.symm
  cases h : l.reverse <;> simp [signed, b.order, swap, h, Line.sign, e, n]

/-- Run the forward row for the j-th face of this line. -/
def induction (dt : ℝ) (u : E → ℝ) (j : ℕ) (h : j < l.cells) : Result ℝ := do
  let r := b.faceRow j h
  let start ← yee.entry (triple r.first) (triple b.p)
  let pair ← forward l.ends b.cells (b.p b.along) start r.len r.k true
  match pair with
  | none => ok 0
  | some (lo, hi) =>
    signed b.normal b.along b.edge
      (dt * l.length * (Stencil.read u (b.edges hi) - Stencil.read u (b.edges lo)))

theorem induction_exact (dt : ℝ) (u : E → ℝ) (j : ℕ) (h : j < l.cells) :
    b.induction dt u j h = ok (l.sign * dt * l.length *
      (Stencil.read u (l.edge (top l.ends l.cells j)) - Stencil.read u (l.edge j))) := by
  let r := b.faceRow j h
  obtain ⟨start, run, base, loc⟩ := r.entry
  have cell : j < b.cells.val := by rwa [b.size]
  have span := forward_exact b.slab l.ends start r.len r.k j r.inside cell
    (loc.trans (b.slot j)) (by rw [base]; exact b.room j h)
  have hi : top l.ends l.cells j ≤ l.cells := by
    cases l.ends <;> simp [top] <;> (try split_ifs) <;> omega
  have endAt : top l.ends l.cells j = l.cells → l.ends ≠ .Periodic := by
    intro last seam
    rw [seam, top] at last
    split_ifs at last <;> omega
  rw [b.size] at span
  simp only [induction, show b.faceRow j h = r from rfl, run, bind_tc_ok, span,
    b.edgeAt j h.le (by omega), b.edgeAt _ hi endAt, (b.signs _).1, mul_assoc]

theorem neighbors (H : F → ℝ) (i : ℕ) (active : Active l.ends true l.cells i) :
    Stencil.read H (b.faces (b.slab.slot (lower l.ends l.cells i))) =
      sample (H ∘ l.face) (below l.ends l.cells i) ∧
    Stencil.read H (b.faces (b.slab.slot (i + 1))) =
      sample (H ∘ l.face) (above l.cells i) := by
  have bound : i ≤ l.cells := by cases ends : l.ends <;> simp [Active, ends] at active <;> omega
  constructor
  · cases i with
    | zero =>
      by_cases seam : l.ends = .Periodic
      · have pos := l.positive
        have last := b.faceAt (l.cells - 1) (by omega)
        rw [show l.cells - 1 + 1 = l.cells by omega] at last
        simp [lower, below, Stencil.read, sample, seam, last]
      · have ghost := b.low seam
        cases ends : l.ends <;> simp [ends] at seam <;> simp [lower, below, Stencil.read, sample, ghost]
    | succ j => simp [lower, below, Stencil.read, sample, b.faceAt j bound]
  · by_cases cell : i < l.cells
    · simp [above, cell, sample, Stencil.read, b.faceAt i cell]
    · have ends : l.ends = .Open := by cases h : l.ends <;> simp [Active, h] at active ⊢ <;> omega
      have ghost := b.high ends
      rw [b.size] at ghost
      have last : i = l.cells := by omega
      simp [above, last, sample, Stencil.read, ghost]

def drive (H : F → ℝ) (i : ℕ) (h : Active l.ends true l.cells i) : Result ℝ := do
  let r := b.edgeRow i h
  let start ← yee.entry (triple r.first) (triple b.p)
  let pair ← backward l.ends b.cells (b.p b.along) start r.len r.k true
  match pair with
  | none => ok 0
  | some (lo, hi) =>
    signed b.edge b.along b.normal
      (1 / (l.area * l.across) * (Stencil.read H (b.faces hi) - Stencil.read H (b.faces lo)))

theorem drive_exact (H : F → ℝ) (i : ℕ) (h : Active l.ends true l.cells i) :
    b.drive H i h = ok (l.sign * (1 / (l.area * l.across)) *
      (sample (H ∘ l.face) (below l.ends l.cells i) - sample (H ∘ l.face) (above l.cells i))) := by
  let r := b.edgeRow i h
  obtain ⟨start, run, base, loc⟩ := r.entry
  have plane : i ≤ b.cells.val := by
    rw [b.size]
    cases ends : l.ends <;> simp [Active, ends] at h <;> omega
  have span := backward_exact b.slab l.ends start r.len r.k i r.inside plane
    (loc.trans (b.slot i)) (by rw [base]; exact b.padding _) (by rw [base]; exact r.room)
  rw [b.size] at span
  obtain ⟨lo, hi⟩ := b.neighbors H i h
  simp only [drive, show b.edgeRow i h = r from rfl, run, bind_tc_ok, span, hi, lo,
    (b.signs _).2, ok.injEq]
  ring

end Layout

/-- Omitting the collapsed periodic axis of a plane drops two zero terms. -/
theorem collapsed (l : Line E F) (one : l.cells = 1) (seam : l.ends = .Periodic)
    (dt : ℝ) (u : E → ℝ) (H : F → ℝ) :
    l.ahead dt u = (fun _ => 0) ∧ l.behind H = (fun _ => 0) := by
  have none : l.edge 1 = none := (l.omitted 1).mpr (by simp [Active, seam, one])
  constructor <;> funext i <;>
    simp [Line.ahead, Line.behind, gather, top, below, above, one, seam,
      Finset.sum_range_succ, none]

/-- A successful row contribution supplies every term in the sum. Inactive
planes have no destination and need no read. -/
def Induced {l : Line E F} (b : Layout l) (dt : ℝ) (u : E → ℝ) (out : F → ℝ) :=
  ∃ v : ℕ → ℝ, (∀ j (h : j < l.cells), b.induction dt u j h = ok (v j)) ∧
    out = gather l.cells (fun j => some (l.face j)) v

def Driven {l : Line E F} (b : Layout l) (H : F → ℝ) (out : E → ℝ) :=
  ∃ v : ℕ → ℝ, (∀ i (h : Active l.ends true l.cells i), b.drive H i h = ok (v i)) ∧
    out = gather (l.cells + 1) l.edge v

theorem Induced.ahead {l : Line E F} {b : Layout l} {dt : ℝ} {u : E → ℝ} {out : F → ℝ}
    (h : Induced b dt u out) : out = l.ahead dt u := by
  obtain ⟨v, run, rfl⟩ := h
  funext face
  unfold Line.ahead gather
  refine Finset.sum_congr rfl fun j hj => ?_
  have cell := Finset.mem_range.mp hj
  rw [ok.inj ((run j cell).symm.trans (b.induction_exact dt u j cell))]

theorem Driven.behind {l : Line E F} {b : Layout l} {H : F → ℝ} {out : E → ℝ}
    (h : Driven b H out) : out = l.behind H := by
  obtain ⟨v, run, rfl⟩ := h
  funext edge
  unfold Line.behind gather
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases active : Active l.ends true l.cells i
  · rw [ok.inj ((run i active).symm.trans (b.drive_exact H i active))]
  · simp [(l.omitted i).mpr active]

open Energy
variable [Fintype E] [Fintype F] [Fintype L]

/-- Every valid layout produces both sweeps, adjoint under the energy weights. -/
theorem transpose (lines : L → Line E F) (blocks : ∀ k, Layout (lines k))
    (dt volume : ℝ) (u : E → ℝ) (f : F → Face) (r : F → ℝ)
    (fit : ∀ k, (lines k).Matches volume f r) :
    ∃ (a : L → F → ℝ) (b : L → E → ℝ),
      (∀ k, Induced (blocks k) dt u (a k)) ∧
      (∀ k, Driven (blocks k) (fun j => r j * (f j).middle) (b k)) ∧
      ∑ j, (∑ k, a k j) * (f j).intensity =
      ∑ i, 2 * (dt * volume / 4) * (∑ k, b k i) * u i := by
  let H := fun j => r j * (f j).middle
  refine ⟨fun k => (lines k).ahead dt u, fun k => (lines k).behind H, ?_, ?_,
    Stencil.transpose lines dt volume u f r fit⟩
  · intro k
    let l := lines k
    exact ⟨fun j => l.sign * dt * l.length *
        (Stencil.read u (l.edge (top l.ends l.cells j)) - Stencil.read u (l.edge j)),
      (blocks k).induction_exact dt u, rfl⟩
  · intro k
    let l := lines k
    exact ⟨fun i => l.sign * (1 / (l.area * l.across)) *
        (sample (H ∘ l.face) (below l.ends l.cells i) - sample (H ∘ l.face) (above l.cells i)),
      (blocks k).drive_exact H, rfl⟩

/-- With exact updates on the same blocks the energy ledger closes. -/
theorem poynting (lines : L → Line E F) (blocks : ∀ k, Layout (lines k))
    (dt volume : ℝ) (e : E → Step) (f : F → Face) (r : F → ℝ)
    (fit : ∀ k, (lines k).Matches volume f r) (step : ∀ i, (e i).Realized)
    (a c : L → F → ℝ) (b : L → E → ℝ)
    (before : ∀ k, Induced (blocks k) dt (fun i => (e i).old) (a k))
    (after : ∀ k, Induced (blocks k) dt (fun i => (e i).new) (c k))
    (drive : ∀ k, Driven (blocks k) (fun j => r j * (f j).middle) (b k))
    (ampere : ∀ i, (e i).curl = ∑ k, b k i)
    (old : ∀ j, (f j).middle - (f j).previous = -∑ k, a k j)
    (new : ∀ j, (f j).next - (f j).middle = -∑ k, c k j) :
    total (dt * volume / 4) e f = ok 0 := by
  rw [funext fun k => (drive k).behind] at ampere
  rw [funext fun k => (before k).ahead] at old
  rw [funext fun k => (after k).ahead] at new
  exact Stencil.poynting lines dt volume e f r fit step ampere old new

end
end Max.Field.Backward


/-- info: 'Max.Field.Backward.backward_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Backward.backward_exact


/-- info: 'Max.Field.Backward.transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Backward.transpose


/-- info: 'Max.Field.Backward.poynting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Backward.poynting
