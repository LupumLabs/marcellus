import Max.Generated.FieldYeeSource
import Max.Field.Flux

/-! Forward Yee differences in padded Rust blocks. -/

namespace Max.Field.Yee

open Aeneas Aeneas.Std Result WP
open MaxFieldYeeSource.field
open MaxFieldFrameSource.field.domain
open Boundary

set_option autoImplicit false

abbrev Pitch := Usize → Usize
abbrev Range := core.ops.range.Range Usize

def triple (u : Pitch) : Array Usize 3#usize :=
  Array.make 3#usize [u 0#usize, u 1#usize, u 2#usize]

def coord (i : Pitch) : Flux.Site := fun d => (i d).val

def address (p : Pitch) (s : Flux.Site) : ℕ :=
  (s 0#usize + 1) * (p 0#usize).val +
  (s 1#usize + 1) * (p 1#usize).val +
  (s 2#usize + 1) * (p 2#usize).val

def Cartesian (d : Usize) := d = 0#usize ∨ d = 1#usize ∨ d = 2#usize

private theorem offset_exact (i p : Usize) (fit : (i.val + 1) * p.val ≤ Usize.max) :
    ∃ j, yee.offset i p = ok j ∧ j.val = (i.val + 1) * p.val := by
  rw [Nat.succ_mul] at fit
  obtain ⟨m, hm, mv⟩ := spec_imp_exists (Usize.mul_spec (x := i) (y := p) (by omega))
  obtain ⟨j, hj, jv⟩ := spec_imp_exists (Usize.add_spec (x := m) (y := p) (by omega))
  exact ⟨j, by simp [yee.offset, hm, hj], by rw [Nat.succ_mul, jv, mv]⟩

theorem entry_exact (i p : Pitch) (fit : address p (coord i) ≤ Usize.max) :
    ∃ start, yee.entry (triple i) (triple p) = ok start ∧ start.val = address p (coord i) := by
  unfold address coord at fit
  obtain ⟨x, hx, xv⟩ := offset_exact (i 0#usize) (p 0#usize) (by omega)
  obtain ⟨y, hy, yv⟩ := offset_exact (i 1#usize) (p 1#usize) (by omega)
  obtain ⟨z, hz, zv⟩ := offset_exact (i 2#usize) (p 2#usize) (by omega)
  obtain ⟨m, hm, mv⟩ := spec_imp_exists (Usize.add_spec (x := x) (y := y) (by omega))
  obtain ⟨s, hs, sv⟩ := spec_imp_exists (Usize.add_spec (x := m) (y := z) (by omega))
  refine ⟨s, ?_, by rw [sv, mv, xv, yv, zv]; rfl⟩
  have get (t : Pitch) :
      Array.index_usize (triple t) 0#usize = ok (t 0#usize) ∧
      Array.index_usize (triple t) 1#usize = ok (t 1#usize) ∧
      Array.index_usize (triple t) 2#usize = ok (t 2#usize) := ⟨rfl, rfl, rfl⟩
  simp [yee.entry, (get i).1, (get i).2.1, (get i).2.2, (get p).1,
    (get p).2.1, (get p).2.2, hx, hy, hz, hm, hs]

theorem shifted (p : Pitch) (s : Flux.Site) (d : Usize) (i : ℕ) (axis : Cartesian d) :
    address p (Function.update s d i) + s d * (p d).val =
      address p s + i * (p d).val := by
  rcases axis with rfl | rfl | rfl <;>
    simp [address, show 0#usize ≠ 1#usize by decide,
      show 0#usize ≠ 2#usize by decide, show 1#usize ≠ 2#usize by decide] <;> ring

/-- One element of a contiguous row along the fastest axis. -/
structure Row (p : Pitch) (s : Flux.Site) where
  first : Pitch
  len : Usize
  k : ℕ
  inside : k < len.val
  inner : Usize
  axis : Cartesian inner
  unit : (p inner).val = 1
  site : s = Function.update (coord first) inner ((first inner).val + k)
  room : address p (coord first) + len.val ≤ Usize.max

variable {p : Pitch} {s : Flux.Site}

theorem Row.entry (r : Row p s) :
    ∃ start, yee.entry (triple r.first) (triple p) = ok start ∧
      start.val = address p (coord r.first) ∧ start.val + r.k = address p s := by
  obtain ⟨start, run, v⟩ := entry_exact r.first p (by have := r.room; omega)
  have eq := shifted p (coord r.first) r.inner ((r.first r.inner).val + r.k) r.axis
  rw [← r.site, r.unit, Nat.mul_one, Nat.mul_one] at eq
  exact ⟨start, run, v, by unfold coord at eq; rw [v]; unfold coord; omega⟩

/-- A lane stays in the same slab when its coordinate changes by one. -/
structure Slab (n stride : Usize) where
  chunk : ℕ
  lane : ℕ
  inside : lane < stride.val
  room : (n.val + 2) * stride.val ≤ Usize.max

variable {n stride : Usize}

def Slab.width (_ : Slab n stride) := (n.val + 2) * stride.val
def Slab.slot (l : Slab n stride) (i : ℕ) :=
  l.chunk * l.width + i * stride.val + l.lane

theorem Slab.positive (l : Slab n stride) : 0 < stride.val :=
  Nat.zero_lt_of_lt l.inside

theorem Slab.slot_inside (l : Slab n stride) (i : ℕ) (hi : i ≤ n.val + 1) :
    l.chunk * l.width ≤ l.slot i ∧ l.slot i < (l.chunk + 1) * l.width := by
  have lane := l.inside
  have top := Nat.mul_le_mul_right stride.val hi
  rw [Nat.succ_mul] at top
  rw [Nat.succ_mul]
  unfold slot width
  rw [Nat.succ_mul, Nat.succ_mul n.val]
  omega

theorem Slab.chunk_at (l : Slab n stride) (i : ℕ) (hi : i ≤ n.val + 1) :
    l.slot i / l.width = l.chunk :=
  Nat.div_eq_of_lt_le (l.slot_inside i hi).1 (l.slot_inside i hi).2

/-- Read the pre-copy address of a lane after copy_within. -/
def source (plan : yee.Seam) (i : ℕ) : ℕ :=
  let base := i / plan.slab.val * plan.slab.val
  let low := base + plan.target.val
  if low ≤ i ∧ i < low + (plan.source.end.val - plan.source.start.val) then
    base + plan.source.start.val + (i - low)
  else i

def edgeSource (e : Ends) (n stride : Usize) (i : ℕ) : Result ℕ :=
  match e with
  | .Periodic => do
    let plan ← yee.wrap_edges n stride
    ok (source plan i)
  | _ => ok i

theorem Slab.edge_copy (l : Slab n stride) :
    ∃ plan, yee.wrap_edges n stride = ok plan ∧ plan.slab.val = l.width ∧
      plan.source.start.val = stride.val ∧ plan.source.end.val = 2 * stride.val ∧
      plan.target.val = (n.val + 1) * stride.val := by
  have room := l.room
  have cap := (Nat.le_mul_of_pos_right (n.val + 2) l.positive).trans room
  obtain ⟨n₂, h₂, v₂⟩ := spec_imp_exists
    (Usize.add_spec (x := n) (y := 2#usize) cap)
  obtain ⟨width, hw, vw⟩ := spec_imp_exists
    (Usize.mul_spec (x := n₂) (y := stride) (by rwa [v₂]))
  obtain ⟨twice, ht, vt⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := stride)
      ((Nat.mul_le_mul_right stride.val (by change 2 ≤ n.val + 2; omega)).trans room))
  obtain ⟨n₁, h₁, v₁⟩ := spec_imp_exists
    (Usize.add_spec (x := n) (y := 1#usize) (by change n.val + 1 ≤ _; omega))
  obtain ⟨dest, hd, vd⟩ := spec_imp_exists
    (Usize.mul_spec (x := n₁) (y := stride)
      ((Nat.mul_le_mul_right stride.val (by rw [v₁]; change n.val + 1 ≤ n.val + 2; omega)).trans room))
  simp only [yee.wrap_edges, h₂, hw, ht, h₁, hd, bind_tc_ok, ok.injEq]
  exact ⟨_, rfl, by rw [vw, v₂]; rfl, rfl, vt, by rw [vd, v₁]; rfl⟩

theorem Slab.edges (l : Slab n stride) (e : Ends) (j : ℕ) (cell : j < n.val) :
    edgeSource e n stride (l.slot (j + 1)) = ok (l.slot (j + 1)) ∧
    edgeSource e n stride (l.slot (j + 2)) =
      ok (l.slot (top e n.val j + 1)) := by
  obtain ⟨plan, run, slab, first, last, dest⟩ := l.edge_copy
  have lane := l.inside
  have before := Nat.mul_le_mul_right stride.val (show j + 1 ≤ n.val from cell)
  cases e with
  | Conducting | Open => simp [edgeSource, top]
  | Periodic =>
    simp only [edgeSource, run, bind_tc_ok, ok.injEq, source, first, last, slab, dest,
      l.chunk_at (j + 1) (by omega), l.chunk_at (j + 2) (by omega), top]
    simp only [slot]
    by_cases lastCell : j + 1 = n.val
    · rw [if_pos lastCell, show j + 2 = n.val + 1 by omega, lastCell]
      simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel]
      split_ifs <;> omega
    · have later := Nat.mul_le_mul_right stride.val (show j + 2 ≤ n.val by omega)
      rw [if_neg lastCell]
      simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel] at *
      split_ifs <;> omega

def laneIndex (r : Range) (k : ℕ) : Result ℕ :=
  if r.start.val + k < r.end.val then ok (r.start.val + k) else fail .arrayOutOfBounds

def forward (e : Ends) (n stride start len : Usize) (k : ℕ)
    (carried : Bool) : Result (Option (ℕ × ℕ)) := do
  let pair ← yee.ahead start len stride carried
  match pair with
  | none => ok none
  | some (lo, hi) =>
    let x ← laneIndex lo k
    let y ← laneIndex hi k
    let low ← edgeSource e n stride x
    let high ← edgeSource e n stride y
    ok (some (low, high))

theorem forward_exact (l : Slab n stride) (e : Ends) (start len : Usize) (k j : ℕ)
    (inside : k < len.val) (cell : j < n.val) (position : start.val + k = l.slot (j + 1))
    (fit : start.val + stride.val + len.val ≤ Usize.max) :
    forward e n stride start len k true =
      ok (some (l.slot (j + 1), l.slot (top e n.val j + 1))) := by
  have nz : stride ≠ 0#usize := by
    intro h
    have pos := l.positive
    rw [h] at pos
    exact (Nat.lt_irrefl 0) pos
  obtain ⟨up, hup, uv⟩ := spec_imp_exists (Usize.add_spec (x := start) (y := stride) (by omega))
  obtain ⟨lo, hlo, lv⟩ := spec_imp_exists (Usize.add_spec (x := start) (y := len) (by omega))
  obtain ⟨hi, hhi, hv⟩ := spec_imp_exists (Usize.add_spec (x := up) (y := len) (by omega))
  have a : start.val + k < lo.val := by omega
  have b : up.val + k < hi.val := by omega
  have upper : up.val + k = l.slot (j + 2) := by
    unfold Slab.slot at position ⊢
    rw [Nat.succ_mul]
    omega
  obtain ⟨low, high⟩ := l.edges e j cell
  simp [forward, yee.ahead, nz, hup, hlo, hhi, laneIndex, a, b]
  simp [position, upper, low, high]

/-- Whole quanta at padded addresses. An absent block reads as zero. -/
abbrev Blocks := Usize → Option (ℕ → ℤ)

def component (p : Pitch) (u : Blocks) (b : Usize) (s : Flux.Site) : ℤ :=
  ((u b).map (fun block => block (address p s))).getD 0

/-- The geometry needed at this face. A collapsed direction is a single
periodic cell. All other directions have a complete padded slab. -/
structure Along (p : Pitch) (s : Flux.Site) (r : Row p s) (g : Flux.Grid)
    (d : Usize) : Prop where
  cell : s d < (g d).cells.val
  collapsed : p d = 0#usize → (g d).cells.val = 1 ∧ (g d).ends = .Periodic
  active : p d ≠ 0#usize →
    address p (coord r.first) + (p d).val + r.len.val ≤ Usize.max ∧
    ∃ l : Slab (g d).cells (p d), address p s = l.slot (s d + 1)

def difference (g : Flux.Grid) (u : Blocks) (r : Row p s)
    (d b : Usize) : Result ℤ := do
  let start ← yee.entry (triple r.first) (triple p)
  let pair ← forward (g d).ends (g d).cells (p d) start r.len r.k (u b).isSome
  match pair, u b with
  | some (lo, hi), some block => ok (block hi - block lo)
  | _, _ => ok 0

theorem difference_exact (g : Flux.Grid) (u : Blocks) (r : Row p s)
    (d b : Usize) (axis : Cartesian d) (line : Along p s r g d) :
    difference g u r d b = ok (Flux.delta g d (component p u b) s) := by
  obtain ⟨start, run, base, loc⟩ := r.entry
  cases block : u b with
  | none =>
    simp [difference, run, forward, yee.ahead, Flux.delta, component, block]
  | some f =>
    by_cases flat : p d = 0#usize
    · obtain ⟨one, seam⟩ := line.collapsed flat
      have h := line.cell
      have last : s d + 1 = (g d).cells.val := by omega
      have same : Flux.step g d s = s := by
        have z : s d = 0 := by omega
        unfold Flux.step
        rw [seam, top, if_pos last]
        exact z ▸ Function.update_eq_self d s
      simp [difference, run, forward, yee.ahead, block, flat, Flux.delta, same]
    · obtain ⟨room, l, align⟩ := line.active flat
      have fits : start.val + (p d).val + r.len.val ≤ Usize.max := by rwa [base]
      have bounds := forward_exact l (g d).ends start r.len r.k (s d) r.inside line.cell
        (loc.trans align) fits
      have next : address p (Flux.step g d s) =
          l.slot (top (g d).ends (g d).cells.val (s d) + 1) := by
        have eq := shifted p s d (top (g d).ends (g d).cells.val (s d)) axis
        rw [align] at eq
        unfold Flux.step
        simp only [Slab.slot, Nat.succ_mul] at eq ⊢
        omega
      simp [difference, run, block, bounds, Flux.delta, component, align, next]

/-- Input blocks hold oriented impulses, including the sign of the time step. -/
def change (g : Flux.Grid) (u : Blocks) (r : Row p s)
    (normal : Usize) (old : ℤ) : Result ℤ := do
  let pairs ← MaxFieldEnergySource.field.grid.curl_axes normal
  let eval := fun (a : Array Usize 2#usize) =>
    difference g u r (a.val[0]'(by simp)) (a.val[1]'(by simp))
  let first ← eval (pairs.val[0]'(by simp))
  let second ← eval (pairs.val[1]'(by simp))
  ok (old + (first - second))

/-- Unstored faces stay fixed. Both tangential differences must vanish,
as at a conducting wall or for an absent polarization. -/
inductive Updated (g : Flux.Grid) (p : Pitch) (u : Blocks) (a : Usize)
    (old new : Flux.Component) (s : Flux.Site) : Prop
  | written (r : Row p s)
      (lines : ∀ d, Cartesian d → d ≠ a → Along p s r g d)
      (step : change g u r a (old s) = ok (new s))
  | omitted (fixed : new s = old s)
      (quiet : ∀ d b, Cartesian d → Cartesian b → d ≠ a → b ≠ a → d ≠ b →
        component p u b (Flux.step g d s) = component p u b s)

private theorem sides (a : Usize) (axis : Cartesian a) :
    ∃ i j, MaxFieldEnergySource.field.grid.curl_axes a = ok (Energy.axes i j) ∧
      Cartesian i ∧ i ≠ a ∧ Cartesian j ∧ j ≠ a ∧ i ≠ j := by
  obtain ⟨x, y, z⟩ := Energy.curl_axes
  rcases axis with rfl | rfl | rfl
  · exact ⟨_, _, x, by simp [Cartesian], by decide, by simp [Cartesian], by decide, by decide⟩
  · exact ⟨_, _, y, by simp [Cartesian], by decide, by simp [Cartesian], by decide, by decide⟩
  · exact ⟨_, _, z, by simp [Cartesian], by decide, by simp [Cartesian], by decide, by decide⟩

theorem Updated.refines {g : Flux.Grid} {u : Blocks} {a : Usize}
    {old new out : Flux.Component} (h : Updated g p u a old new s)
    (axis : Cartesian a) (advance : Flux.advance g (component p u) a old = ok out) :
    new s = out s := by
  obtain ⟨i, j, axes, ii, ine, jj, jne, distinct⟩ := sides a axis
  simp only [Flux.advance, axes, bind_tc_ok, Energy.axes, Array.make, ok.injEq] at advance
  subst out
  cases h with
  | written r lines step =>
    have hi := difference_exact g u r i j ii (lines i ii ine)
    have hj := difference_exact g u r j i jj (lines j jj jne)
    simp only [change, axes, bind_tc_ok, Energy.axes, Array.make, List.getElem_cons_zero,
      List.getElem_cons_succ, hi, hj, ok.injEq] at step
    exact step.symm
  | omitted fixed quiet =>
    simp [Flux.term, Flux.delta, fixed, quiet i j ii jj ine jne distinct,
      quiet j i jj ii jne ine distinct.symm]

/-- Both incident faces have the signed, exact increment from the same edge blocks. -/
def Swept (g : Flux.Grid) (p : Pitch) (u : Blocks) (a : Usize)
    (old new : Flux.Component) (s : Flux.Site) :=
  Updated g p u a old new s ∧ Updated g p u a old new (Flux.step g a s)

theorem conserved (g : Flux.Grid) (p : Pitch) (u : Blocks)
    (x y z x' y' z' : Flux.Component) (s : Flux.Site)
    (hx : Swept g p u 0#usize x x' s) (hy : Swept g p u 1#usize y y' s)
    (hz : Swept g p u 2#usize z z' s) :
    Flux.net g x' y' z' s = Flux.net g x y z s := by
  obtain ⟨a, b, c, ha, hb, hc, net⟩ := Flux.conserved g (component p u) x y z
  rw [← net]
  simp only [Flux.net, Flux.delta,
    hx.1.refines (by simp [Cartesian]) ha, hx.2.refines (by simp [Cartesian]) ha,
    hy.1.refines (by simp [Cartesian]) hb, hy.2.refines (by simp [Cartesian]) hb,
    hz.1.refines (by simp [Cartesian]) hc, hz.2.refines (by simp [Cartesian]) hc]

/-- The per-axis count difference read by max_net_flux. -/
def measured (g : Flux.Grid) (p : Pitch) (v : Blocks) (c : Pitch) (d : Usize) :
    Result ℤ :=
  if p d = 0#usize then ok 0
  else match v d with
    | none => ok 0
    | some block => do
      let j ← MaxFieldBoundarySource.field.grid.boundary.upper (g d).ends (g d).cells (c d)
      let high ← yee.entry (triple (Function.update c d j)) (triple p)
      let low ← yee.entry (triple c) (triple p)
      ok (block high.val - block low.val)

structure Cell (g : Flux.Grid) (p c : Pitch) : Prop where
  inside : ∀ d, Cartesian d → (c d).val < (g d).cells.val
  room : address p (coord c) ≤ Usize.max
  upper : ∀ d, Cartesian d → address p (Flux.step g d (coord c)) ≤ Usize.max

theorem measured_exact {g : Flux.Grid} {c : Pitch} (v : Blocks) (d : Usize)
    (axis : Cartesian d) (h : Cell g p c) :
    measured g p v c d = ok (Flux.delta g d (component p v d) (coord c)) := by
  have same (i : ℕ) (flat : p d = 0#usize) :
      address p (Function.update (coord c) d i) = address p (coord c) := by
    simpa [flat] using shifted p (coord c) d i axis
  by_cases flat : p d = 0#usize
  · simp [measured, flat, Flux.delta, component, Flux.step, same _ flat]
  obtain ⟨j, next, jv⟩ := upper_exact (g d).ends (g d).cells (c d) (h.inside d axis)
  have eq : coord (Function.update c d j) = Flux.step g d (coord c) := by
    funext i
    by_cases hi : i = d <;> simp [hi, Flux.step, coord, jv]
  obtain ⟨hi, run, hv⟩ := entry_exact (Function.update c d j) p (by rw [eq]; exact h.upper d axis)
  obtain ⟨lo, base, lv⟩ := entry_exact c p h.room
  cases block : v d <;>
    simp [measured, flat, block, next, run, base, hv, lv, eq, Flux.delta, component]

def count (g : Flux.Grid) (p : Pitch) (v : Blocks) (c : Pitch) : Result ℤ := do
  let x ← measured g p v c 0#usize
  let y ← measured g p v c 1#usize
  let z ← measured g p v c 2#usize
  ok (x + y + z)

theorem count_exact {g : Flux.Grid} {c : Pitch} (v : Blocks) (h : Cell g p c) :
    count g p v c = ok (Flux.net g (component p v 0#usize) (component p v 1#usize)
      (component p v 2#usize) (coord c)) := by
  simp only [count, measured_exact v 0#usize (by simp [Cartesian]) h,
    measured_exact v 1#usize (by simp [Cartesian]) h,
    measured_exact v 2#usize (by simp [Cartesian]) h, bind_tc_ok, Flux.net]

/-- The diagnostic reads the same outward count before and after a sweep. -/
theorem count_conserved {g : Flux.Grid} {c : Pitch} (u before after : Blocks)
    (cell : Cell g p c)
    (run : ∀ a, Cartesian a →
      Swept g p u a (component p before a) (component p after a) (coord c)) :
    count g p after c = count g p before c := by
  rw [count_exact after cell, count_exact before cell]
  exact congrArg ok (conserved g p u _ _ _ _ _ _ _ (run _ (by simp [Cartesian]))
    (run _ (by simp [Cartesian])) (run _ (by simp [Cartesian])))

end Max.Field.Yee


/-- info: 'Max.Field.Yee.entry_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Yee.entry_exact


/-- info: 'Max.Field.Yee.forward_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Yee.forward_exact


/-- info: 'Max.Field.Yee.count_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Yee.count_conserved
