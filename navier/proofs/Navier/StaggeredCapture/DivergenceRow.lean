import Navier.StaggeredCapture.GradientRow

/-! Both loops of the cell divergence, with separate face slices per axis. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open ControlFlow

namespace DivergenceRow

variable {T : Type} {d : Usize}

/-- Left fold with a distinguished initial value, even for a negative zero first term. -/
def partialSum (add : T → T → T) (zero : T) (term : ℕ → T) : ℕ → T
  | 0 => zero
  | n+1 => add (partialSum add zero term n) (term n)

def plus (add : T → T → T) : core.ops.arith.Add T T T := ⟨fun x y => ok (add x y)⟩

abbrev Rows (T : Type) (d : Usize) := Std.Array (Slice T) d

/-- The adapter for the two reads in the face closure. -/
def read (lo hi : Rows T d) (p : Usize × Usize) : Result (T × T) := do
  let l ← Std.Array.index_usize lo p.1
  let low ← Slice.index_usize l p.2
  let h ← Std.Array.index_usize hi p.1
  let high ← Slice.index_usize h p.2
  ok (low, high)

def access (T : Type) := BuiltinFn (Usize × Usize) (T × T)

local instance : Inhabited (Slice T) := ⟨⟨[], Nat.zero_le _⟩⟩

variable [Inhabited T]

theorem index (v : Std.Array T d) (a : Usize) (ha : a.val < d.val) :
    Std.Array.index_usize v a = ok v.val[a.val]! := by
  have inRange : a.val < v.val.length := by rwa [v.property]
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists (Std.Array.index_usize_spec v a inRange)
  rwa [getElem!_pos v.val a.val inRange]

def covers (rows : Rows T d) (n : ℕ) : Prop :=
  ∀ a < d.val, n ≤ rows.val[a]!.val.length

def face (rows : Rows T d) (x a : ℕ) := rows.val[a]!.val[x]!

variable (add sub mul : T → T → T) (zero : T)
  (g : Std.Array T d) (lo hi : Rows T d)

def term (x a : ℕ) := mul g.val[a]! (sub (face hi x a) (face lo x a))

omit [Inhabited T] in
/-- Both divergence and diffusion start from positive zero and add
one directional term at a time, in array order. -/
theorem accumulate (n : Usize) (f : ℕ → T)
    (body : RowUpdate.Iter → T → Result (ControlFlow (RowUpdate.Iter × T) T))
    (step : ∀ (it next : RowUpdate.Iter) (sum : T),
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some it.start, next) →
      it.start.val < n.val → body it sum = ok (cont (next, add sum (f it.start.val))))
    (stop : ∀ (it next : RowUpdate.Iter) (sum : T),
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, next) →
      body it sum = ok (done sum)) :
    loop (fun (it, sum) => body it sum) (⟨0#usize, n⟩, zero)
      ⦃ y => y = partialSum add zero f n.val ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun state : RowUpdate.Iter × T => n.val - state.1.start.val)
    (inv := fun state => state.1.end = n ∧ state.1.start.val ≤ n.val ∧
      state.2 = partialSum add zero f state.1.start.val)
  · rintro ⟨it, sum⟩ ⟨last, pos, acc⟩
    dsimp only at last pos acc ⊢
    by_cases live : it.start.val < it.end.val
    · obtain ⟨⟨_, next⟩, call, rfl, start, finish⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec it live)
      have ha : it.start.val < n.val := by rwa [last] at live
      rw [step it next sum call ha, spec_ok]
      dsimp only
      exact ⟨⟨finish.trans last, by omega, by rw [start, acc]; rfl⟩, by omega⟩
    · obtain ⟨⟨_, next⟩, call, rfl, _⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
      rw [stop it next sum call, spec_ok]
      rwa [show n.val = it.start.val by rw [last] at live; omega]
  · exact ⟨rfl, Nat.zero_le _, rfl⟩

theorem read_pair (a x : Usize) (ha : a.val < d.val)
    (left : covers lo (x.val + 1)) (right : covers hi (x.val + 1)) :
    read lo hi (a, x) = ok (face lo x.val a.val, face hi x.val a.val) := by
  simp only [read, index lo _ ha, index hi _ ha, bind_tc_ok, face,
    RowUpdate.read _ x (left _ ha), RowUpdate.read _ x (right _ ha)]

private theorem axes (x : Usize) (left : covers lo (x.val + 1)) (right : covers hi (x.val + 1)) :
    stencil.divergence_row_loop0_loop0 (plus add) (GradientRow.minus sub)
      (GradientRow.times mul) (access T) ⟨0#usize, d⟩ g (read lo hi) x zero
        ⦃ y => y = partialSum add zero (term sub mul g lo hi x.val) d.val ⦄ := by
  unfold stencil.divergence_row_loop0_loop0
  apply accumulate add zero
  · intro it next sum call ha
    simp! only [stencil.divergence_row_loop0_loop0.body, call, bind_tc_ok, access,
      BuiltinFn, read_pair lo hi _ x ha left right, index g _ ha,
      stencil.difference, GradientRow.minus, GradientRow.times, plus, term]
  · intro it next sum call
    simp! only [stencil.divergence_row_loop0_loop0.body, call, bind_tc_ok]

def lane (x : ℕ) := partialSum add zero (term sub mul g lo hi x) d.val

/-- The output is write-only. No hypothesis about prior or unwritten values is needed. -/
theorem map (copy : core.marker.Copy T) (byte : core.convert.From T U8)
    (init : byte.«from» 0#u8 = ok zero) (out : Slice T)
    (left : covers lo out.val.length) (right : covers hi out.val.length) :
    stencil.divergence_row copy byte (plus add) (GradientRow.minus sub)
      (GradientRow.times mul) (access T) out g (read lo hi) ⦃ y =>
        y.val.length = out.val.length ∧ ∀ i < out.val.length,
          y.val[i]! = lane add sub mul zero g lo hi i ⦄ := by
  unfold stencil.divergence_row stencil.divergence_row_loop0
  refine RowUpdate.indexed _ (fun x _ => lane add sub mul zero g lo hi x) out ?_ ?_
  · intro it next row call base inside
    obtain ⟨_, sum, rfl⟩ := spec_imp_exists (axes add sub mul zero g lo hi it.start
      (fun a ha => le_trans base (left a ha)) (fun a ha => le_trans base (right a ha)))
    let v := lane add sub mul zero g lo hi it.start.val
    obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec row it.start v inside)
    unfold v lane at write
    simp! only [stencil.divergence_row_loop0.body, call, bind_tc_ok, init, sum, write, lane]
  · intro it next row call
    simp! only [stencil.divergence_row_loop0.body, call, bind_tc_ok]

end DivergenceRow

/-- info: 'Navier.StaggeredCapture.DivergenceRow.accumulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DivergenceRow.accumulate

/-- info: 'Navier.StaggeredCapture.DivergenceRow.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DivergenceRow.map

end
end Navier.StaggeredCapture
