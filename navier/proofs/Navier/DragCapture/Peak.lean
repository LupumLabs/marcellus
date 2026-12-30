import Navier.DragCapture.Diagnostics
import Navier.PeakCapture.Maximum
import Navier.ExactRoundCapture.Binary

/-! Maximum absolute pull from the captured sparse loop. A nonfinite result
survives all subsequent visits and requests the slow path. -/

namespace Navier.DragCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierDragCapture kernel
open Navier.ExactRoundCapture (Op raw)
open Navier.PeakCapture (Largest Capped bits)
open Navier.SourceProofs.Word (exponent)
open Navier.SourceProofs.Arithmetic.FiniteDecoding (unsigned unsigned_value)

set_option autoImplicit false
noncomputable section

def sub : core.ops.arith.Sub U64 U64 U64 := ⟨fun a b => ok (Op.sub.word a b)⟩

def mul : core.ops.arith.Mul U64 U64 U64 := ⟨fun a b => ok (Op.mul.word a b)⟩

def pull (field : Slice U64) (f : Face) :=
  Op.mul.word f.rate (Op.sub.word f.velocity (speed field f))

def raise (field : Slice U64) (p : U64) (f : Face) :=
  core.cmp.impls.OrdU64.max p (unsigned (pull field f))

theorem best (field : Slice U64) (xs : List Face) :
    Largest (xs.map (pull field)) (xs.foldl (raise field) 0#u64).val := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨fun _ h => by simp at h, Or.inl rfl⟩
  | append_singleton xs x ih =>
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, raise, core.cmp.impls.OrdU64.max_val, unsigned_value]
    exact ih.append _

def peak (xs : Slice Face) (field : Slice U64) := highest_drag cp sub mul bits xs field ok

theorem peak_spec {xs : Slice Face} {field : Slice U64} (h : inside xs field) :
    peak xs field ⦃ y => Capped (xs.val.map (pull field)) y ⦄ := by
  have walk : highest_drag_loop sub mul bits ⟨xs, 0⟩ field ok 0#u64 ⦃ y =>
      y = xs.val.foldl (raise field) 0#u64 ⦄ := by
    unfold highest_drag_loop
    apply scan xs _ _ (highest_drag_loop.body sub mul bits field ok)
    · intro i hi acc
      have call := read_speed h hi
      have live : i < xs.len.val := hi
      simp! only [highest_drag_loop.body, core.slice.iter.IteratorSliceIter.next,
        dif_pos live, bits, BuiltinFn, bind_tc_ok, lift, core.cmp.max, core.cmp.OrdU64,
        liftFun2, sub, mul]
      erw [call]
      rfl
    · intro i stop acc
      have done : ¬i < xs.len.val := not_lt.mpr stop
      simp! only [highest_drag_loop.body, core.slice.iter.IteratorSliceIter.next,
        dif_neg done, bind_tc_ok]
  obtain ⟨p, call, rfl⟩ := spec_imp_exists walk
  obtain ⟨_, stop, rfl⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_U64.spec (xs.val.foldl (raise field) 0#u64) 9218868437227405312#u64)
  simp only [peak, highest_drag, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, call, stop, spec_ok]
  exact ⟨_, best field xs.val, core.cmp.impls.OrdU64.min_val _ _⟩

theorem nonfinite_peak {xs : Slice Face} {field : Slice U64} (h : inside xs field)
    {f : Face} (mem : f ∈ xs.val) (bad : ¬exponent (pull field f) < 2047) :
    peak xs field = ok 9218868437227405312#u64 := by
  obtain ⟨_, call, spec⟩ := spec_imp_exists (peak_spec h)
  rwa [spec.nonfinite (List.mem_map_of_mem mem) bad] at call

end
end Navier.DragCapture
