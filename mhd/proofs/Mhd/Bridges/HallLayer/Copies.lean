import Mhd.Bridges.HallLayer.Physical
import Mhd.Generated.HallCopies

/-! Coverage and first disagreement of the tangential word scan. -/

namespace Mhd.LayerCertificate.Primitive

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.HallCopies.copies
open Mhd.HallLayer

variable {E T : Type} {n sites : Usize} {buf : ℕ → U64}
  {fr : core.ops.function.Fn T (Usize × Usize) (core.result.Result (U64 × U64) E)}
  {read : T}

/-- Each requested pair is read from the same buffer or the poll fails. -/
def Reads (fr : core.ops.function.Fn T (Usize × Usize) (core.result.Result (U64 × U64) E))
    (read : T) (n sites : Usize) (buf : ℕ → U64) : Prop :=
  ∀ i j : Usize, i.val < sites.val → j.val < n.val →
    fr.call read (i, j) = ok (.Ok (buf i.val, buf j.val)) ∨ ∃ e, fr.call read (i, j) = ok (.Err e)

def Agree (buf : ℕ → U64) (n k : ℕ) : Prop :=
  ∀ j < k, buf j = buf (j % n)

theorem copies_spec (hn : 0 < n.val) (reads : Reads fr read n sites buf) :
    spec (copies fr n sites read) (fun out ↦ match out with
      | .Ok none => Agree buf n.val sites.val
      | .Ok (some i) => i.val < sites.val ∧ Agree buf n.val i.val ∧ buf i.val ≠ buf (i.val % n.val)
      | .Err _ => True) := by
  unfold copies copies_loop
  apply loop.spec_decr_nat (fun i ↦ sites.val - i.val) (fun i ↦ Agree buf n.val i.val)
  · intro i inv
    unfold copies_loop.body
    by_cases hi : i < sites
    · have lt : i.val < sites.val := hi
      obtain ⟨j, hj, vj⟩ := spec_imp_exists (Usize.rem_spec i hn.ne')
      simp only [if_pos hi, hj, bind_tc_ok]
      rcases reads i j lt (vj.symm ▸ Nat.mod_lt i.val hn) with h | ⟨e, h⟩
      · simp only [h, bind_tc_ok, bne_iff_ne, vj]
        change spec (if buf i.val ≠ buf (i.val % n.val)
          then ok (done (core.result.Result.Ok (some i) : core.result.Result (Option Usize) E))
          else do let k ← i + 1#usize; ok (cont k)) _
        split
        · rename_i ne
          simp only [spec_ok]
          exact ⟨lt, inv, ne⟩
        · rename_i eq
          obtain ⟨k, hk, vk⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
            (by
              have := sites.hmax
              rw [Usize.max, Usize.numBits]
              change i.val + 1 ≤ 2 ^ UScalarTy.Usize.numBits - 1
              omega))
          change k.val = i.val + 1 at vk
          simp only [hk, bind_tc_ok, spec_ok]
          refine ⟨fun x hx ↦ ?_, by omega⟩
          rcases Nat.lt_or_eq_of_le (show x ≤ i.val by omega) with hlt | rfl
          · exact inv x hlt
          · exact not_ne_iff.mp eq
      · simp [h]
    · have le : sites.val ≤ i.val := le_of_not_gt hi
      simp only [if_neg hi, spec_ok]
      exact fun j hj ↦ inv j (hj.trans_le le)
  · exact fun j hj ↦ by rw [Nat.mod_eq_of_lt hj]

theorem copies_cartesian {x ny nz : ℕ} (hx : n.val = x) (hs : sites.val = x * ny * nz)
    (pos : 0 < x) (reads : Reads fr read n sites buf)
    (run : copies fr n sites read = ok (.Ok none)) (j : Site x ny nz) :
    buf (offset j).val = buf j.1.val := by
  have h := copies_spec (hx.symm ▸ pos) reads
  rw [run, spec_ok] at h
  change Agree buf n.val sites.val at h
  rw [hx, hs] at h
  exact (h _ (offset j).isLt).trans (congrArg buf (offset_layer j))

end Mhd.LayerCertificate.Primitive
