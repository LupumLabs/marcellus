import Max.Generated.RotationPolygonSource
import Max.Heat.ResistancePatchAdmission

/-! Successful captured scans account for every vertex and rotation row. -/

namespace Max.RotationPolygonScan

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxRotationPolygonSource.rotation_polygon
open ResistancePatchAdmission (loop_sound scan_sound read_slot)

set_option autoImplicit false

def vertexAt (vertices : Slice PolygonVertex) (i : Fin vertices.length) : PolygonVertex :=
  vertices.val[i.val]'i.isLt

def rowAt (rows : Slice PolygonRotationRow) (i : Fin rows.length) : PolygonRotationRow :=
  rows.val[i.val]'i.isLt

structure CheckedVertices (vertices : Slice PolygonVertex) (words : U8) : Prop where
  checked : ∀ i : Fin vertices.length, replay.vertex_words_valid (vertexAt vertices i) words = ok true ∧
    replay.within_disk (vertexAt vertices i) = ok (some true)
  anchor : ∃ i : Fin vertices.length, replay.is_anchor (vertexAt vertices i) = ok (some true)

private theorem bind_ok {α β : Type} {op : Result α} {f : α → Result β} {out : β}
    (run : op >>= f = ok out) : ∃ a, op = ok a ∧ f a = ok out := by
  cases op <;> simp_all

private theorem next_index (i : Usize) {n : ℕ} (hi : i.val < n) (cap : n ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have fits : i.val + 1 ≤ Usize.max := by omega
  exact spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) fits)

theorem check_vertices_sound {vertices : Slice PolygonVertex} {words : U8}
    (run : replay.check_vertices vertices words = ok (.Ok ())) : CheckedVertices vertices words := by
  let valid (i : Fin vertices.length) :=
    replay.vertex_words_valid (vertexAt vertices i) words = ok true ∧
      replay.within_disk (vertexAt vertices i) = ok (some true)
  let anchor (i : Fin vertices.length) := replay.is_anchor (vertexAt vertices i) = ok (some true)
  let inv (s : Bool × Usize) :=
    (∀ i : Fin vertices.length, i.val < s.2.val → valid i) ∧
      (s.1 = true → ∃ i : Fin vertices.length, i.val < s.2.val ∧ anchor i)
  let post (out : core.result.Result Unit error.PolygonReplayError) :=
    out = .Ok () → CheckedVertices vertices words
  let body (s : Bool × Usize) := replay.check_vertices_loop.body vertices words s.1 s.2
  refine (loop_sound body inv post ?_ (false, 0#usize) ?_ (.Ok ()) ?_) rfl
  · rintro ⟨seen, i⟩ ⟨prior, found⟩ flow ran
    simp only [body, replay.check_vertices_loop.body, ge_iff_le, UScalar.le_equiv, Slice.len_val] at ran
    by_cases past : vertices.length ≤ i.val
    · cases seen <;> simp [past] at ran
      · subst flow
        intro equality
        cases equality
      · subst flow
        intro _
        obtain ⟨index, _, ha⟩ := found rfl
        exact ⟨fun k => prior k (k.isLt.trans_le past), ⟨index, ha⟩⟩
    · have hi := Nat.lt_of_not_ge past
      let index : Fin vertices.length := ⟨i.val, hi⟩
      have read : Slice.index_usize vertices i = ok (vertexAt vertices index) := read_slot _ _ hi
      rw [if_neg past, read] at ran
      simp only [bind_tc_ok] at ran
      obtain ⟨wordsOk, rwok, ran⟩ := bind_ok ran
      cases wordsOk <;> simp only [Bool.false_eq_true, if_false, if_true] at ran
      · cases ran
        intro equality
        cases equality
      · obtain ⟨disk, rdisk, ran⟩ := bind_ok ran
        cases disk with
        | none =>
          cases ran
          intro equality
          cases equality
        | some disk =>
          cases disk <;> simp only [Bool.false_eq_true, if_false, if_true] at ran
          · cases ran
            intro equality
            cases equality
          · obtain ⟨hit, rhit, ran⟩ := bind_ok ran
            cases hit with
            | none =>
              cases ran
              intro equality
              cases equality
            | some hit =>
              obtain ⟨j, rj, jval⟩ := next_index i hi vertices.length_ineq
              simp only [rj, bind_tc_ok, Result.ok.injEq] at ran
              subst flow
              change (∀ k : Fin vertices.length, k.val < j.val → valid k) ∧
                ((seen || hit) = true → ∃ k : Fin vertices.length, k.val < j.val ∧ anchor k)
              constructor
              · intro k hk
                by_cases before : k.val < i.val
                · exact prior k before
                · have eq : k = index := Fin.ext (by change k.val = i.val; omega)
                  subst k
                  exact ⟨rwok, rdisk⟩
              · intro yes
                rcases Bool.or_eq_true_iff.mp yes with old | new
                · obtain ⟨k, hk, ha⟩ := found old
                  change k.val < i.val at hk
                  exact ⟨k, by omega, ha⟩
                · exact ⟨index, by change i.val < j.val; omega, by simpa [anchor, new] using rhit⟩
  · simp [inv]
  · exact run

theorem check_rotation_sound {vertices : Slice PolygonVertex}
    {rotation : Slice PolygonRotationRow} {words : U8} {damping : Damping}
    (run : replay.check_rotation vertices rotation words damping = ok (.Ok ())) :
    ∀ (i : Usize) (hi : i.val < rotation.length),
      replay.check_row vertices i (rowAt rotation ⟨i.val, hi⟩) words damping = ok (.Ok ()) := by
  let checked (k : ℕ) := ∀ (i : Usize) (hi : i.val < rotation.length), i.val = k →
    replay.check_row vertices i (rowAt rotation ⟨i.val, hi⟩) words damping = ok (.Ok ())
  let body := replay.check_rotation_loop.body vertices rotation words damping
  have scan : loop body 0#usize = ok (.Ok ()) := run
  have each := scan_sound body 0#usize rotation.length checked (.Ok ()) ?_ ?_ scan
  · exact fun i hi => each i.val (Nat.zero_le _) hi i hi rfl
  · intro i j ran
    simp only [body, replay.check_rotation_loop.body, UScalar.lt_equiv, Slice.len_val] at ran
    by_cases hi : i.val < rotation.length
    · have read : Slice.index_usize rotation i = ok (rowAt rotation ⟨i.val, hi⟩) :=
        read_slot _ _ hi
      rw [if_pos hi, read] at ran
      simp only [bind_tc_ok] at ran
      obtain ⟨out, row, ran⟩ := bind_ok ran
      cases out with
      | Err why => cases ran
      | Ok u =>
        cases u
        obtain ⟨next, advanced, val⟩ := next_index i hi rotation.length_ineq
        simp only [advanced, bind_tc_ok, Result.ok.injEq, ControlFlow.cont.injEq] at ran
        subst j
        refine ⟨val, ?_⟩
        intro index bound same
        rw [← UScalar.eq_equiv] at same
        subst index
        exact row
    · simp [hi] at ran
  · intro i ran
    by_contra past
    have hi := Nat.lt_of_not_ge past
    have read : Slice.index_usize rotation i = ok (rowAt rotation ⟨i.val, hi⟩) :=
      read_slot _ _ hi
    simp only [body, replay.check_rotation_loop.body, UScalar.lt_equiv, Slice.len_val,
      hi, if_true, read, bind_tc_ok] at ran
    obtain ⟨out, _, ran⟩ := bind_ok ran
    cases out with
    | Err why => cases ran
    | Ok _ =>
      obtain ⟨j, advanced, _⟩ := next_index i hi rotation.length_ineq
      simp [advanced] at ran

structure VerifyScans (p : RotationResetPolygon) (w : PolygonWitness) : Prop where
  precision : w.precision = p.registration.precision
  vertex_count : 0 < w.vertices.length ∧ w.vertices.length ≤ p.limits.max_vertices.val
  row_count : w.rotation.length = w.vertices.length
  geometry : CheckedVertices w.vertices p.limits.coordinate_words
  rows : ∀ (i : Usize) (hi : i.val < w.rotation.length),
    replay.check_row w.vertices i (rowAt w.rotation ⟨i.val, hi⟩) p.limits.weight_words p.damping =
      ok (.Ok ())

theorem verify_scans {p : RotationResetPolygon} {w : PolygonWitness}
    (run : RotationResetPolygon.verify p w = ok (.Ok ())) : VerifyScans p w := by
  unfold RotationResetPolygon.verify at run
  split at run
  · cases run
  rename_i precision
  dsimp only at run
  split at run
  · cases run
  rename_i nonempty
  split at run
  · cases run
  rename_i bounded
  split at run
  · cases run
  rename_i count
  have hp : w.precision = p.registration.precision := by
    rw [UScalar.eq_equiv]
    simpa using precision
  have nz : w.vertices.length ≠ 0 := by
    intro zero
    apply nonempty
    rw [UScalar.eq_equiv]
    exact zero
  have cap : w.vertices.length ≤ p.limits.max_vertices.val := Nat.le_of_not_gt (by
    simpa only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val] using bounded)
  have same : w.rotation.length = w.vertices.length := by simpa using count
  obtain ⟨vertexVerdict, geometry, rows⟩ := bind_ok run
  cases vertexVerdict with
  | Err e => cases rows
  | Ok u =>
    cases u
    exact ⟨hp, ⟨Nat.pos_of_ne_zero nz, cap⟩, same,
      check_vertices_sound geometry, check_rotation_sound rows⟩

end Max.RotationPolygonScan
