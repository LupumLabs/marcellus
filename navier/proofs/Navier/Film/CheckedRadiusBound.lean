import Navier.Film.RadiusTail

/-! A bound on accepted radius runs of the captured checked-volume scan. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film.Coalescence
open Navier.SourceProofs.Film.Contact
open Navier.SourceProofs.Film.RadiusTail

namespace Navier.SourceProofs.Film.CheckedRadiusBound

/-- The Boolean label of a captured coalescence query. -/
def accepts {N : Usize} (input : Drops N) (radius : U16) (allowance arrivals moves : U32) : Bool :=
  match film.coalescence.evaluate input radius allowance arrivals moves with
  | ok (.Ok _) => true
  | _ => false

theorem accepts_eq_true_iff {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) :
    accepts input radius allowance arrivals moves = true ↔
      ∃ value : Value N, film.coalescence.evaluate input radius allowance arrivals moves = ok (.Ok value) := by
  cases actual : film.coalescence.evaluate input radius allowance arrivals moves with
  | ok outcome => cases outcome <;> simp [accepts, actual]
  | fail _ => simp [accepts, actual]
  | div => simp [accepts, actual]

theorem accepts_eq_false_iff {N : Usize} (input : Drops N) (radius : U16)
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64) :
    accepts input radius allowance arrivals moves = false ↔
      ∃ refusal, film.coalescence.evaluate input radius allowance arrivals moves = ok (.Err refusal) := by
  obtain ⟨outcome, actual, _⟩ := evaluate_spec input radius allowance arrivals moves bounded
  cases outcome <;> simp [accepts, actual]

/-- Each touching pair of occupied original slots occurs once, in increasing index order. -/
noncomputable def edges {N : Usize} (input : Drops N) (radius : U16) :
    Finset (Fin N.val × Fin N.val) := by
  classical
  exact Finset.univ.filter fun e => Edge input radius e.1 e.2

@[simp] theorem mem_edges {N : Usize} {input : Drops N} {radius : U16} {e : Fin N.val × Fin N.val} :
    e ∈ edges input radius ↔ Edge input radius e.1 e.2 := by
  classical
  simp [edges]

theorem edges_mono {N : Usize} {input : Drops N} {radius later : U16}
    (order : radius.val ≤ later.val) : edges input radius ⊆ edges input later :=
  fun _ hit => mem_edges.mpr ((mem_edges.mp hit).mono order)

private theorem originalAgreement_of_edges_eq {N : Usize} {input : Drops N} {radius other : U16}
    (same : edges input radius = edges input other) : RadiusReplay.OriginalAgreement input radius other := by
  intro i j ij bounded a b ha hb
  let e : Fin N.val × Fin N.val := (⟨i, ij.trans bounded⟩, ⟨j, bounded⟩)
  have contact (r : U16) : e ∈ edges input r ↔ touches a b r := by
    rw [mem_edges]
    change (i < j ∧ ∃ c d, slot input i = some c ∧ slot input j = some d ∧ touches c d r) ↔ _
    simp [ij, ha, hb]
  rw [← contact radius, ← contact other, same]

/-- An ordered change of label requires a fresh original edge. -/
theorem edges_ssubset_of_accepts_ne {N : Usize} (input : Drops N) {radius later : U16}
    (allowance arrivals moves : U32) (bounded : N.val ≤ 64) (order : radius.val ≤ later.val)
    (changes : accepts input radius allowance arrivals moves ≠ accepts input later allowance arrivals moves) :
    edges input radius ⊂ edges input later := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨edges_mono order, ?_⟩
  intro same
  have replay := RadiusReplay.evaluate_eq_of_originals input radius later allowance arrivals moves bounded
    (originalAgreement_of_edges_eq same)
  exact changes (by unfold accepts; rw [replay])

private theorem edge_card_le_of_accepts {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} (bounded : N.val ≤ 64)
    (accepted : accepts input radius allowance arrivals moves = true) :
    (edges input radius).card ≤ allowance.val.choose 2 + 5 * allowance.val := by
  obtain ⟨value, actual⟩ := (accepts_eq_true_iff input radius allowance arrivals moves).mp accepted
  have success := evaluate_returns input radius allowance arrivals moves bounded (.Ok value) actual
  have count := edge_card_le_cover (edges input radius) (fun _ hit => mem_edges.mp hit)
    (fun _ _ edge => successful_cover success edge)
  have deleted_le := successful_deleted_le success
  exact count.trans (Nat.add_le_add (Nat.choose_mono 2 deleted_le) (Nat.mul_le_mul_left 5 deleted_le))

/-- Count accepted samples with a strictly intervening rejected query between each successive pair.
This bounds the number of accepted runs over the whole `U16` domain or any subinterval. -/
theorem accepted_runs_le {N : Usize} (input : Drops N) (allowance arrivals moves : U32)
    (bounded : N.val ≤ 64) {count : Nat} (sample : Fin count → U16)
    (accepted : ∀ i, accepts input (sample i) allowance arrivals moves = true)
    (separators : ∀ i j : Fin count, j.val = i.val + 1 → ∃ r : U16,
      (sample i).val < r.val ∧ r.val < (sample j).val ∧ accepts input r allowance arrivals moves = false) :
    count ≤ 1 + (allowance.val.choose 2 + 5 * allowance.val) / 2 := by
  cases count with
  | zero => exact Nat.zero_le _
  | succ n =>
    have charged (i : Fin (n + 1)) : 2 * i.val ≤ (edges input (sample i)).card := by
      induction i using Fin.induction with
      | zero => simp
      | succ i prior =>
        obtain ⟨r, before, after, rejected⟩ := separators i.castSucc i.succ rfl
        have departure := Finset.card_lt_card
          (edges_ssubset_of_accepts_ne input (radius := sample i.castSucc) (later := r)
            allowance arrivals moves bounded before.le (by simp [accepted i.castSucc, rejected]))
        have reentry := Finset.card_lt_card
          (edges_ssubset_of_accepts_ne input (radius := r) (later := sample i.succ)
            allowance arrivals moves bounded after.le (by simp [rejected, accepted i.succ]))
        simp only [Fin.val_castSucc] at prior
        simp only [Fin.val_succ]
        omega
    have lower := charged (Fin.last n)
    have upper := edge_card_le_of_accepts bounded (accepted (Fin.last n))
    simp only [Fin.val_last] at lower
    omega

/-- At allowance two, at most six accepted runs can be sampled. -/
theorem accepted_runs_le_six {N : Usize} (input : Drops N) (arrivals moves : U32)
    (bounded : N.val ≤ 64) {count : Nat} (sample : Fin count → U16)
    (accepted : ∀ i, accepts input (sample i) 2#u32 arrivals moves = true)
    (separators : ∀ i j : Fin count, j.val = i.val + 1 → ∃ r : U16,
      (sample i).val < r.val ∧ r.val < (sample j).val ∧ accepts input r 2#u32 arrivals moves = false) :
    count ≤ 6 :=
  (accepted_runs_le input 2#u32 arrivals moves bounded sample accepted separators).trans (by decide)

end Navier.SourceProofs.Film.CheckedRadiusBound

/-- info: 'Navier.SourceProofs.Film.CheckedRadiusBound.accepted_runs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedRadiusBound.accepted_runs_le

/-- info: 'Navier.SourceProofs.Film.CheckedRadiusBound.accepted_runs_le_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedRadiusBound.accepted_runs_le_six
