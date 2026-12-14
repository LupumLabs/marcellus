import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A carried prefix refers to the same full physical histories and fixed guard across a
representation change. The designated history is a type index of both families. -/

namespace Navier.Endpoint.JointGuard

open Set
open scoped NNReal

structure ReferenceFamily (History : Type*) (reference : History) where
  members : Set History
  reference_mem : reference ∈ members

inductive PrefixEnd
  | openCut
  | closedCut

def PrefixEnd.times (origin cut : ℝ) : PrefixEnd → Set ℝ
  | .openCut => Ico origin cut
  | .closedCut => Icc origin cut

def AbsencePrefix {History Label : Type*} {reference : History}
    (guard : History → ℝ → Label → ℝ) (family : ReferenceFamily History reference)
    (origin cut : ℝ) (ending : PrefixEnd) : Prop :=
  ∀ history ∈ family.members, ∀ t ∈ ending.times origin cut, ∀ label, guard history t label < 0

variable {History Label : Type*} {reference : History} {guard : History → ℝ → Label → ℝ}
variable {previous next : ReferenceFamily History reference} {origin cut : ℝ} {ending : PrefixEnd}

theorem AbsencePrefix.restrict (earlier : AbsencePrefix guard previous origin cut ending)
    (included : next.members ⊆ previous.members) : AbsencePrefix guard next origin cut ending :=
  fun history accepted => earlier history (included accepted)

theorem AbsencePrefix.reference_clear (earlier : AbsencePrefix guard previous origin cut ending)
    {t : ℝ} (ht : t ∈ ending.times origin cut) (label : Label) : guard reference t label < 0 :=
  earlier reference previous.reference_mem t ht label

/-- An accepted local closed window includes its left endpoint. This proves absence at
the join even when the prior prefix was open there. -/
theorem AbsencePrefix.append_closed (earlier : AbsencePrefix guard previous origin cut ending)
    (included : next.members ⊆ previous.members) {duration : ℝ≥0}
    (window : ∀ history ∈ next.members, ∀ offset ∈ Icc 0 (duration : ℝ), ∀ label,
      guard history (cut + offset) label < 0) :
    AbsencePrefix guard next origin (cut + duration) .closedCut := by
  intro history accepted t ht label
  change t ∈ Icc origin (cut + duration) at ht
  rcases lt_or_ge t cut with before | atOrAfter
  · have within : t ∈ ending.times origin cut := by
      cases ending
      · exact ⟨ht.1, before⟩
      · exact ⟨ht.1, before.le⟩
    exact earlier history (included accepted) t within label
  · have hoffset : t - cut ∈ Icc 0 (duration : ℝ) :=
      ⟨sub_nonneg.mpr atOrAfter, sub_le_iff_le_add.mpr (ht.2.trans_eq (add_comm cut (duration : ℝ)))⟩
    have h := window history accepted (t - cut) hoffset label
    rwa [show cut + (t - cut) = t by ring] at h

namespace HistoryControls

private noncomputable def grazing (_ : Unit) (t : ℝ) (_ : Unit) : ℝ := -(t - 1 / 2) ^ 2

private def oneHistory : ReferenceFamily Unit () := ⟨univ, mem_univ _⟩

/-- An exact touch at the stored cut satisfies the open prefix and fails the closed prefix. -/
theorem grazing_at_join :
    AbsencePrefix grazing oneHistory 0 (1 / 2) .openCut ∧
      ¬ AbsencePrefix grazing oneHistory 0 (1 / 2) .closedCut := by
  constructor
  · intro _ _ t ht _
    change t ∈ Ico (0 : ℝ) (1 / 2) at ht
    have hne : t - 1 / 2 ≠ 0 := (sub_neg.mpr ht.2).ne
    exact neg_neg_of_pos (sq_pos_of_ne_zero hne)
  · intro h
    have bad := h () (mem_univ ()) (1 / 2) (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num) ()
    norm_num [grazing] at bad

end HistoryControls

end Navier.Endpoint.JointGuard
