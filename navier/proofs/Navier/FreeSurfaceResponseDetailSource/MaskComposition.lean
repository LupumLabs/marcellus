import Navier.FreeSurfaceResponseDetailSource.WordPartition

/-! Immediate transfers retain only surviving original words. These are copy
identities, not physical energy or polynomial-derivative estimates. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetailSource.MaskComposition

set_option autoImplicit false
set_option warningAsError true

open ArrayFacts WordPartition

theorem composed_retained (source : Words) (original surviving current target : Usize)
    (index : Fin 8) :
    entry (retained (retained source original surviving) current target) index =
      if index.val < original.val ∧ index.val < surviving.val ∧
        index.val < current.val ∧ index.val < target.val then entry source index else 0#u64 := by
  simp only [retained_entry]
  split_ifs <;> simp_all

theorem composed_discarded (source : Words) (original surviving current target : Usize)
    (index : Fin 8) :
    entry (discarded (retained source original surviving) current target) index =
      if index.val < original.val ∧ index.val < surviving.val ∧
        target.val ≤ index.val ∧ index.val < current.val then entry source index else 0#u64 := by
  simp only [discarded_entry, retained_entry]
  split_ifs <;> simp_all

theorem identity_discards_zero (source : Words) (count : Usize) :
    discarded source count count = Array.repeat 8#usize 0#u64 := by
  apply array_ext
  intro index
  simp only [discarded_entry, entry_repeat]
  rw [if_neg (by omega)]

theorem refine_after_coarsen (source : Words) (original coarse fine : Usize)
    (refinement : coarse.val ≤ fine.val) :
    retained (retained source original coarse) coarse fine = retained source original coarse := by
  apply array_ext
  intro index
  by_cases survives : index.val < coarse.val
  · have fine_active : index.val < fine.val := lt_of_lt_of_le survives refinement
    simp only [retained_entry, survives, fine_active, and_self, if_true]
  · simp only [retained_entry, survives, and_false, false_and, if_false]

theorem missing_tail_not_discarded_again (source : Words) (original surviving current target : Usize)
    (index : Fin 8) (missing : surviving.val ≤ index.val) :
    entry (discarded (retained source original surviving) current target) index = 0#u64 := by
  rw [composed_discarded, if_neg (by omega)]

end Navier.FreeSurfaceResponseDetailSource.MaskComposition
