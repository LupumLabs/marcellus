import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyExtract
import Max.Hypotheses.PolyMax.Challenge.Record.Exhaustive
import Max.Hypotheses.PolyMax.Challenge.Record.Test

/-! # Retaining a true maximum while preparing the original incidence table

This preparation takes place before any change of site count.
All previous regular starts survive. The upper bound at the unchanged
site count forces equality. In particular the total charge may now
be required to be nonzero for the exact split theorem.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyMaximum

open Electrostatics Challenge Set Filter Topology StableTip StableTable JourneyRows DeleteStart

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {R F : Type*} [Finite R] [Finite F]
  {x : R → Space} {y : R × F → Tip} {i : F → Fin n}

theorem persists (data : Prepared.Data A.1 A.2) (full : Full A.1 A.2) :
    ∀ᶠ C in 𝓝 A, Prepared.Data C.1 C.2 → Full C.1 C.2 := by
  let S := isolatedLocus A.1 A.2
  have fin : S.Finite := (isolated_equilibria_finite A.1 A.2).1
  letI := fin.fintype
  choose g init c reg using fun z : S => regular_branch (data.initial z.val z.property.1)
  have sel := eventually_injective_family c
    (by simpa only [init] using (Subtype.val_injective (p := fun z => z ∈ S)))
  filter_upwards [sel,eventually_all.mpr reg] with C inj good live
  have sub : range (fun z => g z C) ⊆ isolatedLocus C.1 C.2 :=
    le_isolated _ (range_subset_iff.mpr fun z => mem_nondegenerate_iff.mpr (good z))
  have low : (maxCount n : ℕ∞) ≤ (isolatedLocus C.1 C.2).encard := by
    rw [← show S.ncard = maxCount n from full,fin.cast_ncard_eq]
    exact inj.encard_range.trans (encard_mono sub)
  have eq := le_antisymm (isolated_le_maxCount live.inj live.active) low
  rwa [← (isolated_equilibria_finite C.1 C.2).1.cast_ncard_eq,ENat.coe_inj] at eq

theorem prepare (h : Table A x (column i) y link) (a : Distinct A.1 x y)
    (hn : 4 ≤ n) (data : Prepared.Data A.1 A.2) (full : Full A.1 A.2) :
    ∃ (C : P n) (u : R → Space) (v : R × F → Tip),
      Table C u (column i) v link ∧ Distinct C.1 u v ∧ Prepared.Data C.1 C.2 ∧
      Full C.1 C.2 ∧ (∑ l, C.2 l) ≠ 0 := by
  have used : ∀ e : R × F, ∃ r, link r e := fun e => ⟨e.1,rfl⟩
  have near := StableTable.dense h used hn (test := fun C u v => Distinct C.1 u v)
    (JourneyRows.stable (A := A) a)
  obtain ⟨C,⟨dat,_,ch,u,v,table,dist⟩,keep⟩ := (near.and_eventually
    (persists (A := A) data full)).exists
  have ok : Chamber.Good (Height.parameters C.1 (Physical.change C.2 ∅)) :=
    ch (Physical.mask ∅)
  rw [Physical.start] at ok
  exact ⟨C,u,v,table,dist,dat,keep dat,ok.mass⟩

theorem count (data : Prepared.Data A.1 A.2) (full : Full A.1 A.2) :
    {x | Equilibrium A.1 A.2 x}.ncard = maxCount n := by
  have eq : {x | Equilibrium A.1 A.2 x} = isolatedLocus A.1 A.2 :=
    Subset.antisymm (le_isolated _ fun x hx => mem_nondegenerate_iff.mpr (data.initial x hx))
      fun _ hx => hx.1
  rwa [eq]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyMaximum
