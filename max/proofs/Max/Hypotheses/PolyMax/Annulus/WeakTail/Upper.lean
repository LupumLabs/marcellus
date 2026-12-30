import Max.Hypotheses.PolyMax.Annulus.WeakTail.Exterior
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Sum

/-! # Counting the whole regular sample and transferring to isolated roots -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakTail

open Finset Filter Topology Electrostatics WeakCore ComplexDegree OneSite
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M : ℝ}
  {T : Finset (Fin n)} {J : Type} [Fintype J] {x : J → Space}

private theorem interior (scale : Scale p o M) (gap : Gap q o T (base M))
    (inj : Function.Injective x) (roots : ∀ j, Equilibrium p q (x j))
    (hit : ∀ j, ¬ Outside p T (exceptional p q T o M) M (x j)) :
    Fintype.card J ≤ (active q T).card := by
  unfold Outside at hit
  push Not at hit
  choose i out good near using hit
  have h (j) := background scale gap (out j) (good j)
  have active' (j) : i j ∈ active q T :=
    mem_filter.mpr ⟨mem_compl.mpr (out j),((h j).of_root (near j) (roots j)).1⟩
  let f (j) : active q T := ⟨i j,active' j⟩
  have unique : Function.Injective f := by
    intro j k same
    have e : i j = i k := congrArg Subtype.val same
    obtain ⟨z,_,_,only⟩ := (h j).unique (mem_filter.mp (active' j)).2
    exact inj ((only _ (near j) (roots j)).trans (only _ (e.symm ▸ near k) (roots k)).symm)
  exact (Fintype.card_le_of_injective _ unique).trans_eq (Fintype.card_coe _)

/-- The additive error depends only on the number of retained sites. -/
def error (m : ℕ) := ((degree (m+10)+1) * degree (m+14)) / 2

theorem regular (scale : Scale p o M) (gap : Gap q o T (base M))
    (inj : Function.Injective x) (roots : ∀ j, Nondegenerate p q (x j)) :
    Fintype.card J ≤ (active q T).card + error T.card := by
  let E := exceptional p q T o M
  let s := univ.filter fun j => Outside p T E M (x j)
  have outer := exterior (E := E) (x := fun j : s => x j.val) scale gap
    (inj.comp Subtype.val_injective) (fun j => roots j.val)
    (fun j => (mem_filter.mp j.property).2)
  have cost : s.card ≤ error T.card := by
    rw [Fintype.card_coe] at outer
    unfold error
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_comm]
    exact outer.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (exceptional_bound scale gap)))
  have inner := interior (x := fun j : ↥sᶜ => x j.val) scale gap
    (inj.comp Subtype.val_injective) (fun j => (roots j.val).1)
    (fun j h => mem_compl.mp j.property (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [Fintype.card_coe] at inner
  exact (card_compl_add_card s).symm.le.trans (Nat.add_le_add inner cost)

/-- Moving only the marked site preserves the charge gap. One factor
of two in the geometric scale suffices for the move. -/
theorem upper (scale : Scale p o M) (gap : Gap q o T (base (2*M))) :
    (isolatedLocus p q).encard ≤ ((active q T).card + error T.card : ℕ) := by
  have fin := (isolated_equilibria_finite p q).1
  letI := fin.fintype
  have cont : Continuous (move p o) := continuous_pi fun i => continuous_move p o i
  have tend : Tendsto (move p o) (𝓝 0) (𝓝 p) := by
    simpa only [move_zero] using (cont.continuousAt (x := 0)).tendsto
  obtain ⟨δ,hd,ok⟩ := Metric.eventually_nhds_iff.mp (tend.eventually scale.near)
  obtain ⟨v,_,small,_,_,y,inj,roots⟩ := regularize_in scale.injective gap.active hd
    (D := Set.univ) (fun _ _ => univ_mem)
  have near := ok (y := v) (by simpa only [dist_zero_right] using small)
  have le := regular near gap inj (fun j => (roots j).2)
  exact Set.encard_le_coe_iff_finite_ncard_le.mpr
    ⟨fin,by simpa only [Set.fintypeCard_eq_ncard] using le⟩

end
end Max.Hypotheses.PolyMax.Annulus.WeakTail
