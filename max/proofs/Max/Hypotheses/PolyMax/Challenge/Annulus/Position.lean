import Max.Hypotheses.PolyMax.Challenge.Position
import Max.Hypotheses.PolyMax.Annulus.Distance.Margin

/-! # From tetrahedral general position to independence of the lifted columns -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

namespace GeneralPosition

variable {n : ℕ} {p : Fin n → Space}

private theorem independent (gp : GeneralPosition p) (e : Fin 4 ↪ Fin n) :
    LinearIndependent ℂ (fun i : Option (Fin 4) => column p (i.map e)) := by
  let v := fun i => coords (p (e i))
  have det : (Complex.ofRealHom.mapMatrix (edges p e)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff Complex.ofRealHom Complex.ofReal_injective).mpr (gp e)
  have li : LinearIndependent ℂ (fun i : Fin 3 => v i.succ - v 0) := by
    have eq : (fun i : Fin 3 => v i.succ - v 0) =
        (fun i => Complex.ofRealHom.mapMatrix (edges p e) i) := by
      ext i j; simp [edges,v,coords]
    rw [eq]
    exact Matrix.linearIndependent_rows_of_det_ne_zero det
  rw [Fintype.linearIndependent_iff]
  intro c rel
  rw [Fintype.sum_option,Fin.sum_univ_succ] at rel
  have scalar : c (some 0) + ∑ i : Fin 3, c (some i.succ) = 0 := by
    simpa [column,lift,Prod.fst_sum] using congrArg Prod.fst rel
  have vector : c (some 0) • v 0 + ∑ i : Fin 3, c (some i.succ) • v i.succ = 0 := by
    simpa [column,lift,v,Prod.fst_sum,Prod.snd_sum] using congrArg (fun u => u.2.1) rel
  have zero (i : Fin 3) : c (some i.succ) = 0 := by
    apply Fintype.linearIndependent_iff.mp li (fun j => c (some j.succ)) _ i
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    rw [eq_neg_of_add_eq_zero_right scalar,neg_smul,sub_neg_eq_add,add_comm]
    exact vector
  have all (i : Fin 4) : c (some i) = 0 := by
    cases i using Fin.cases with
    | zero => simpa [zero] using scalar
    | succ j => exact zero j
  rintro (_|i)
  · simpa [all,column] using congrArg (fun u => u.2.2) rel
  exact all i

/-- For at least four sites, every set of at most four lifted labels
is contained in an independent tetrahedron together with infinity. -/
theorem lifted (gp : GeneralPosition p) (hn : 4 ≤ n)
    (s : Finset (Option (Fin n))) (hs : s.card ≤ 4) :
    LinearIndependent ℂ (fun i : s => column p i) := by
  obtain ⟨t,sub,card⟩ := Finset.exists_superset_card_eq
    ((Finset.card_eraseNone_le s).trans hs) (by simpa)
  let e := (Finset.equivFinOfCardEq card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have cover (i : Option (Fin n)) (hi : i ∈ s) : ∃ j : Option (Fin 4), j.map e = i := by
    cases i with
    | none => exact ⟨none,rfl⟩
    | some i =>
      let x : t := ⟨i,sub (Finset.mem_eraseNone.mpr hi)⟩
      exact ⟨some (Finset.equivFinOfCardEq card x),
        congrArg some (congrArg Subtype.val ((Finset.equivFinOfCardEq card).symm_apply_apply x))⟩
  choose g hg using fun i : s => cover i i.property
  have inj : Function.Injective g := by
    intro i j h
    apply Subtype.ext
    rw [← hg i,← hg j,h]
  simpa only [Function.comp_def,hg] using (gp.independent e).comp g inj

end GeneralPosition

end
end Max.Hypotheses.PolyMax.Challenge
