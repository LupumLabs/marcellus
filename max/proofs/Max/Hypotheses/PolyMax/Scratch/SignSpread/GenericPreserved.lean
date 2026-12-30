import Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericDense

/-! # General position and simple reversals with all signed counts fixed

The reference signing selects the strength vector on which to impose
the reversal tests. Changing every perturbed strength back by the same
sign mask preserves the indexing of the entire original count table.
The perturbation can be arbitrarily small in all sites and strengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericPreserved

open Challenge Chamber Height Cube Physical Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem nearby (hn : 4 ≤ n) (good : AllGood (parameters p q)) (s : Vertex n) :
    ∃ᶠ A : Path.P n in 𝓝 (p,q), AllGood (parameters A.1 A.2) ∧
      count A.1 A.2 = count p q ∧ GeneralPosition A.1 ∧ Prepared.Data A.1 (change A.2 s) := by
  let f (A : Path.P n) := (A.1,change A.2 s)
  have c : Continuous f := by
    apply continuous_fst.prodMk
    exact continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp continuous_snd)
  have near : Tendsto f (𝓝 (p,change q s)) (𝓝 (p,q)) := by
    simpa only [f,ChamberShift.twice] using c.tendsto (p,change q s)
  apply near.frequently
  refine ((GenericDense.nearby hn (p,change q s)).and_eventually
    (ChamberShift.preserved good s)).mono ?_
  rintro A ⟨⟨data,pos⟩,all,same⟩
  exact ⟨all,same,pos,by simpa only [f,ChamberShift.twice] using data⟩

theorem prepare (hn : 4 ≤ n) (good : AllGood (parameters p q)) (s : Vertex n) :
    ∃ (r : Fin n → Space) (w : Fin n → ℝ), AllGood (parameters r w) ∧
      count r w = count p q ∧ GeneralPosition r ∧ Prepared.Data r (change w s) := by
  obtain ⟨A,h⟩ := (nearby hn good s).exists
  exact ⟨A.1,A.2,h⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericPreserved
