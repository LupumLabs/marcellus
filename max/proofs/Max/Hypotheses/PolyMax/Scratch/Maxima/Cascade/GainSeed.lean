import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainPencil

/-! # A nonzero test with three force slots

The test array certifies polynomial nonvanishing. Several weights
are zero here, so this endpoint is used only in parameter space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSeed

open Electrostatics GainData GainPencil
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def e (i : Fin 3) : Space := EuclideanSpace.single i 1

theorem seed {n : ℕ} (hn : 3 ≤ n) :
    ∃ (a : Fin n → ℝ) (v : Fin n → Space), ∑ i, v i = 0 ∧ test (action a v) ≠ 0 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have ik : i ≠ k := by simp [i,k]
  have jk : j ≠ k := by simp [j,k]
  let a : Fin n → ℝ := Pi.single i (1:ℝ) - Pi.single j 1
  let v : Fin n → Space := Pi.single i (e 0) + Pi.single j (e 1) - Pi.single k (e 0 + e 1)
  refine ⟨a,v,?_,?_⟩
  · simp [v,Finset.sum_sub_distrib,Finset.sum_add_distrib,Pi.single_apply]
  have calcL (z : Space) :
      action a v z = (3 * z 1) • e 1 - (3 * z 0) • e 0 := by
    unfold action
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n))) (by
      intro t _ h
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      simp [wt,a,h.1,h.2])]
    rw [Finset.sum_pair ij]
    simp [wt,a,v,ij,ij.symm,ik,jk,e,EuclideanSpace.inner_single_left]
    module
  unfold test
  dsimp only
  simp only [calcL]
  norm_num [probe,e,show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSeed
