import Max.Hypotheses.PolyMax.Witness.Stability
import Max.Hypotheses.PolyMax.Witness.Diagonal

/-! # Exact boxes around a finite family of regular equilibria -/

namespace Max.Hypotheses.PolyMax.Witness

open Electrostatics Lift Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Space} {q : ι → ℝ}

private theorem small_box {x : Space} (reg : Nondegenerate p q x) :
    ∃ L : Coord ι → Coord ι → ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Passes (fun i j => p i j) q ⟨encode p x,r,L⟩ := by
  let z := encode p x
  let s := fun i j => p i j
  let T := LinearEquiv.ofBijective
    (fderiv ℝ (system s q) z).toLinearMap (encode_regular reg)
  let L := LinearMap.toMatrix' T.symm.toLinearMap
  have inv (v : Coord ι → ℝ) : defect s q L z z z v = 0 := by
    rw [defect, polar_diagonal]
    have e : applyRows L (fderiv ℝ (system s q) z v) = v :=
      (LinearMap.toMatrix'_mulVec T.symm.toLinearMap (T v)).trans (T.symm_apply_apply v)
    rw [e, sub_self]
  have lim : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have deriv := eventually_defect (p := s) (q := q) (tendsto_const_nhds (x := z)) lim
    (tendsto_const_nhds (x := (L : Coord ι → Coord ι → ℝ))) (by
      intro a b c d i
      have eq (k) : probe z 0 k = z := by simp [probe]
      simp only [eq, inv]
      norm_num)
  have aux : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < z (.inr i) :=
    eventually_all.mpr fun i => lim.eventually (gt_mem_nhds (encode_pos reg.1.1 i))
  refine ⟨L,?_⟩
  filter_upwards [self_mem_nhdsWithin,aux,deriv] with r hr haux hd
  refine ⟨hr,haux,fun i => ?_,hd⟩
  simp [encode_root reg.1, applyRows, show 0 < r from hr]

private theorem separated {σ : Type*} {x y : σ → ℝ} (ne : x ≠ y)
    (L M : σ → σ → ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Apart (Box.mk x r L) (Box.mk y r M) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr hi)
  have lim : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [(lim.add lim).eventually (gt_mem_nhds (by
    simpa using pos : (0:ℝ) + 0 < |x i - y i|))] with r hr using ⟨i,hr⟩

theorem real_boxes [Finite J] {x : J → Space} (inj : Function.Injective x)
    (reg : ∀ j, Nondegenerate p q (x j)) :
    ∃ boxes : J → Box (Coord ι) ℝ,
      (∀ j, Passes (fun i k => p i k) q (boxes j)) ∧
      Pairwise fun j k => Apart (boxes j) (boxes k) := by
  choose L hL using fun j => small_box (reg j)
  let B (r : ℝ) (j : J) : Box (Coord ι) ℝ := ⟨encode p (x j),r,L j⟩
  have sep : ∀ᶠ r in 𝓝[>] (0 : ℝ), Pairwise fun j k => Apart (B r j) (B r k) := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j k, j ≠ k → Apart (B r j) (B r k) := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
      by_cases e : j = k
      · exact Eventually.of_forall fun _ h => (h e).elim
      have ne : encode p (x j) ≠ encode p (x k) := fun h => inj.ne e (congrArg point h)
      exact (separated ne (L j) (L k)).mono fun _ h _ => h
    exact h.mono fun _ ht _ _ e => ht _ _ e
  obtain ⟨r,pass,apart⟩ := ((eventually_all.mpr hL).and sep).exists
  exact ⟨B r,pass,apart⟩

end
end Max.Hypotheses.PolyMax.Witness
