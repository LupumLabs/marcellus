import Max.Hypotheses.PolyMax.Projective.Split.Stability

/-! # Local multiplicity of every ordered solution, with no regularity assumption -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n b : ℕ} {d w c : Fin n → ℝ} {r : Fin b → ℝ}
  {y z a : Fin b → ℂ} {l : Fin b → ℕ} {ε δ : ℝ}
  {S : Finset (Fin b → ℂ)}

theorem Fiber.det_pos (h : Fiber d c r S) (hr : ∀ i, 0 ≤ r i) (hy : y ∈ S) :
    0 < (fderiv ℝ (system d c r) y).det := by
  obtain ⟨hn,eq⟩ := (h.mem y).mp hy
  have orient := mixed_orientation hr hn (s := ∅)
    (show mixed d c r ∅ y = 0 by rwa [mixed_empty]) (h.simple y hy)
  rw [mixed_empty,Finset.prod_empty,Index.orientation] at orient
  by_contra bad
  rw [if_neg bad] at orient
  split at orient <;> norm_num at orient

def window (S : Finset (Fin b → ℂ)) (z : Fin b → ℂ) (δ : ℝ) :=
  S.filter fun y => y ∈ ball z δ

theorem Fiber.positive (h : Fiber d c r S) (hr : ∀ i, 0 ≤ r i)
    (safe : ∀ y ∈ ball z δ, NoPole d y) :
    LocalDegree.Positive (system d c r) (ball z δ) (window S z δ) := by
  refine ⟨fun y => ?_,fun _ hy => h.det_pos hr (mem_filter.mp hy).1⟩
  rw [window,mem_filter,h.mem]
  exact ⟨fun hy => ⟨hy.2,hy.1.2⟩,fun hy => ⟨⟨safe y hy.1,hy.2⟩,hy.1⟩⟩

/-- The exponents stay fixed when perturbing c. Every sufficiently small ball
works, with the perturbation neighborhood allowed to depend on its radius. -/
theorem local_card (hd : Function.Injective d) (nc : ∃ j, c j ≠ 0)
    (hr : ∀ i, 0 ≤ r i) (hn : NoPole d z) (eq : system d c r z = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ c' in 𝓝 c, ∀ S, Fiber d c' r S →
      (window S z δ).card = ∏ i, rowOrder d (weights d c r z) (z i) := by
  have spec (i : Fin b) := order_spec hd (weights_nonzero nc r hn) (hn i) (congrFun eq i)
  have localCount := Split.nearby hn (fun i => (spec i).1) (fun i => (spec i).2.2)
    (frozen_isolation hd nc hr hn eq)
  obtain ⟨R,hR,safe⟩ := Metric.mem_nhds_iff.mp ((noPole_open d).mem_nhds hn)
  filter_upwards [localCount,Ioo_mem_nhdsGT hR] with δ h lt
  filter_upwards [h] with c' hc S g
  exact hc _ (g.positive hr (fun _ hy => safe (ball_subset_ball lt.2.le hy)))

end
end Max.Hypotheses.PolyMax.Projective
