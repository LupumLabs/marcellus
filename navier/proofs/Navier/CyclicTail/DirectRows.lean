import Navier.CyclicTail.CubeProjection
import Navier.CyclicTail.SymmetricStencil

/-! Weighted rows for the exterior compression of the symmetric drift. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def outsideCube (N : ℕ) (k : Wave) : Prop := ∃ i, N < (k i).natAbs

instance (N : ℕ) (k : Wave) : Decidable (outsideCube N k) := by
  unfold outsideCube
  infer_instance

def exteriorNeighbors (N : ℕ) (k : Wave) : Finset Wave :=
  (Finset.univ.image (fun p : Fin 3 × Bool => neighbor k p.1 p.2)).filter (outsideCube N)

/-- Each row charges only the exterior neighbors. No sign or summability
condition on the weights inside the cube. -/
structure DirectRows (N : ℕ) (t : ℝ) (w : Wave → ℝ) (c : Wave → Wave → ℝ) : Prop where
  positive : ∀ k, outsideCube N k → 0 < w k
  block : ∀ k, outsideCube N k → ∀ m ∈ exteriorNeighbors N k, ∀ u v : Vec,
    |⟪u, symDrift (lp.single 2 m v) k⟫_ℝ| ≤ c k m * ‖u‖ * ‖v‖
  rows : ∀ k, outsideCube N k → ∑ m ∈ exteriorNeighbors N k, c k m * w m ≤ t * w k

namespace DirectRows

variable {N : ℕ} {t : ℝ} {w : Wave → ℝ} {c : Wave → Wave → ℝ}

private theorem nonneg (h : DirectRows N t w c) {k m : Wave} (hk : outsideCube N k)
    (hm : m ∈ exteriorNeighbors N k) : 0 ≤ c k m := by
  let e : Vec := EuclideanSpace.single 0 1
  simpa only [e, PiLp.norm_single, norm_one, mul_one] using
    (abs_nonneg _).trans (h.block k hk m hm e e)

private theorem off {k m : Wave} (hm : outsideCube N m) (h : m ∉ exteriorNeighbors N k)
    (v : Vec) : symDrift (lp.single 2 m v) k = 0 := by
  rw [symDrift_apply]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
  have he : neighbor k j s ≠ m := fun e =>
    h (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(j,s), Finset.mem_univ _, e⟩, hm⟩)
  rw [lp.single_apply_ne _ _ _ he, symBlock_zero]

private theorem partial_sum (h : DirectRows N t w c) (x : Lattice)
    (F : Finset Wave) (hf : ∀ k ∈ F, outsideCube N k) :
    let z : Lattice := ∑ k ∈ F, lp.single 2 k (x k)
    ⟪z, symDrift z⟫_ℝ ≤ t * ∑ k ∈ F, ‖x k‖ ^ 2 := by
  dsimp only
  rw [map_sum, sum_inner]
  simp only [inner_sum]
  refine weighted_young_finset F w (fun k => ‖x k‖)
    (fun k m => if m ∈ exteriorNeighbors N k then c k m else 0) _
    (fun k hk => h.positive k (hf k hk)) ?_ ?_ ?_ ?_
  · intro k hk m _
    split
    · exact h.nonneg (hf k hk) (by assumption)
    · exact le_rfl
  · intro k _ m _
    rw [← symDrift_inner, real_inner_comm]
  · intro k hk m hm
    rw [lp.inner_single_left]
    split
    · exact (le_abs_self _).trans (h.block k (hf k hk) m (by assumption) _ _)
    · rw [off (hf m hm) (by assumption), inner_zero_right, zero_mul, zero_mul]
  · intro k hk
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_).trans
      (h.rows k (hf k hk))
    exact fun m hm _ => mul_nonneg (h.nonneg (hf k hk) hm)
      (h.positive m (Finset.mem_filter.mp hm).2).le

/-- All finite sections obey the same form bound. Pass to the limit
without introducing a weight operator on the lattice. -/
theorem bound (h : DirectRows N t w c) (x : Lattice) (hx : exterior N x = x) :
    ⟪symDrift x, x⟫_ℝ ≤ t * ‖x‖ ^ 2 := by
  have series := lp.hasSum_single (by norm_num) x
  have image := series.mapL symDrift
  have mass : HasSum (fun k => ‖x k‖ ^ 2) (‖x‖ ^ 2) := realization.parseval x
  rw [HasSum] at series image mass
  rw [real_inner_comm]
  refine le_of_tendsto_of_tendsto' (series.inner image) (mass.const_mul t) fun F => ?_
  let G := F.filter (outsideCube N)
  have zero (k : Wave) (hk : k ∈ F) (hg : k ∉ G) : x k = 0 := by
    have hno : ¬ outsideCube N k := fun h => hg (Finset.mem_filter.mpr ⟨hk, h⟩)
    rw [← hx, exterior_apply]
    exact if_neg hno
  have hs : ∑ k ∈ G, lp.single 2 k (x k) = ∑ k ∈ F, lp.single 2 k (x k) :=
    Finset.sum_subset (Finset.filter_subset _ _) fun k hk hg => by simp [zero k hk hg]
  have hm : ∑ k ∈ G, ‖x k‖ ^ 2 = ∑ k ∈ F, ‖x k‖ ^ 2 :=
    Finset.sum_subset (Finset.filter_subset _ _) fun k hk hg => by simp [zero k hk hg]
  have hp := h.partial_sum x G fun _ hk => (Finset.mem_filter.mp hk).2
  simpa only [hs, hm, map_sum] using hp

end DirectRows
end
end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.DirectRows.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.DirectRows.bound
