import Max.Hypotheses.PolyMax.Regions

/-! # Bounding the number of separated intervals hit by a zero set -/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Set Topology

set_option autoImplicit false
noncomputable section

variable {σ ι : Type*} [Fintype σ] [Fintype ι] {D : ℕ} {p : MvPolynomial σ ℝ}

/-- Choose disjoint closed intervals whose endpoints miss the projection.
Fibers over the interiors can have positive dimension. -/
theorem projection_bound (hd : 0 < D) (deg : p.totalDegree ≤ D)
    (nonneg : ∀ y, 0 ≤ eval y p)
    {K : Set (σ → ℝ)} (compact : IsCompact K)
    (inside : ∀ y ∈ K, eval y p = 0 → K ∈ 𝓝 y)
    {f : (σ → ℝ) → ℝ} (cont : Continuous f) {a b : ι → ℝ}
    (hit : ∀ i, ∃ y ∈ K, eval y p = 0 ∧ f y ∈ Icc (a i) (b i))
    (miss : ∀ i y, y ∈ K → eval y p = 0 → f y ≠ a i ∧ f y ≠ b i)
    (sep : ∀ i j t, t ∈ Icc (a i) (b i) → t ∈ Icc (a j) (b j) → i = j) :
    Fintype.card ι ≤ D ^ Fintype.card σ := by
  refine zero_region_bound hd deg nonneg (K := fun i => K ∩ f ⁻¹' Icc (a i) (b i))
    (fun _ => compact.inter_right (isClosed_Icc.preimage cont)) ?_ ?_
    (fun i j y hi hj => sep i j (f y) hi.2 hj.2)
  · rintro i y ⟨hy, h⟩ eq
    obtain ⟨left, right⟩ := miss i y hy eq
    have mem : f y ∈ Ioo (a i) (b i) :=
      ⟨h.1.lt_of_ne left.symm, h.2.lt_of_ne right⟩
    exact Filter.inter_mem (inside y hy eq)
      (cont.continuousAt.preimage_mem_nhds (Filter.mem_of_superset
        (isOpen_Ioo.mem_nhds mem) Ioo_subset_Icc_self))
  · intro i
    obtain ⟨y, hy, eq, interval⟩ := hit i
    exact ⟨y, ⟨hy, interval⟩, eq⟩

end
end Max.Hypotheses.PolyMax
