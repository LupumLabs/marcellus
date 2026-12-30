import Max.Hypotheses.PolyMax.Regions

/-! # No gaps in a polynomial projection near an endpoint

Alternating hits and misses give arbitrarily many disjoint compact
regions. We need interior control only over the open parameter interval.
In particular zeros over its endpoint may lie on the boundary.
-/

namespace Max.Hypotheses.PolyMax.OneSite

open MvPolynomial Filter Topology Set

set_option autoImplicit false
noncomputable section

private theorem below {P : ℝ → Prop} (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), P t)
    {r : ℝ} (hr : 0 < r) : ∃ t ∈ Ioo 0 r, P t :=
  frequently_iff.mp h (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)))

private theorem intervals {P : ℝ → Prop} (hit : ∃ᶠ t in 𝓝[>] (0 : ℝ), P t)
    (miss : ∃ᶠ t in 𝓝[>] (0 : ℝ), ¬ P t) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ a b : Fin n → ℝ,
      (∀ i, 0 < a i ∧ b i < r ∧ ¬ P (a i) ∧ ¬ P (b i) ∧ ∃ t ∈ Icc (a i) (b i), P t) ∧
      ∀ i j t, t ∈ Icc (a i) (b i) → t ∈ Icc (a j) (b j) → i = j := by
  induction n generalizing r with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨v,hv,mv⟩ := below miss hr
    obtain ⟨t,ht,pt⟩ := below hit hv.1
    obtain ⟨u,hu,mu⟩ := below miss ht.1
    obtain ⟨a,b,good,sep⟩ := ih hu.1
    refine ⟨Fin.cons u a, Fin.cons v b, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hu.1,hv.2,mu,mv,t,⟨hu.2.le,ht.2.le⟩,pt⟩
      | succ i =>
        obtain ⟨pos,lt,ma,mb,h⟩ := good i
        exact ⟨pos,lt.trans (hu.2.trans (ht.2.trans hv.2)),ma,mb,h⟩
    · intro i j x hi hj
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · rename_i j
        exact ((good j).2.1.not_ge (hi.1.trans hj.2)).elim
      · rename_i i
        exact ((good i).2.1.not_ge (hj.1.trans hi.2)).elim
      · exact congrArg Fin.succ (sep _ _ x hi hj)

/-- A continuous projection of the zero set of a nonnegative polynomial
inside a compact window. Only zeros over small strictly positive values
must be interior. The predicate need only describe that part of the image. -/
theorem eventual_projection {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (nonneg : ∀ y, 0 ≤ eval y p) {K : Set (σ → ℝ)} (compact : IsCompact K)
    {f : (σ → ℝ) → ℝ} (cont : Continuous f) {r : ℝ} (hr : 0 < r)
    {P : ℝ → Prop}
    (decode : ∀ y ∈ K, eval y p = 0 → f y ∈ Ioo 0 r → P (f y) ∧ K ∈ 𝓝 y)
    (encode : ∀ t ∈ Ioo 0 r, P t → ∃ y ∈ K, eval y p = 0 ∧ f y = t)
    (hit : ∃ᶠ t in 𝓝[>] (0 : ℝ), P t) : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t := by
  by_contra fail
  let n := (p.totalDegree + 1) ^ Fintype.card σ
  obtain ⟨a,b,h,sep⟩ := intervals hit (not_eventually.mp fail) (n + 1) hr
  have bound : Fintype.card (Fin (n + 1)) ≤ n := by
    refine zero_region_bound (Nat.succ_pos _) (Nat.le_succ p.totalDegree) nonneg
      (K := fun i => K ∩ f ⁻¹' Icc (a i) (b i))
      (fun _ => compact.inter_right (isClosed_Icc.preimage cont)) ?_ ?_
      (fun i j y hi hj => sep i j (f y) hi.2 hj.2)
    · rintro i y ⟨hy,hi⟩ eq
      obtain ⟨pos,lt,ma,mb,_⟩ := h i
      obtain ⟨py,near⟩ := decode y hy eq ⟨pos.trans_le hi.1, hi.2.trans_lt lt⟩
      have mem : f y ∈ Ioo (a i) (b i) :=
        ⟨hi.1.lt_of_ne (fun e => ma (e.symm ▸ py)), hi.2.lt_of_ne (fun e => mb (e ▸ py))⟩
      exact inter_mem near (cont.continuousAt.preimage_mem_nhds
        (mem_of_superset (isOpen_Ioo.mem_nhds mem) Ioo_subset_Icc_self))
    · intro i
      obtain ⟨pos,lt,_,_,t,ht,pt⟩ := h i
      obtain ⟨y,hy,eq,rfl⟩ := encode t ⟨pos.trans_le ht.1, ht.2.trans_lt lt⟩ pt
      exact ⟨y, ⟨hy,ht⟩,eq⟩
  rw [Fintype.card_fin] at bound
  exact Nat.not_succ_le_self _ bound

end
end Max.Hypotheses.PolyMax.OneSite
