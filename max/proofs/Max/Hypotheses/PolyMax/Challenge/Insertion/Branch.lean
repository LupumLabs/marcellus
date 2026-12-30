import Max.Hypotheses.PolyMax.Challenge.Insertion.Birth
import Max.Hypotheses.PolyMax.Challenge.Bound
import Max.Hypotheses.PolyMax.Persistence

/-! # Retaining the old roots while creating a new one

At zero added strength the additional site is placed at a point x of
nonzero field. Continue each old regular zero by the implicit function
theorem. These branches stay distinct and avoid x, so the new zero at x
adds one to the count of isolated equilibria.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Insertion

open Electrostatics Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem augmented (nz : field a q x ≠ 0) {y : Space} (h : Nondegenerate a q y) :
    Nondegenerate (Fin.cons x a) (Fin.cons 0 q) y := by
  have eq : field (Fin.cons x a) (Fin.cons (0 : ℝ) q) = field a q := by
    funext u
    rw [field_cons, Conditioned.WeakSite.source, zero_div, zero_smul, zero_add]
  unfold Nondegenerate Equilibrium
  rw [eq]
  refine ⟨⟨?_,h.1.2⟩,h.2⟩
  rw [Fin.forall_fin_succ, Fin.cons_zero]
  refine ⟨fun hit => nz (hit ▸ h.1.2),fun i => ?_⟩
  rw [Fin.cons_succ]
  exact h.1.1 i

private theorem retained (nz : field a q x ≠ 0) :
    ∀ᶠ t : (Fin (n+1) → Space) × (Fin (n+1) → ℝ) in 𝓝 (Fin.cons x a,Fin.cons 0 q),
      Nondegenerate t.1 t.2 x →
        (nondegenerateEquilibria q a).encard + 1 ≤ (isolatedLocus t.1 t.2).encard := by
  let S := nondegenerateEquilibria q a
  have fin : S.Finite := (isolated_equilibria_finite a q).1.subset (le_isolated S Subset.rfl)
  letI := fin.fintype
  have old (i : S) : Nondegenerate a q i.val := mem_nondegenerate_iff.mp i.property
  choose g base cont reg using fun i : S => regular_branch (augmented nz (old i))
  have inj := eventually_injective_family cont
    (by simpa only [base] using (Subtype.val_injective (p := fun y => y ∈ S)))
  have avoid : ∀ᶠ t in 𝓝 (Fin.cons x a,Fin.cons (0 : ℝ) q), ∀ i, g i t ≠ x := by
    refine eventually_all.mpr fun i => ?_
    apply ((cont i).ne_iff_eventually_ne continuousAt_const).mp
    rw [base]
    exact fun eq => nz (eq ▸ (old i).1.2)
  filter_upwards [inj, avoid, eventually_all.mpr reg] with t dist disjoint good
  intro new
  let f : S → Space := fun i => g i t
  have miss : x ∉ range f := by
    rintro ⟨i,hi⟩
    exact disjoint i hi
  have lower : S.encard ≤ (range f).encard := dist.encard_range
  refine (add_le_add_left lower 1).trans ?_
  rw [← encard_insert_of_notMem miss]
  apply encard_mono
  apply le_isolated
  rintro y (rfl | ⟨i,rfl⟩)
  · exact mem_nondegenerate_iff.mpr new
  · exact mem_nondegenerate_iff.mpr (good i)

private theorem path_limit (nz : field a q x ≠ 0) :
    Tendsto (fun c : ℝ => ((Fin.cons (added a q x c) a : Fin (n+1) → Space),
      (Fin.cons c q : Fin (n+1) → ℝ))) (𝓝[≠] 0) (𝓝 (Fin.cons x a,Fin.cons 0 q)) := by
  apply Tendsto.prodMk_nhds
  · rw [tendsto_pi_nhds, Fin.forall_fin_succ]
    exact ⟨by simpa only [Fin.cons_zero] using added_limit nz,
      fun i => by simp only [Fin.cons_succ]; exact tendsto_const_nhds⟩
  · rw [tendsto_pi_nhds, Fin.forall_fin_succ]
    exact ⟨by simp only [Fin.cons_zero]; exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
      fun i => by simp only [Fin.cons_succ]; exact tendsto_const_nhds⟩

theorem gain (off : ∀ i, x ≠ a i) (nz : field a q x ≠ 0) :
    ∀ᶠ c : ℝ in 𝓝[≠] 0, (nondegenerateEquilibria q a).encard + 1 ≤
      (isolatedLocus (Fin.cons (added a q x c) a) (Fin.cons c q)).encard := by
  filter_upwards [(path_limit nz).eventually (retained nz),birth off nz] with c keep new
  exact keep new

end
end Max.Hypotheses.PolyMax.Challenge.Insertion
