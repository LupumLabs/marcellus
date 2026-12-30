import Max.Hypotheses.PolyMax.Challenge.Transverse.Target
import Max.Hypotheses.PolyMax.Challenge.Record.Test

/-! # Turning virtual masses into actual transverse witnesses

Continue all regular roots to keep the total count. Only the marked
subset has to satisfy the strict transverse inequalities. There is no
spacing hypothesis on these roots, and the input need not span space.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Transverse

open Electrostatics Record Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i j : Fin n} {T : ℝ} {J : Type} [Fintype J] {x : J → Space}

/-- A final regular array retaining at least `total` roots, at least
`marked` of them satisfying the transverse test. -/
def Output (m : ℕ) (total : ℕ∞) (marked : ℕ) : Prop :=
  ∃ (a : Fin m → Space) (r : Fin m → ℝ) (S : Finset Space),
    RegularPosition a r ∧ (∑ k, r k) ≠ 0 ∧ (S : Set Space) = equilibria r a ∧
    total ≤ S.card ∧ (marked : ℕ∞) ≤ {y ∈ (S : Set Space) | Record.Transverse a r y}.encard

/-- Split an old site with a single calibrated strength shared by the
whole marked family. A nearby array in general position works. -/
theorem split_transfer (active : q i ≠ 0) (ne : j ≠ i)
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (h : ∀ k, Target p q (x k) (p i) T j) :
    Output (n+1) (nondegenerateEquilibria q p).encard (Fintype.card J) := by
  let S := nondegenerateEquilibria q p
  letI := ((isolated_equilibria_finite p q).1.subset (le_isolated S Subset.rfl)).fintype
  let u (k : J) : S := ⟨_,mem_nondegenerate_iff.mpr (roots k)⟩
  have distinct : Function.Injective u := fun _ _ eq => inj (congrArg Subtype.val eq)
  let t := tune (q i) T
  let z := (duplicate p i, split q i t)
  have old (v : S) : Nondegenerate z.1 z.2 v.val :=
    Record.regular (mem_nondegenerate_iff.mp v.property) i t
  choose g base cont reg using fun v => regular_branch (old v)
  have stay := eventually_injective_family cont
    (by simpa only [base] using (Subtype.val_injective (p := fun y => y ∈ S)))
  have ap := tendsto_pi_nhds.mp (continuous_fst.tendsto z)
  have aq := tendsto_pi_nhds.mp (continuous_snd.tendsto z)
  have hit (k : J) : ∀ᶠ w in 𝓝 z, Record.Transverse w.1 w.2 (g (u k) w) := by
    have off (l : Fin n) : x k ≠ z.1 l.succ := (old (u k)).1.1 l.succ
    have near : Tendsto (g (u k)) (𝓝 z) (𝓝 (x k)) := by
      change Tendsto _ _ (𝓝 (u k).val)
      rw [← base (u k)]
      exact cont (u k)
    have strict := (h k).tail ne active
    exact (Target.stable strict off
      (a := fun w l => w.1 l.succ) (r := fun w l => w.2 l.succ)
      (tendsto_pi_nhds.mpr fun l => ap l.succ) (tendsto_pi_nhds.mpr fun l => aq l.succ)
      near (ap 0) (aq 0).abs).mono fun _ e => e.transverse
  have freq := frequently_position 0 (Nat.succ_pos n) z.1 z.2
  have both := stay.and ((eventually_all.mpr reg).and (eventually_all.mpr hit))
  obtain ⟨w,⟨gp,_,nz,_⟩,inj',good,test⟩ := (freq.and_eventually both).exists
  obtain ⟨A,all,_⟩ := regular_parity gp.injective gp.active nz gp.nondegenerate
  refine ⟨w.1,w.2,A,gp,nz,all,?_,?_⟩
  · rw [← encard_coe_eq_coe_finsetCard,all]
    exact encard_of_injection inj' fun v => mem_iff.mpr (good v).1
  · rw [all]
    have sub : range (fun k => g (u k) w) ⊆
        {y ∈ equilibria w.2 w.1 | Record.Transverse w.1 w.2 y} :=
      range_subset_iff.mpr fun k => ⟨mem_iff.mpr (good (u k)).1,test k⟩
    simpa using (inj'.comp distinct).encard_range.trans (encard_mono sub)

end
end Max.Hypotheses.PolyMax.Challenge.Transverse
