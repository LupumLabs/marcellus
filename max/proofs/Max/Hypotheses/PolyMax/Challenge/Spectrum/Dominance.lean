import Max.Hypotheses.PolyMax.Challenge.Spectrum.Profile
import Max.Hypotheses.PolyMax.Persistence

/-! # Two bounded integer arrays control every signing

A single nearby regular array suffices for counts of regular roots.
For isolated counts use both signs of a one-site displacement. Each
entry of the original table is bounded by the average of the two
corresponding entries, with the same pair for all masks.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Chamber

open Electrostatics Height Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {η : Slot n → ℝ}

/-- An integer array in the original orthant. Masks are relative to
that orthant and all resulting arrays are regular and nonneutral. -/
structure Model (q : Fin n → ℝ) where
  strengths : Fin n → ℤ
  sites : Fin n → Fin 3 → ℤ
  small : ∀ i, (strengths i).natAbs ≤ budget n
  box : ∀ i j, (sites i j).natAbs ≤ budget n
  good : AllGood (parameters (latticeSite ∘ sites) (fun i => (strengths i : ℝ)))
  signs : ∀ i, 0 < q i * (strengths i : ℝ)

def Model.profile (m : Model q) : Profile n := m.good.profile

private theorem persist (hp : Function.Injective (positions η)) (hq : ∀ i, charges η i ≠ 0) :
    ∀ᶠ z in 𝓝 η, (∀ i, 0 < charges η i * charges z i) ∧
      (nondegenerateEquilibria (charges η) (positions η)).encard ≤
        (equilibria (charges z) (positions z)).encard := by
  let R := nondegenerateEquilibria (charges η) (positions η)
  have fin : R.Finite := (isolated_equilibria_finite ..).1.subset (le_isolated _ (Subset.refl _))
  letI : Fintype R := fin.fintype
  have near := regular_persistence (z := fun x : R => x.val) hp hq Subtype.val_injective
    (fun x => mem_nondegenerate_iff.mp x.property)
  filter_upwards [((continuous_positions.prodMk continuous_charges).tendsto η).eventually near]
    with z hz
  obtain ⟨_,sign,y,inj,roots⟩ := hz
  exact ⟨fun i => by rw [mul_comm]; exact sign i,
    encard_of_injection inj fun k => mem_iff.mpr (roots k).1⟩

/-- No global regularity is required at the starting array, even on
the unflipped sheet. -/
theorem regular_model (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ m : Model q, ∀ s, (nondegenerateEquilibria (Sheet.charges q s) p).encard ≤
      (m.profile.count s : ℕ∞) := by
  let z := parameters p q
  have near : ∀ᶠ w in 𝓝 z, ∀ s, (nondegenerateEquilibria (Sheet.charges q s) p).encard ≤
      spectrum w s := by
    refine eventually_all.mpr fun s => ?_
    exact ((continuous_resign s).tendsto z).eventually
      ((persist (η := resign z s) hp (Sheet.charges_ne hq s)).mono fun _ h => h.2)
  obtain ⟨P,ne,_,_,ok⟩ := polynomial hn
  obtain ⟨w,live,keep,sign,_⟩ :=
    ((frequently_ne ne z).and_eventually (near.and (persist (η := z) hp hq))).exists
  obtain ⟨a,b,small,box,g,eq,same⟩ := (ok w live).bounded hn
  refine ⟨⟨a,b,small,box,g,fun i => same_sign_trans (sign i) (same i)⟩,fun s => ?_⟩
  exact (keep s).trans_eq ((congrFun eq.symm s).trans (g.tally s).symm)

private theorem dominate (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (reg : ∀ s x, Equilibrium p (Sheet.charges q s) x → Nondegenerate p (Sheet.charges q s) x) :
    ∃ m : Model q, ∀ s, Sheet.tally p q s ≤ m.profile.count s := by
  obtain ⟨m,le⟩ := regular_model hn hp hq
  refine ⟨m,fun s => ENat.coe_le_coe.mp ?_⟩
  unfold Sheet.tally
  rw [(isolated_equilibria_finite ..).1.cast_ncard_eq]
  exact (encard_mono (fun x hx => mem_nondegenerate_iff.mpr (reg s x hx.1))).trans (le s)

theorem two_models (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ a b : Model q, ∀ s, 2 * Sheet.tally p q s ≤ a.profile.count s + b.profile.count s := by
  let j : Fin n := ⟨0,hn⟩
  obtain ⟨h,_,_,both,le⟩ := Sheet.regularize_opposite
    (q := Sheet.charges q) hp j (fun s => Sheet.charges_ne hq s j)
    one_pos (D := fun _ => univ) (fun _ _ _ => Filter.univ_mem)
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨inj,_,reg⟩ := both h (by simp)
  obtain ⟨inj',_,reg'⟩ := both (-h) (by simp)
  obtain ⟨a,ha⟩ := dominate hn inj hq reg
  obtain ⟨b,hb⟩ := dominate hn inj' hq reg'
  refine ⟨a,b,fun s => ?_⟩
  simp only [inter_univ] at le
  exact (le s).trans (Nat.add_le_add (ha s) (hb s))

end
end Max.Hypotheses.PolyMax.Challenge.Chamber
