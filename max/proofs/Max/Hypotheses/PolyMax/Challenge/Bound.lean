import Max.Hypotheses.PolyMax.Challenge.Differential
import Max.Hypotheses.PolyMax.Reduction

/-! # The global regularity hypothesis costs no roots

The challenge assumes every equilibrium is regular. A single perturbation
can meet that global condition while retaining the isolated count. No
monotonicity of the proposed bound is needed.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open scoped Gradient

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a : Fin n → Space} {q : Fin n → ℝ}

theorem encard_of_injection {S T : Set Space} {f : S → Space}
    (inj : Function.Injective f) (mem : ∀ i, f i ∈ T) : S.encard ≤ T.encard := by
  change ENat.card S ≤ T.encard
  exact inj.encard_range.trans (encard_mono (range_subset_iff.mpr mem))

theorem le_isolated (S : Set Space) (h : S ⊆ nondegenerateEquilibria q a) :
    S ⊆ isolatedLocus a q := by
  intro x hx
  have reg := mem_nondegenerate_iff.mp (h hx)
  exact ⟨reg.1, reg.isolated.mono fun _ u e => u e.2⟩

/-- Even a prescribed charge can be used for the displacement. -/
theorem attain (ha : Function.Injective a) {i : Fin n} (nz : q i ≠ 0) {δ : ℝ} (pos : 0 < δ) :
    ∃ b : Fin n → Space, Function.Injective b ∧ dist (b i) (a i) < δ ∧
      (∀ j, j ≠ i → b j = a j) ∧
      (∀ x ∈ equilibria q b, HasNondegenerateHessianAt (potential q b) x) ∧
      (isolatedLocus a q).encard ≤ (equilibria q b).encard := by
  obtain ⟨h,_,lt,inj,regular,y,hy,roots⟩ :=
    OneSite.regularize_in ha nz pos (D := univ) (fun _ _ => Filter.univ_mem)
  refine ⟨OneSite.move a i h,inj,by simpa [dist_eq_norm] using lt,
    fun _ hj => OneSite.move_other a h hj, fun x hx => ?_,
    encard_of_injection hy (fun j => mem_iff.mpr (roots j).2.1)⟩
  exact (mem_nondegenerate_iff.mpr (regular x (mem_iff.mp hx))).2

theorem bound_iff_isolated (B : ℕ → ℕ) : Bound B ↔ IsolatedBound B := by
  constructor
  · intro count n hn a q ha hq S sub
    obtain ⟨b,hb,_,_,reg,le⟩ := attain ha (hq ⟨0,hn⟩) zero_lt_one
    have h := (encard_mono sub).trans (le.trans (count n hn q b hb hq reg))
    rw [encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  · intro count n hn q a ha hq reg
    have sub := le_isolated (equilibria q a) (q := q) (a := a) (fun x hx => ⟨hx,reg x hx⟩)
    have fin := (isolated_equilibria_finite a q).1
    refine (encard_mono sub).trans ?_
    rw [fin.encard_eq_coe_toFinset_card]
    exact_mod_cast count n hn a q ha hq fin.toFinset (by simp)

theorem bound_iff_regular (B : ℕ → ℕ) : Bound B ↔ RegularBound B :=
  (bound_iff_isolated B).trans (isolated_iff_regular B)

theorem polynomial_iff : PolynomialBound ↔ PolynomialMaxwell :=
  exists_congr fun _ => exists_congr fun _ => bound_iff_isolated _

end
end Max.Hypotheses.PolyMax.Challenge
