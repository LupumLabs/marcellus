import Max.Hypotheses.PolyMax.Projective.Distinct.Fold

/-! # Each retained representative contributes exactly two choices per slot -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Index
open scoped Classical

variable {n b : ℕ} {d c c' : Fin n → ℝ} {r r' : Fin b → ℝ}
  {S T : Finset (Fin b → ℂ)} {s : Finset (Fin b)} {y : Fin b → ℂ}

variable {σ : Finset (Fin n) → ℝ}

private theorem pair_sum {w : Fin n → ℝ} {z : ℂ} (signs : ∀ s, σ s = 1 ∨ σ s = -1)
    (nz : price d w σ z ≠ 0) (simple : cross d w z z ≠ 0) :
    ∑ v ∈ ({z,conj z} : Finset ℂ), price d w σ v = 2 := by
  by_cases h : z.im = 0
  · rw [Complex.conj_eq_iff_im.mpr h,Finset.insert_eq_of_mem (Finset.mem_singleton_self z), sum_singleton]
    exact (price_real signs h simple).resolve_left nz
  have ne : z ≠ conj z := fun he => h (Complex.conj_eq_iff_im.mp he.symm)
  rw [sum_insert (by simpa using ne),sum_singleton,price_conj,price,if_neg h]
  norm_num

theorem Fiber.orbit_mass (h : Fiber d c r S) (signs : ∀ s, σ s = 1 ∨ σ s = -1)
    (hy : y ∈ chosen d c r σ S) :
    ∑ v ∈ orbit y, mass d c r σ v = (2 : ℝ)^b := by
  obtain ⟨mem,sel⟩ := mem_chosen.mp hy
  let f (z : ℂ) := price d (weights d c r y) σ z
  calc
    _ = ∑ v ∈ orbit y, ∏ i, f (v i) := sum_congr rfl fun v hv => by
      rw [mass,weights_orbit d c r hv]
    _ = ∏ i, ∑ z ∈ ({y i, conj (y i)} : Finset ℂ), f z :=
      (prod_univ_sum (κ := fun _ : Fin b => ℂ) _ (fun _ => f)).symm
    _ = ∏ _ : Fin b, (2 : ℝ) :=
      prod_congr rfl fun i _ => pair_sum signs (sel i).2 (h.simple y mem i)
    _ = _ := by simp

private theorem separate :
    (↑(chosen d c r σ S) : Set (Fin b → ℂ)).PairwiseDisjoint orbit := by
  intro y hy z hz ne
  refine disjoint_left.mpr fun v hv hw => ne ?_
  exact (fold_eq_of_mem (fun i => ((mem_chosen.mp hy).2 i).1) hv).symm.trans
    (fold_eq_of_mem (fun i => ((mem_chosen.mp hz).2 i).1) hw)

theorem Fiber.chosen_mass (h : Fiber d c r S) (signs : ∀ s, σ s = 1 ∨ σ s = -1) :
    ∑ y ∈ S, mass d c r σ y = (chosen d c r σ S).card * (2 : ℝ)^b := by
  have sub : (chosen d c r σ S).biUnion orbit ⊆ S := by
    intro v hv
    obtain ⟨y,hy,mem⟩ := mem_biUnion.mp hv
    exact h.orbit_subset (mem_chosen.mp hy).1 mem
  have vanish (y) (hy : y ∈ S) (notin : y ∉ (chosen d c r σ S).biUnion orbit) :
      mass d c r σ y = 0 := by
    by_contra nz
    exact notin (mem_biUnion.mpr ⟨_,h.fold_mem_chosen hy nz,mem_fold y⟩)
  rw [← sum_subset sub vanish, sum_biUnion separate]
  calc
    _ = ∑ _ ∈ chosen d c r σ S, (2 : ℝ)^b :=
      sum_congr rfl fun _ hy => h.orbit_mass signs hy
    _ = _ := by simp

theorem Calibrated.card {d c : Fin (n+1) → ℝ} {σ : Finset (Fin (n+1)) → ℝ}
    (cal : Calibrated d c σ) (pos : ∀ i, 0 ≤ r i) (h : Fiber d c r S) :
    (chosen d c r σ S).card = (budget c)^b := by
  have eq := cal.total pos h
  rw [h.chosen_mass cal.signs,mul_pow,mul_comm ((2 : ℝ)^b)] at eq
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 : ℝ)^b ≠ 0) eq

end
end Max.Hypotheses.PolyMax.Projective
