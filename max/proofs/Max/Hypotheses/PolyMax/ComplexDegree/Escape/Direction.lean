import Max.Hypotheses.PolyMax.ComplexDegree.Escape.Balance

/-! # Projective exclusion at an isotropic limiting direction -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Escape

variable {n : ℕ} {p : Fin n → Space} {f : Fin n → ℂ} {x y : V} {j : Fin n}

theorem weak_nonzero (j : Fin n) (nz : f ≠ 0) (total : ∑ i, f i = 0) :
    ∃ i, i ≠ j ∧ f i ≠ 0 := by
  by_contra! h
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ => h i)] at total
  apply nz
  exact funext fun i => if e : i = j then e.symm ▸ total else h i e

theorem parallel (nx : x ≠ 0) (wedge : ∀ k l, x k * y l = x l * y k) :
    ∃ c : ℂ, y = c • x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  refine ⟨y i / x i, funext fun k => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ (show x i ≠ 0 from hi)
  rw [wedge, ← mul_assoc, mul_div_cancel₀ _ hi, mul_comm]

/-- The anchor has the same moment pairing as all the weak sites
of nonzero weight, unless its own weight is zero. -/
private theorem anchor (total : ∑ i, f i = 0) (sq : square (bary p f) = 0)
    {r : ℂ} (eq : ∀ i, i ≠ j → f i ≠ 0 → bary p f ⬝ᵥ embed (p i) = r)
    (nz : f j ≠ 0) : bary p f ⬝ᵥ embed (p j) = r := by
  let g (i : Fin n) := f i * (bary p f ⬝ᵥ embed (p i) - r)
  have van : ∑ i, g i = 0 := by
    calc
      _ = bary p f ⬝ᵥ (∑ i, f i • embed (p i)) - (∑ i, f i) * r := by
        simp only [g, mul_sub, Finset.sum_sub_distrib, dotProduct_sum, dotProduct_smul,
          smul_eq_mul, Finset.sum_mul]
      _ = 0 := by rw [total, zero_mul, sub_zero]; exact sq
  have small (i : Fin n) (ne : i ≠ j) : g i = 0 := by
    by_cases h : f i = 0
    · exact mul_eq_zero_of_left h _
    unfold g
    rw [eq i ne h, sub_self, mul_zero]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ => small i)] at van
  exact sub_eq_zero.mp ((mul_eq_zero.mp van).resolve_left nz)

/-- A nonzero leading vector of force coefficients cannot occur at
a projective direction of escape. The moment is parallel to the
direction. Its dot product is constant on the active weak sites and
the zero bilinear square extends this to the whole support. -/
theorem impossible (gp : General p) {w : ℂ} (nw : x ≠ 0 ∨ w ≠ 0)
    (null : square x = 0) (nz : f ≠ 0) (total : ∑ i, f i = 0)
    (wedge : ∀ k l, x k * bary p f l = x l * bary p f k)
    (level : ∀ i, i ≠ j → f i ≠ 0 → w - 2 * (x ⬝ᵥ embed (p i)) = 0) : False := by
  classical
  obtain ⟨i,ne,hi⟩ := weak_nonzero j nz total
  have nx : x ≠ 0 := by
    rintro rfl
    exact (nw.resolve_left (not_not.mpr rfl)) (by simpa using level i ne hi)
  obtain ⟨c,hc⟩ := parallel nx wedge
  have sq : square (bary p f) = 0 := by rw [hc, square_smul, null, mul_zero]
  have pair (k : Fin n) (nk : k ≠ j) (hk : f k ≠ 0) :
      x ⬝ᵥ embed (p k) = w / 2 := by
    apply (eq_div_iff two_ne_zero).mpr
    linear_combination -level k nk hk
  have dot (k : Fin n) (nk : k ≠ j) (hk : f k ≠ 0) :
      bary p f ⬝ᵥ embed (p k) = c * (w / 2) := by
    rw [hc, smul_dotProduct, smul_eq_mul, pair k nk hk]
  let s := Finset.univ.filter (fun k => f k ≠ 0)
  have mem (k : Fin n) : k ∈ s ↔ f k ≠ 0 := by simp [s]
  have small : (s.erase j).card ≤ 3 := by
    apply level_card gp nx (r := w / 2)
    intro k hk
    obtain ⟨nk,hm⟩ := Finset.mem_erase.mp hk
    exact pair k nk ((mem k).mp hm)
  have size : s.card ≤ 4 := by
    by_cases h : j ∈ s
    · rw [Finset.card_erase_of_mem h] at small
      omega
    rw [Finset.erase_eq_of_notMem h] at small
    omega
  have zero (k : Fin n) (hk : k ∉ s) : f k = 0 := not_not.mp (mt (mem k).mpr hk)
  have sum : ∑ k ∈ s, f k = 0 :=
    (Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => zero k hk)).trans total
  have mom : ∑ k ∈ s, f k • embed (p k) = bary p f :=
    Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => by rw [zero k hk, zero_smul])
  refine hi (gp.moment_constant size sum (r := c * (w / 2)) ?_ i ((mem i).mpr hi))
  intro k hk
  rw [mom]
  by_cases e : k = j
  · subst k
    exact anchor total sq dot ((mem j).mp hk)
  exact dot k e ((mem k).mp hk)

end Escape

end
end Max.Hypotheses.PolyMax.ComplexDegree
