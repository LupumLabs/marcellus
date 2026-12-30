import Max.Hypotheses.PolyMax.SliceField

/-! # Few distances along an affine line

Two distinct distance profiles agree at most once. If there are too
few profiles to force a crossing, aggregate the field along the line.
-/

namespace Max.Hypotheses.PolyMax.Slice

open Max.Hypotheses.Electrostatics
open Finset Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma agree (a e p q : V) {s t : ℝ} (ne : s ≠ t)
    (hs : dist (a + s • e) p = dist (a + s • e) q)
    (ht : dist (a + t • e) p = dist (a + t • e) q) :
    ∀ u : ℝ, dist (a + u • e) p = dist (a + u • e) q := by
  have criterion (u : ℝ) : dist (a + u • e) p = dist (a + u • e) q ↔
      ‖a-p‖^2 - ‖a-q‖^2 + u * (2 * (inner ℝ (a-p) e - inner ℝ (a-q) e)) = 0 := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
      add_sub_right_comm, add_sub_right_comm a _ q, norm_add_sq_real, norm_add_sq_real,
      real_inner_smul_right, real_inner_smul_right]
    constructor <;> intro h <;> linarith
  have h := (criterion s).mp hs
  have zero : (s-t) * (2 * (inner ℝ (a-p) e - inner ℝ (a-q) e)) = 0 := by
    linear_combination h - (criterion t).mp ht
  have slope := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne)
  intro u
  rw [criterion, slope, mul_zero, add_zero]
  simpa only [slope, mul_zero, add_zero] using h

/-- The bound depends only on the pointwise distance count. -/
theorem line_few_bound {K : ℕ} (p : ι → V) (q : ι → ℝ) (a e : V)
    (Z : Finset ℝ) (eq : ∀ x ∈ Z, Equilibrium p q (a + x • e))
    (sep : ∀ x ∈ Z, ∃ᶠ t in 𝓝[>] x, (∀ i, a + t • e ≠ p i) ∧
      field p q (a + t • e) ≠ 0)
    (few : ∀ t ∈ Z, (univ.image (fun i => dist (a + t • e) (p i))).card ≤ K) :
    Z.card ≤ 2*((K+1) * (6*(K+1)^2*2 + 1)) := by
  classical
  let profile (i : ι) (t : ℝ) := dist (a + t • e) (p i)
  let R := Set.range profile
  letI : Fintype R := Set.fintypeRange profile
  by_cases small : Fintype.card R ≤ K
  · have bound := line_profile_bound p q a e (Set.rangeFactorization profile)
      Set.rangeFactorization_surjective (fun i j h t =>
        congrFun (congrArg Subtype.val h : profile i = profile j) t) Z eq sep
    exact bound.trans (by gcongr)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (K+1)) ≤ Fintype.card R by rw [Fintype.card_fin]; omega)
  choose idx hi using fun i => (f i).property
  let part (u : Fin (K+1) × Fin (K+1)) :=
    Z.filter fun t => u.1 ≠ u.2 ∧ profile (idx u.1) t = profile (idx u.2) t
  have cover : Z ⊆ univ.biUnion part := by
    intro t ht
    let g (i) := profile (idx i) t
    have bad : ¬ Function.Injective g := by
      intro inj
      have le : (univ.image g).card ≤ K :=
        (card_le_card (show univ.image g ⊆ univ.image (fun i => dist (a + t • e) (p i)) by
          intro y hy
          obtain ⟨i,_,rfl⟩ := mem_image.mp hy
          exact mem_image_of_mem _ (mem_univ (idx i)))).trans (few t ht)
      rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at le
      omega
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,hij,ne⟩ := bad
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨ht,ne,hij⟩⟩
  have each (u) : (part u).card ≤ 1 := by
    refine card_le_one.mpr fun s hs t ht => ?_
    by_contra ne
    obtain ⟨diff,h⟩ := (mem_filter.mp hs).2
    have same : profile (idx u.1) = profile (idx u.2) :=
      funext (agree a e _ _ ne h (mem_filter.mp ht).2.2)
    rw [hi, hi] at same
    exact diff (f.injective (Subtype.ext same))
  refine ((card_le_card cover).trans card_biUnion_le).trans
    ((sum_le_sum (fun u _ => each u)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
  nlinarith [show (K+1)^2 ≤ (K+1)^3 by exact Nat.pow_le_pow_right (by omega) (by decide)]

end
end Max.Hypotheses.PolyMax.Slice
