import Max.Hypotheses.PolyMax.Projective.Sharp.Split

/-! # Sharpness at fixed nodes and signs, stable under perturbation -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {n a : ℕ} {t c v : Fin (n+1) → ℝ} {u : ℂ} {α : ℝ} {U : Set (Fin a → ℂ)}

/-- Every polynomial is represented in U by a regular tuple of distinct slots. -/
def Extremal (t c : Fin (n+1) → ℝ) (α : ℝ) (U : Set (Fin a → ℂ)) : Prop :=
  (solutions t c α a).encard = (budget c).choose a ∧
    ∀ Q ∈ solutions t c α a, ∃ y, Eligible U y ∧ polynomial (t 0) y = Q ∧
      Function.Bijective
        (fderiv ℝ (system (offsets t) c (fun _ : Fin a => 2*(α-1))) y)

private theorem exhaust (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (S : Finset (Fin a → ℂ)) (size : a.factorial * (budget c).choose a ≤ S.card)
    (ok : ∀ y ∈ S, Eligible U y ∧ system (offsets t) c (fun _ => 2*(α-1)) y = 0 ∧
      Function.Bijective (fderiv ℝ (system (offsets t) c (fun _ => 2*(α-1))) y)) :
    Extremal t c α U := by
  let T := S.image (polynomial (t 0))
  have exact_size : (budget c).choose a ≤ T.card :=
    Nat.le_of_mul_le_mul_left (size.trans (samples_lower (t 0) S (fun _ h => (ok _ h).1.2)))
      (Nat.factorial_pos _)
  have sub : (↑T : Set (Polynomial ℝ)) ⊆ solutions t c α a :=
    samples_subset S fun _ h => ⟨(ok _ h).1.2.1,(ok _ h).1.2.2,(ok _ h).2.1⟩
  have low : ((budget c).choose a : ℕ∞) ≤ (↑T : Set (Polynomial ℝ)).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact ENat.coe_le_coe.mpr exact_size
  have high := bound ht nz ha a
  have all := T.finite_toSet.eq_of_subset_of_encard_le sub (high.trans low)
  refine ⟨le_antisymm high (low.trans (Set.encard_le_encard sub)),?_⟩
  intro Q hQ
  rw [← all] at hQ
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hQ
  exact ⟨y,(ok y hy).1,eq,(ok y hy).2.2⟩

private theorem strict_near (ht : StrictMono t) : ∀ᶠ s in 𝓝 t, StrictMono s := by
  have h : ∀ᶠ s in 𝓝 t, ∀ i j, i < j → s i < s j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases lt : i < j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt (ht lt)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (lt h)
  exact h.mono fun _ h _ _ => h _ _

/-- Fix the nodes, the signs, and any neighborhood of a constant upper
tuple. Some magnitudes yield the sharp count simultaneously throughout
a neighborhood of the data, relative to exponents at least one. -/
theorem sharp_near (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (hu : 0 < u.im) (op : IsOpen U) (near : (fun _ => u) ∈ U) :
    ∃ v : Fin (n+1) → ℝ, (∀ j, 0 < c j * v j) ∧
      ∀ᶠ p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) × ℝ in 𝓝 (t,v,α),
        StrictMono p.1 ∧ (∀ j, 0 < c j * p.2.1 j) ∧
        (1 ≤ p.2.2 → Extremal p.1 p.2.1 p.2.2 U) := by
  let r : Fin a → ℝ := fun _ => 2*(α-1)
  have hr (i) : 0 ≤ r i := mul_nonneg (by norm_num) (sub_nonneg.mpr ha)
  obtain ⟨v,hv,S,size,ok⟩ := attain ht nz hu (op.mem_nhds near) hr
  refine ⟨v,hv,?_⟩
  let D := (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) × ℝ
  let f := fun p : D => (offsets p.1,p.2.1,fun _ : Fin a => 2*(p.2.2-1))
  have cont : Continuous f := by unfold f D offsets; fun_prop
  have reg := (cont.continuousAt (x := (t,v,α))).eventually (persist_sample op S ok)
  have ord : ∀ᶠ p : D in 𝓝 (t,v,α), StrictMono p.1 :=
    continuous_fst.continuousAt.eventually (strict_near ht)
  have same : ∀ᶠ p : D in 𝓝 (t,v,α), ∀ j, 0 < c j * p.2.1 j :=
    continuous_snd.fst.continuousAt.eventually (signs_near hv)
  filter_upwards [ord,same,reg] with p hp hs live
  refine ⟨hp,hs,fun he => ?_⟩
  obtain ⟨T,num,hit⟩ := live
  exact exhaust hp (fun j => right_ne_zero_of_mul (hs j).ne') he T
    (by rw [num,← same_budget hs]; exact size) hit

theorem sharp (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) :
    ∃ v : Fin (n+1) → ℝ, (∀ j, 0 < c j * v j) ∧
      (solutions t v α a).encard = (budget c).choose a := by
  obtain ⟨v,same,live⟩ := sharp_near ht nz ha (u := Complex.I) (by simp)
    (U := Set.univ (α := Fin a → ℂ)) isOpen_univ (Set.mem_univ _)
  exact ⟨v,same,(live.self_of_nhds.2.2 ha).1.trans (by rw [same_budget same])⟩

end
end Max.Hypotheses.PolyMax.Projective.Moments
