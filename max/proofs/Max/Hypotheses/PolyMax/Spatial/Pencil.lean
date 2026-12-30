import Max.Hypotheses.PolyMax.Spatial.Cubic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Growth of a space of weighted sphere coordinates

If multiplying four coordinates by a diagonal parameter adds only one
dimension, then the coordinate space contains f, tf, t²f and t³f. This
would put the sphere points on a real twisted cubic.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Module Submodule Finset

set_option autoImplicit false
noncomputable section

private theorem chain {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : Submodule ℝ E) (dim : finrank ℝ A = 4) (T : E →ₗ[ℝ] E) (inj : Function.Injective T)
    (small : finrank ℝ (A ⊔ A.map T : Submodule ℝ E) ≤ 5) :
    ∃ f, f ≠ 0 ∧ f ∈ A ∧ T f ∈ A ∧ T (T f) ∈ A ∧ T (T (T f)) ∈ A := by
  let step (B : Submodule ℝ E) := A ⊓ B.comap T
  have grow (B : Submodule ℝ E) (sub : B ≤ A) : finrank ℝ B ≤ finrank ℝ (step B) + 1 := by
    have high : finrank ℝ (B ⊔ A.map T : Submodule ℝ E) ≤ 5 :=
      (finrank_mono (sup_le_sup sub le_rfl)).trans small
    have low : B ⊓ A.map T ≤ (step B).map T := by
      rintro _ ⟨hb, a, ha, rfl⟩
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
    have eq : finrank ℝ (A.map T) = 4 := by
      have h := LinearMap.finrank_range_of_inj (f := T.comp A.subtype)
        (inj.comp A.subtype_injective)
      rw [LinearMap.range_comp, range_subtype, dim] at h
      exact h
    have d := finrank_sup_add_finrank_inf_eq B (A.map T)
    have le := (finrank_mono low).trans (finrank_map_le T (step B))
    omega
  have h1 := grow A le_rfl
  have h2 := grow (step A) inf_le_left
  have h3 := grow (step (step A)) inf_le_left
  obtain ⟨f, hf, hn⟩ := exists_mem_ne_zero_of_ne_bot (p := step (step (step A)))
    (finrank_eq_zero.not.mp (by omega))
  exact ⟨f, hn, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩

variable {ι : Type*}

private def evalCubic (f t : ι → ℝ) : Four →ₗ[ℝ] (ι → ℝ) where
  toFun a i := f i * cubic a 1 (t i)
  map_add' := by intros; ext; simp [cubic]; ring
  map_smul' := by intros; ext; simp [cubic]; ring

private theorem cubic_basis [Fintype ι] {s : Finset ι} {t f : ι → ℝ}
    {A : Submodule ℝ (ι → ℝ)} (dim : finrank ℝ A = 4) (inj : Set.InjOn t s)
    (size : 4 ≤ s.card) (nf : ∀ i ∈ s, f i ≠ 0)
    (h0 : f ∈ A) (h1 : t * f ∈ A) (h2 : t * (t * f) ∈ A)
    (h3 : t * (t * (t * f)) ∈ A) : ∃ L : Four ≃ₗ[ℝ] A, ∀ a i, (L a).val i = f i * cubic a 1 (t i) := by
  have mem (a : Four) : evalCubic f t a ∈ A := by
    convert A.add_mem (A.add_mem (A.add_mem (A.smul_mem (a 0) h0) (A.smul_mem (a 1) h1))
      (A.smul_mem (a 2) h2)) (A.smul_mem (a 3) h3) using 1
    ext i
    simp [evalCubic, cubic]
    ring
  let L := (evalCubic f t).codRestrict A mem
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro a ha
    apply cubic_injective inj size
    intro i his
    exact (mul_eq_zero.mp (show f i * cubic a 1 (t i) = 0 from
      congrArg (fun g : A => g.val i) ha)).resolve_left (nf i his)
  have hs := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) (by simp [Four, dim])
  exact ⟨LinearEquiv.ofBijective L ⟨hi, hs.mp hi⟩, fun _ _ => rfl⟩

/-- Distinct projective ratios force two new dimensions of products. -/
theorem pencil [Fintype ι] {s : Finset ι} {t : ι → ℝ}
    (A : Submodule ℝ (ι → ℝ)) (dim : finrank ℝ A = 4) (size : 7 ≤ s.card)
    (inj : Set.InjOn t s) (nz : ∀ i, t i ≠ 0)
    (large : ∀ f ∈ A, f ≠ 0 → ∃ u : Finset ι, u ⊆ s ∧ 4 ≤ u.card ∧ ∀ i ∈ u, f i ≠ 0)
    (v : Fin 4 → ι → ℝ) (mem : ∀ j, v j ∈ A)
    (span : ∀ f ∈ A, ∃ a : Four, f = ∑ j, a j • v j)
    (r : ℝ) (sphere : ∀ i ∈ s, sphereEq r (fun j => v j i)) (full : ∀ i ∈ s, v 0 i ≠ 0) :
    6 ≤ finrank ℝ (A ⊔ A.map (LinearMap.mulLeft ℝ t) : Submodule ℝ (ι → ℝ)) := by
  by_contra! hn
  have hi : Function.Injective (LinearMap.mulLeft ℝ t) := by
    intro x y he
    exact funext fun i => mul_left_cancel₀ (nz i) (congrFun he i)
  obtain ⟨f, nf, h0, h1, h2, h3⟩ := chain A dim _ hi (by omega)
  obtain ⟨u, sub, card, ne⟩ := large f h0 nf
  obtain ⟨L, hl⟩ := cubic_basis dim (inj.mono (show (u : Set ι) ⊆ s from sub)) card ne
    h0 h1 h2 h3
  let a (j) := L.symm ⟨v j, mem j⟩
  have eval (j i) : v j i = f i * cubic (a j) 1 (t i) := by
    rw [← hl, show L (a j) = ⟨v j, mem j⟩ from L.apply_symm_apply _]
  apply no_cubic inj size (fun i _ => nz i) a r
  · intro i his
    have nonzero := (mul_ne_zero_iff.mp ((eval 0 i) ▸ full i his :
      f i * cubic (a 0) 1 (t i) ≠ 0)).1
    have eq (j) : cubic (a j) 1 (t i) = (f i)⁻¹ * v j i := by
      rw [eval, inv_mul_cancel_left₀ nonzero]
    simp only [eq]
    exact (sphere i his).smul _
  intro x y zero z
  obtain ⟨b, hb⟩ := span (L z).val (L z).property
  have hz : z = ∑ j, b j • a j := by
    apply L.injective
    rw [map_sum]
    apply Subtype.ext
    simp only [map_smul, a, LinearEquiv.apply_symm_apply, coe_sum, coe_smul_of_tower, hb]
  rw [hz]
  let ev : Four →ₗ[ℝ] ℝ := {
    toFun q := cubic q x y
    map_add' := by intros; simp [cubic]; ring
    map_smul' := by intros; simp [cubic]; ring }
  change ev _ = _
  have zero' (j) : ev (a j) = 0 := zero j
  simp [map_sum, zero']

end
end Max.Hypotheses.PolyMax.Spatial
