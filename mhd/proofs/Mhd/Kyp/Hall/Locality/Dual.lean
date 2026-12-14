import Mhd.Kyp.Hall.Locality.DualCovariance
import Mhd.Kyp.Hall.Locality.DualSeparation

/-!
# A strict real two-block KYP theorem

Let the two states be A x and D y, with velocities C y and B x,
respectively. Inputs can be included among the columns of x and y.
Strict positivity on all finite harmonics and on the joint state kernel
is equivalent to a single rectangular storage matrix making both
blocks positive definite. No rank or controllability condition is used.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Dual
noncomputable section

open Matrix

variable {α β i j : Type} [Fintype α] [Fintype β] [Fintype i] [Fintype j]

private theorem represent (f : (i × j → ℝ) →ₗ[ℝ] ℝ) :
    ∃ S : Matrix i j ℝ, ∀ (a c : i → ℝ) (b d : j → ℝ),
      f (fun t => a t.1 * b t.2 + c t.1 * d t.2) =
        a ⬝ᵥ (S *ᵥ b) + c ⬝ᵥ (S *ᵥ d) := by
  classical
  let S : Matrix i j ℝ := Matrix.of fun u v => f (Pi.single (u,v) 1)
  have expand (g : i × j → ℝ) : f g = ∑ t, g t * S t.1 t.2 := by
    have he : (∑ t, g t • (Pi.single t 1 : i × j → ℝ)) = g := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [← he,map_sum]
    simp [S]
  refine ⟨S,fun a c b d => ?_⟩
  rw [expand,Fintype.sum_prod_type]
  simp only [dotProduct,mulVec,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem scale_pos (A : Matrix i α ℝ) (B : Matrix j α ℝ)
    (S : Matrix i j ℝ) (p : α → ℝ)
    (h : ∀ x, ‖x‖ = 1 → 0 < cost p x + (A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ x)))
    (x : α → ℝ) (hx : x ≠ 0) :
    0 < cost p x + (A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ x)) := by
  let r := ‖x‖⁻¹
  have hc : cost p (r • x) = r^2 * cost p x := by
    simp only [cost,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hp := h (r • x) (norm_smul_inv_norm hx)
  rw [hc,mulVec_smul,mulVec_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc r r,← sq,← mul_add] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

variable (A : Matrix i α ℝ) (B : Matrix j α ℝ) (C : Matrix i β ℝ) (D : Matrix j β ℝ)
  (p : α → ℝ) (q : β → ℝ)

/-- Sufficiency of the real harmonic tests, including infinite frequency. -/
theorem strict
    (h : ∀ (x : α → ℝ) (y : β → ℝ) (w : ℝ), B *ᵥ x = w • (D *ᵥ y) →
      C *ᵥ y = (-w) • (A *ᵥ x) → (x ≠ 0 ∨ y ≠ 0) → 0 < cost p x + cost q y)
    (hinf : ∀ (x : α → ℝ) (y : β → ℝ), A *ᵥ x = 0 → D *ᵥ y = 0 →
      (x ≠ 0 ∨ y ≠ 0) → 0 < cost p x + cost q y) :
    ∃ S : Matrix i j ℝ, ∀ (x : α → ℝ) (y : β → ℝ), (x ≠ 0 ∨ y ≠ 0) →
      0 < cost p x + cost q y +
        ((A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ x)) + (C *ᵥ y) ⬝ᵥ (S *ᵥ (D *ᵥ y))) := by
  -- Axis tests keep the two families of state rows orthogonal in the dual.
  let axes : Set ((α → ℝ) × (β → ℝ)) :=
    Metric.sphere 0 1 ∩ ({t | t.1 = 0} ∪ {t | t.2 = 0})
  let test := fun t : (α → ℝ) × (β → ℝ) =>
    (variation A B C D t.1 t.2,cost p t.1 + cost q t.2)
  have compact : IsCompact (test '' axes) := by
    have closed : IsClosed ({t : (α → ℝ) × (β → ℝ) | t.1 = 0} ∪
        {t : (α → ℝ) × (β → ℝ) | t.2 = 0}) :=
      (isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const)
    apply ((isCompact_sphere (0 : (α → ℝ) × (β → ℝ)) 1).inter_right closed).image
    unfold test variation cost mulVec dotProduct
    fun_prop
  have dual : ∀ z ∈ convexHull ℝ (test '' axes), z.1 = 0 → 0 < z.2 := by
    intro z hz hz0
    obtain ⟨ι,_,a,w,ha,_,hw,hw',he⟩ := eq_pos_convex_span_of_mem_convexHull hz
    choose t ht hta using fun k => ha (Set.mem_range_self k)
    have htn : ∃ k, (t k).1 ≠ 0 ∨ (t k).2 ≠ 0 := by
      obtain ⟨k,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw' ▸ one_ne_zero : ∑ k, w k ≠ 0)
      refine ⟨k,?_⟩
      by_contra! hzero
      have hk := (ht k).1
      rw [show t k = 0 from Prod.ext hzero.1 hzero.2] at hk
      simp at hk
    rw [← he] at hz0 ⊢
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← hta] at hz0 ⊢
    apply stationary A B C D p q h hinf w hw (fun k => (t k).1) (fun k => (t k).2)
      (fun k => (ht k).2) htn
    intro u
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hz0 u
  obtain ⟨f,hf⟩ := separate compact dual
  obtain ⟨S,hS⟩ := represent f
  have hp (x : α → ℝ) (y : β → ℝ) (ht : (x,y) ∈ axes) :
      0 < cost p x + cost q y +
        ((A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ x)) + (C *ᵥ y) ⬝ᵥ (S *ᵥ (D *ᵥ y))) := by
    rw [← hS]
    exact hf _ (Set.mem_image_of_mem test ht)
  -- Each unit test scales quadratically. Add the two resulting block inequalities.
  have hx (x : α → ℝ) (hn : ‖x‖ = 1) :
      0 < cost p x + (A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ x)) := by
    simpa [cost] using hp x 0 ⟨by simp [Prod.norm_def,hn],Or.inr rfl⟩
  have hy (y : β → ℝ) (hn : ‖y‖ = 1) :
      0 < cost q y + (C *ᵥ y) ⬝ᵥ (S *ᵥ (D *ᵥ y)) := by
    simpa [cost] using hp 0 y ⟨by simp [Prod.norm_def,hn],Or.inl rfl⟩
  refine ⟨S,fun x y hn => ?_⟩
  by_cases h0 : x = 0
  · simpa [cost,h0] using scale_pos C D S q hy y (hn.resolve_left (not_not.mpr h0))
  by_cases h1 : y = 0
  · simpa [cost,h1] using scale_pos A B S p hx x h0
  rw [add_add_add_comm]
  exact add_pos (scale_pos A B S p hx x h0) (scale_pos C D S q hy y h1)

/-- Exact strict alternative for rectangular real blocks. -/
theorem strict_iff :
    (∃ S : Matrix i j ℝ, ∀ (x : α → ℝ) (y : β → ℝ), (x ≠ 0 ∨ y ≠ 0) →
      0 < cost p x + cost q y +
        ((A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ x)) + (C *ᵥ y) ⬝ᵥ (S *ᵥ (D *ᵥ y)))) ↔
    (∀ (x : α → ℝ) (y : β → ℝ) (w : ℝ), B *ᵥ x = w • (D *ᵥ y) →
      C *ᵥ y = (-w) • (A *ᵥ x) → (x ≠ 0 ∨ y ≠ 0) → 0 < cost p x + cost q y) ∧
    (∀ (x : α → ℝ) (y : β → ℝ), A *ᵥ x = 0 → D *ᵥ y = 0 →
      (x ≠ 0 ∨ y ≠ 0) → 0 < cost p x + cost q y) := by
  refine ⟨?_,fun h => strict A B C D p q h.1 h.2⟩
  rintro ⟨S,hS⟩
  constructor
  · intro x y r hb hc hn
    have hp := hS x y hn
    rw [hb,hc,mulVec_smul,dotProduct_smul,smul_dotProduct,neg_smul,add_neg_cancel,add_zero] at hp
    exact hp
  intro x y ha hd hn
  simpa [ha,hd] using hS x y hn

end
end Mhd.Kyp.Hall.Model.Cycle.Dual
