import Mhd.Kyp.Hall.Locality.DualSpectrum

/-!
# Stationary tests for two real blocks

A finite collection of weighted tests gives row vectors in a Euclidean
space. Tests on opposite blocks are supported on disjoint coordinates.
This turns the condition of zero storage variation into the symmetry
needed for the real spectral decomposition.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Dual
noncomputable section

open scoped RealInnerProductSpace
open Matrix

variable {α β i j ι : Type} [Fintype α] [Fintype β] [Fintype ι]

/-- Diagonal supply with arbitrary real coefficients. -/
def cost (p x : α → ℝ) : ℝ := ∑ k, p k * (x k)^2

private def row (w a : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k => Real.sqrt (w k) * a k

private def mix (w : ι → ℝ) (x : ι → α → ℝ) (u : EuclideanSpace ℝ ι) : α → ℝ :=
  fun a => ⟪u,row w (fun k => x k a)⟫

private theorem row_inner {w : ι → ℝ} (hw : ∀ k, 0 < w k) (a b : ι → ℝ) :
    ⟪row w a,row w b⟫ = ∑ k, w k * (a k * b k) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [row,WithLp.ofLp_toLp,Real.inner_apply]
  rw [show Real.sqrt (w k) * a k * (Real.sqrt (w k) * b k) =
    (Real.sqrt (w k))^2 * (a k * b k) by ring,Real.sq_sqrt (hw k).le]

private theorem mix_apply (w : ι → ℝ) (x : ι → α → ℝ) (u : EuclideanSpace ℝ ι)
    (A : Matrix i α ℝ) (a : i) :
    ⟪u,row w (fun k => (A *ᵥ x k) a)⟫ = (A *ᵥ mix w x u) a := by
  have h : row w (fun k => (A *ᵥ x k) a) =
      ∑ b, A a b • row w (fun k => x k b) := by
    ext k
    simp only [row,WithLp.ofLp_toLp,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,
      Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [h,inner_sum]
  simp [inner_smul_right,mulVec,dotProduct,mix]

private theorem mix_cost {κ : Type} [Fintype κ] {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    {e : κ → EuclideanSpace ℝ ι} (he : ∀ x, ∑ k, ⟪e k,x⟫ ^ 2 = ‖x‖ ^ 2)
    (p : α → ℝ) (x : ι → α → ℝ) :
    ∑ k, cost p (mix w x (e k)) = ∑ k, w k * cost p (x k) := by
  unfold cost mix
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,he,← real_inner_self_eq_norm_sq,row_inner hw]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem mix_ne {κ : Type} [Fintype κ] {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    {e : κ → EuclideanSpace ℝ ι} (he : ∀ x, ∑ k, ⟪e k,x⟫ ^ 2 = ‖x‖ ^ 2)
    {x : ι → α → ℝ} {k : ι} (hx : x k ≠ 0) : ∃ t, mix w x (e t) ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hx
  by_contra! hm
  have h0 : row w (fun u => x u a) = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← he]
    apply Finset.sum_eq_zero
    intro t _
    exact sq_eq_zero_iff.mpr (congrFun (hm t) a)
  have hz := congrArg (fun v : EuclideanSpace ℝ ι => v k) h0
  exact (mul_ne_zero (Real.sqrt_pos.mpr (hw k)).ne' ha) hz

variable (A : Matrix i α ℝ) (B : Matrix j α ℝ) (C : Matrix i β ℝ) (D : Matrix j β ℝ)
  (p : α → ℝ) (q : β → ℝ)

/-- The storage coefficient of an individual test. -/
def variation (x : α → ℝ) (y : β → ℝ) (t : i × j) : ℝ :=
  (A *ᵥ x) t.1 * (B *ᵥ x) t.2 + (C *ᵥ y) t.1 * (D *ᵥ y) t.2

private theorem orthogonal_rows {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (x : ι → α → ℝ) (y : ι → β → ℝ) (hxy : ∀ k, x k = 0 ∨ y k = 0)
    (a b : i) :
    ⟪row w (fun k => (A *ᵥ x k) a),row w (fun k => (C *ᵥ y k) b)⟫ = 0 := by
  rw [row_inner hw]
  apply Finset.sum_eq_zero
  intro k _
  rcases hxy k with h|h <;> simp [h]

/-- A nontrivial stationary family of tests has positive total cost. -/
theorem stationary
    (h : ∀ (x : α → ℝ) (y : β → ℝ) (w : ℝ), B *ᵥ x = w • (D *ᵥ y) →
      C *ᵥ y = (-w) • (A *ᵥ x) → (x ≠ 0 ∨ y ≠ 0) → 0 < cost p x + cost q y)
    (hinf : ∀ (x : α → ℝ) (y : β → ℝ), A *ᵥ x = 0 → D *ᵥ y = 0 →
      (x ≠ 0 ∨ y ≠ 0) → 0 < cost p x + cost q y)
    (w : ι → ℝ) (hw : ∀ k, 0 < w k) (x : ι → α → ℝ) (y : ι → β → ℝ)
    (hxy : ∀ k, x k = 0 ∨ y k = 0) (hne : ∃ k, x k ≠ 0 ∨ y k ≠ 0)
    (hs : ∀ t, ∑ k, w k * variation A B C D (x k) (y k) t = 0) :
    0 < ∑ k, w k * (cost p (x k) + cost q (y k)) := by
  -- The relative minus sign changes the stationary cross identity into symmetry.
  let v : i ⊕ j → EuclideanSpace ℝ ι := Sum.elim
    (fun a => row w fun k => (A *ᵥ x k) a) (fun b => row w fun k => (D *ᵥ y k) b)
  let z : i ⊕ j → EuclideanSpace ℝ ι := Sum.elim
    (fun a => -row w fun k => (C *ᵥ y k) a) (fun b => row w fun k => (B *ᵥ x k) b)
  have cross (a : i) (b : j) : ⟪v (.inl a),z (.inr b)⟫ = ⟪z (.inl a),v (.inr b)⟫ := by
    simp only [v,z,Sum.elim_inl,Sum.elim_inr,inner_neg_left,row_inner hw]
    rw [← add_eq_zero_iff_eq_neg,← Finset.sum_add_distrib]
    simp_rw [← mul_add]
    exact hs (a,b)
  have symm : ∀ a b, ⟪v a,z b⟫ = ⟪z a,v b⟫ := by
    rintro (a|a) (b|b)
    · simp only [v,z,Sum.elim_inl,inner_neg_right,inner_neg_left]
      rw [orthogonal_rows A C hw x y hxy,real_inner_comm,orthogonal_rows A C hw x y hxy]
    · exact cross a b
    · rw [real_inner_comm,← cross,real_inner_comm]
    simp only [v,z,Sum.elim_inr]
    rw [real_inner_comm,orthogonal_rows B D hw x y hxy,orthogonal_rows B D hw x y hxy]
  obtain ⟨κ,_,e,he,heig⟩ := spectrum v z symm
  have pos (t : κ) (ht : mix w x (e t) ≠ 0 ∨ mix w y (e t) ≠ 0) :
      0 < cost p (mix w x (e t)) + cost q (mix w y (e t)) := by
    rcases heig t with h0|⟨r,hr⟩
    · exact hinf _ _ (funext fun a => by rw [← mix_apply]; exact h0 (.inl a))
        (funext fun b => by rw [← mix_apply]; exact h0 (.inr b)) ht
    apply h _ _ r _ _ ht
    · funext b
      rw [Pi.smul_apply,smul_eq_mul,← mix_apply,← mix_apply]
      exact hr (.inr b)
    funext a
    have ha := hr (.inl a)
    simp only [v,z,Sum.elim_inl,inner_neg_right,mix_apply] at ha
    rw [Pi.smul_apply,smul_eq_mul,neg_mul,← ha,neg_neg]
  -- Parseval preserves total cost, and at least one mixed pair remains nonzero.
  simp_rw [mul_add,Finset.sum_add_distrib,← mix_cost hw he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_pos'
  · intro t _
    by_cases ht : mix w x (e t) ≠ 0 ∨ mix w y (e t) ≠ 0
    · exact (pos t ht).le
    push Not at ht
    simp [ht.1,ht.2,cost]
  obtain ⟨k,hk|hk⟩ := hne
  · obtain ⟨t,ht⟩ := mix_ne hw he hk
    exact ⟨t,Finset.mem_univ _,pos t (.inl ht)⟩
  obtain ⟨t,ht⟩ := mix_ne hw he hk
  exact ⟨t,Finset.mem_univ _,pos t (.inr ht)⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Dual
