import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHoles

/-! # A projective zero count on an annulus of arbitrary aspect ratio

Removing 2k zeros and multiplying by z^k forces growth by a factor
at least (25/18)^k on one of two fixed pairs of circles. No sum over
intervening shells is necessary. Both tests are homogeneous in f.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDoubling

open RayPruneSectionHoles Set

set_option autoImplicit false
noncomputable section

variable {f g : ℂ → ℂ} {S : Finset ℂ} {r R ρ : ℝ} {k : ℕ} {z y : ℂ}

theorem ratio (card : S.card = 2*k) (zp : 0 < ‖z‖) (rp : 0 < ρ)
    (scale : ‖z‖ * ρ^2 * (25/18) = ‖y‖)
    (product_le : ∀ u ∈ S, ‖y-u‖ ≤ ρ * ‖z-u‖)
    (eq : ∀ v, ‖g v‖ * product S v = ‖v‖^k * ‖f v‖)
    (maximal : ‖g y‖ ≤ ‖g z‖) : (25/18)^k * ‖f y‖ ≤ ‖f z‖ := by
  have low : product S y ≤ ρ^(2*k) * product S z := by
    unfold product
    rw [← card,← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) product_le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (‖z‖ * ρ^2)^k)
  calc
    _ = ‖y‖^k * ‖f y‖ := by rw [← scale,mul_pow]; ring
    _ = ‖g y‖ * product S y := (eq y).symm
    _ ≤ ‖g z‖ * (ρ^(2*k) * product S z) :=
      mul_le_mul maximal low (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    _ = ρ^(2*k) * (‖z‖^k * ‖f z‖) := by rw [← eq z]; ring
    _ = _ := by rw [pow_mul,mul_pow]; ring

theorem inward (a : ‖z‖ = r/16) (b : ‖y‖ = r/8)
    {u : ℂ} (lo : r ≤ ‖u‖) : ‖y-u‖ ≤ 6/5 * ‖z-u‖ := by
  have h := norm_sub_norm_le u z
  rw [norm_sub_rev] at h
  linarith only [h,a,b,lo,norm_sub_le y u]

theorem outward (a : ‖z‖ = 16*R) (b : ‖y‖ = 8*R)
    {u : ℂ} (hi : ‖u‖ ≤ R) : ‖y-u‖ ≤ 3/5 * ‖z-u‖ := by
  linarith only [a,b,hi,norm_sub_norm_le z u,norm_sub_le y u]

def Surge (f : ℂ → ℂ) (r R : ℝ) (k : ℕ) :=
  ∃ z : ℂ, ‖z‖ = R ∧ ∀ y : ℂ, ‖y‖ = r → (25/18)^k * ‖f y‖ ≤ ‖f z‖

theorem growth (card : S.card = 2*k) (rp : 0 < r) (le : r ≤ R)
    (smooth : DifferentiableOn ℂ f (ringSet r R))
    (inside : ∀ z ∈ S, ‖z‖ ∈ Icc r R) (root : ∀ z ∈ S, f z = 0) :
    Surge f (r/8) (r/16) k ∨ Surge f (8*R) (16*R) k := by
  obtain ⟨g,eq,z,edge,top⟩ := maximum k rp le smooth inside root
  rcases edge with a|a
  · refine .inl ⟨z,a,fun y hy => ?_⟩
    apply ratio card (show 0 < ‖z‖ by linarith) (by norm_num : (0:ℝ) < 6/5)
      (by linarith only [a,hy]) (fun u hu => inward a hy (inside u hu).1) eq
    exact top y (show ‖y‖ ∈ Icc (r/16) (16*R) by constructor <;> linarith)
  refine .inr ⟨z,a,fun y hy => ?_⟩
  apply ratio card (show 0 < ‖z‖ by linarith) (by norm_num : (0:ℝ) < 3/5)
    (by linarith only [a,hy]) (fun u hu => outward a hy (inside u hu).2) eq
  exact top y (show ‖y‖ ∈ Icc (r/16) (16*R) by constructor <;> linarith)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDoubling
