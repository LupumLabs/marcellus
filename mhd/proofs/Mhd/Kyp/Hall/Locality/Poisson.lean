import Mhd.Kyp.Hall.Locality.Green
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The constrained Poisson inverse on two parity cycles

A positive lower singular-value estimate makes the centered difference
invertible on the balanced fields. We extend that inverse linearly and
take its negative square. All identities involving this extension are
restricted to balanced inputs.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Matrix Mhd.HallCycle

variable {m : ℕ}

private def balancedSpace (m : ℕ) : Submodule ℝ (Field m) where
  carrier := {f | Balanced f}
  zero_mem' := by intro p; simp
  add_mem' := by
    intro f g hf hg p
    change Balanced f at hf
    change Balanced g at hg
    have he : ∀ i : Fin (2*m), (if i.val % 2 = p then (f + g) i else 0) =
        (if i.val % 2 = p then f i else 0) + (if i.val % 2 = p then g i else 0) := by
      intro i
      split <;> simp
    simp_rw [he, Finset.sum_add_distrib, hf p, hg p, add_zero]
  smul_mem' := by
    intro a f hf p
    change Balanced f at hf
    simpa [Finset.mul_sum, mul_ite] using congrArg (a * ·) (hf p)

variable [NeZero (2*m)]

/-- The centered difference is a contraction in the unweighted field norm. -/
theorem centered_difference_contraction (f : Field m) : C f ⬝ᵥ C f ≤ f ⬝ᵥ f := by
  have hs (k : Fin (2*m)) : ∑ i, f (i+k) * f (i+k) = f ⬝ᵥ f :=
    Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ i, (f (i+1) * f (i+1) + f (i + -1) * f (i + -1)) / 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [C, ← sub_eq_add_neg]
      linarith only [sq_nonneg (f (i+1) + f (i-1))]
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hs, hs]; ring

private def balancedDifference (m : ℕ) [NeZero (2*m)] :
    balancedSpace m →ₗ[ℝ] balancedSpace m where
  toFun f := ⟨C (f : Field m), balanced_centered_difference (f : Field m)⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    change C ((f : Field m) + (g : Field m)) = C f + C g
    funext i
    simp [C]
    ring
  map_smul' := by
    intro a f
    apply Subtype.ext
    change C (a • (f : Field m)) = a • C f
    funext i
    simp [C]
    ring

private theorem difference_inverse {r : ℝ} (hr : 0 < r)
    (hp : ∀ f : Field m, Balanced f → r^2 * (f ⬝ᵥ f) ≤ C f ⬝ᵥ C f) :
    ∃ Y : Field m →ₗ[ℝ] Field m, ∀ f : Field m, Balanced f →
      Balanced (Y f) ∧ C (Y f) = f := by
  let V := balancedSpace m
  let D := balancedDifference m
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hz : C (f : Field m) = 0 := congrArg Subtype.val hf
    have h := hp f f.property
    rw [hz, zero_dotProduct] at h
    have hr2 : 0 < r^2 := by positivity
    apply Subtype.ext
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right h hr2)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  let e := LinearEquiv.ofInjectiveEndo D hinj
  obtain ⟨Y, hY⟩ := (V.subtype.comp e.symm.toLinearMap).exists_extend
  refine ⟨Y, fun f hf => ?_⟩
  let v : V := ⟨f, hf⟩
  have he : Y f = (e.symm v : Field m) := DFunLike.congr_fun hY v
  rw [he]
  exact ⟨(e.symm v).property, congrArg Subtype.val (e.apply_symm_apply v)⟩

/-- An inverse of the negative second difference on balanced fields
has all the required adjoint identities and quantitative bounds. -/
theorem green_of_solve {Z : Field m →ₗ[ℝ] Field m} {r : ℝ}
    (hp : ∀ f : Field m, Balanced f → r^2 * (f ⬝ᵥ f) ≤ C f ⬝ᵥ C f)
    (hb : ∀ {f}, Balanced f → Balanced (Z f))
    (hs : ∀ {f}, Balanced f → C (C (Z f)) = -f) : Green Z r := by
  have pairing (f : Field m) {g : Field m} (hg : Balanced g) :
      Z f ⬝ᵥ g = C (Z f) ⬝ᵥ C (Z g) := by
    have h := C_skew (Z f) (C (Z g))
    rw [hs hg, dotProduct_neg] at h
    exact neg_injective h
  have grad {f : Field m} (hf : Balanced f) :
      r^2 * (C (Z f) ⬝ᵥ C (Z f)) ≤ f ⬝ᵥ f := by
    have h := hp (C (Z f)) (balanced_centered_difference _)
    rwa [hs hf, neg_dotProduct, dotProduct_neg, neg_neg] at h
  have inv {f : Field m} (hf : Balanced f) : r^4 * (Z f ⬝ᵥ Z f) ≤ f ⬝ᵥ f := by
    calc
      _ = r^2 * (r^2 * (Z f ⬝ᵥ Z f)) := by ring
      _ ≤ r^2 * (C (Z f) ⬝ᵥ C (Z f)) :=
        mul_le_mul_of_nonneg_left (hp (Z f) (hb hf)) (sq_nonneg _)
      _ ≤ _ := grad hf
  refine ⟨hb, fun {_} _ => balanced_centered_difference _, hs, ?_, ?_, inv, grad, ?_⟩
  · intro f g hf hg
    rw [pairing f hg, dotProduct_comm f, pairing g hf, dotProduct_comm]
  · intro f g hf hg
    have h := C_skew (C (Z f)) (C (Z g))
    rw [hs hf, hs hg, dotProduct_neg, neg_dotProduct, neg_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  · intro f hf
    have h := centered_difference_contraction (C (Z f))
    rw [hs hf, neg_dotProduct, dotProduct_neg, neg_neg, ← pairing f hf] at h
    have hnn : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (inv hf)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm f (Z f)]
    linarith only [h, hnn]

/-- Any positive lower singular-value bound on balanced inputs gives a
linear parity Poisson solver with the estimates needed for storage. -/
theorem green_exists {r : ℝ} (hr : 0 < r)
    (hp : ∀ f : Field m, Balanced f → r^2 * (f ⬝ᵥ f) ≤ C f ⬝ᵥ C f) :
    ∃ Z : Field m →ₗ[ℝ] Field m, Green Z r := by
  obtain ⟨Y, hY⟩ := difference_inverse hr hp
  have hneg (f : Field m) : C (-f) = -C f := by
    funext i
    simp [C]
    ring
  refine ⟨-(Y.comp Y), green_of_solve hp ?_ ?_⟩
  · intro f hf
    exact (balancedSpace m).neg_mem (show Y (Y f) ∈ balancedSpace m from
      (hY _ (hY f hf).1).1)
  intro f hf
  change C (C (-(Y (Y f)))) = -f
  rw [hneg, (hY _ (hY f hf).1).2, hneg, (hY f hf).2]

end
end Mhd.Kyp.Hall.Model.Cycle
