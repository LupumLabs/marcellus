import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Navier.WeightedBarycentric

noncomputable section

abbrev Slope := EuclideanSpace ℝ (Fin 2)

private theorem line_first {U : Set Slope} {f : Slope → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x y : Slope} {t : ℝ}
    (ht : AffineMap.lineMap x y t ∈ U) :
    HasDerivAt (f ∘ AffineMap.lineMap x y)
      (fderiv ℝ f (AffineMap.lineMap x y t) (y - x)) t := by
  exact ((hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t))

/-- The full second derivative of a scalar restriction to a segment. -/
theorem line_second {U : Set Slope} {f : Slope → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x y : Slope} {t : ℝ}
    (ht : AffineMap.lineMap x y t ∈ U) :
    iteratedDeriv 2 (f ∘ AffineMap.lineMap x y) t =
      fderiv ℝ (fderiv ℝ f) (AffineMap.lineMap x y t) (y - x) (y - x) := by
  let l : ℝ → Slope := AffineMap.lineMap x y
  have hopen : IsOpen (l ⁻¹' U) := hU.preimage (AffineMap.contDiff_lineMap x y (n := 2)).continuous
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hclm : HasDerivAt (fderiv ℝ f ∘ l)
      (fderiv ℝ (fderiv ℝ f) (l t) (y - x)) t :=
    ((hfd.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t))
  have heq : deriv (f ∘ l) =ᶠ[nhds t] (fun u => fderiv ℝ f (l u) (y - x)) := by
    filter_upwards [hopen.mem_nhds ht] with u hu
    exact (line_first hU hf hu).deriv
  have hsecond : HasDerivAt (fun u => fderiv ℝ f (l u) (y - x))
      (fderiv ℝ (fderiv ℝ f) (l t) (y - x) (y - x)) t := by
    simpa only [Function.comp_apply, map_zero, add_zero] using
      hclm.clm_apply (hasDerivAt_const t (y - x))
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  exact heq.deriv_eq.trans hsecond.deriv

/-- A Hessian bound on the convex support gives the sharp first-order remainder. -/
theorem sharp_response {K U : Set Slope} {f : Slope → ℝ} {H : ℝ}
    (hK : Convex ℝ K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    {x y : Slope} (hx : x ∈ K) (hy : y ∈ K) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ (H / 2) * ‖y - x‖ ^ 2 := by
  let l : ℝ → Slope := AffineMap.lineMap x y
  let g : ℝ → ℝ := f ∘ l
  have hopen : IsOpen (l ⁻¹' U) := hU.preimage (AffineMap.contDiff_lineMap x y (n := 2)).continuous
  have hgU : ContDiffOn ℝ 2 g (l ⁻¹' U) :=
    hf.comp (AffineMap.contDiff_lineMap x y).contDiffOn (fun _ ht => ht)
  have hmaps : Set.MapsTo l (Set.uIcc (0 : ℝ) 1) U := by
    intro t ht
    exact hKU (hK.lineMap_mem hx hy (by simpa using ht))
  have hg : ContDiffOn ℝ 2 g (Set.uIcc (0 : ℝ) 1) :=
    hf.comp (AffineMap.contDiff_lineMap x y).contDiffOn hmaps
  have h0 : l 0 ∈ U := by simpa [l] using hKU hx
  have hfirst : iteratedDerivWithin 1 g (Set.uIcc 0 1) 0 = fderiv ℝ f x (y - x) := by
    rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num))
        ((hgU.contDiffAt (hopen.mem_nhds h0)).of_le (by norm_num)) (by constructor <;> norm_num),
      iteratedDeriv_one]
    simpa [g, l] using (line_first hU hf h0).deriv
  have hpoly : taylorWithinEval g 1 (Set.uIcc 0 1) 0 1 = f x + fderiv ℝ f x (y - x) := by
    rw [taylorWithinEval_succ g 0, hfirst]
    simp [g, l]
  obtain ⟨t, ht, hremainder⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (n := 1)
      (x₀ := 0) (x := 1) (by norm_num) hg
  have htI : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa using ht
  have htK : l t ∈ K := hK.lineMap_mem hx hy ⟨htI.1.le, htI.2.le⟩
  have htU : l t ∈ U := hKU htK
  have hbound : |iteratedDeriv 2 g t| ≤ H * ‖y - x‖ ^ 2 := by
    rw [show g = f ∘ AffineMap.lineMap x y from rfl, line_second hU hf htU, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (l t)‖ * ‖y - x‖ * ‖y - x‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ H * ‖y - x‖ * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hH (l t) htK) (norm_nonneg _)) (norm_nonneg _)
      _ = H * ‖y - x‖ ^ 2 := by ring
  have hr : f y - (f x + fderiv ℝ f x (y - x)) = iteratedDeriv 2 g t / 2 := by
    rw [hpoly] at hremainder
    simpa [g, l, Nat.factorial] using hremainder
  calc
    |f y - f x - fderiv ℝ f x (y - x)| = |f y - (f x + fderiv ℝ f x (y - x))| := by
      congr 1; ring
    _ = |iteratedDeriv 2 g t| / 2 := by rw [hr, abs_div]; norm_num
    _ ≤ (H * ‖y - x‖ ^ 2) / 2 := div_le_div_of_nonneg_right hbound (by norm_num)
    _ = (H / 2) * ‖y - x‖ ^ 2 := by ring


end
end Navier.WeightedBarycentric
