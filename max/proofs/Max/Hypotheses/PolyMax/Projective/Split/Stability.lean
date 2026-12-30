import Max.Hypotheses.PolyMax.Projective.Split.Path

/-! # Uniform isolation along the path to the power model -/

namespace Max.Hypotheses.PolyMax.Projective.Split

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n b : ℕ} {d w c : Fin n → ℝ} {r : Fin b → ℝ}
  {y z a : Fin b → ℂ} {l : Fin b → ℕ} {ε δ : ℝ}

private theorem late (hn : NoPole d y)
    (pos : ∀ i, 0 < l i) (ord : ∀ i, Order d w (z i) (l i))
    (hz : NoPole d z) {t : ℝ}
    (good : ∀ i, ((1-t : ℝ) : ℂ) * residual d w (z i) (l i) (y i) +
        (t : ℂ) * moment d w (z i) (l i) ≠ 0)
    (eq : (1-t) • system d w 0 y + t • model z (leading d w z l) l 0 y = 0) :
    y = z := by
  funext i
  have e := congrFun eq i
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,Complex.real_smul,
    system,weights_zero,expansion (hz i) (hn i) (ord i).1,model,leading,
    Complex.ofReal_zero,zero_pow (pos i).ne',sub_zero,Pi.zero_apply] at e
  have zero : (z i-y i)^l i * (((1-t : ℝ) : ℂ) * residual d w (z i) (l i) (y i) +
        (t : ℂ) * moment d w (z i) (l i)) = 0 := by
    linear_combination e
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp zero).resolve_right
    (good i)))).symm

theorem path_isolated (hz : NoPole d z) (pos : ∀ i, 0 < l i)
    (ord : ∀ i, Order d w (z i) (l i))
    (iso : ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
      system d (thaw d w (t • r) z) (t • r) y = 0 → y = z) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
      path d w r z l ((0,0),t,y) = 0 → y = z := by
  filter_upwards [iso, residual_nonzero hz ord, (noPole_open d).mem_nhds hz] with y hy good hn
  intro t _ eq
  rcases le_total (2*t) 1 with lo|hi
  · have he : fast t = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr lo)
    apply hy (slow t) ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    simpa only [path,he,zero_smul,smul_zero,sub_zero,add_zero,one_smul] using eq
  have hs : slow t = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hi)
  have flat : thaw d w (0 : Fin b → ℝ) z = w := by ext; simp [thaw,factor]
  refine late hn pos ord hz (good (fast t)
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) ?_
  simpa only [path,hs,zero_smul,add_zero,flat] using eq

/-- The local unsigned degree is the product of the frozen orders. -/
theorem nearby (hz : NoPole d z) (pos : ∀ i, 0 < l i)
    (ord : ∀ i, Order d (weights d c r z) (z i) (l i))
    (iso : ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
      system d (thaw d (weights d c r z) (t • r) z) (t • r) y = 0 → y = z) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ c' in 𝓝 c, ∀ S,
      LocalDegree.Positive (system d c' r) (ball z δ) S → S.card = ∏ i, l i := by
  let w := weights d c r z
  have h := LocalDegree.stable (F := path d w r z l)
    (fun t _ => path_smooth hz w r l t) (path_isolated hz pos ord iso)
  filter_upwards [h,self_mem_nhdsWithin] with δ hδ posδ
  obtain ⟨U,hu,V,hv,cover⟩ := mem_nhds_prod_iff.mp hδ
  obtain ⟨ε,hε,lt⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hv)
    (Ioo_mem_nhdsGT (show 0 < δ from posδ)))
  have lead : ∀ i, leading d w z l i ≠ 0 := fun i => (ord i).2
  obtain ⟨T,roots,num⟩ := model_count z pos lead lt.1 lt.2
  have near : ∀ᶠ c' in 𝓝 c, c'-c ∈ U := by
    have e := (continuous_id.sub (continuous_const (y := c))).tendsto c
    exact (show Tendsto (fun c' => c'-c) (𝓝 c) (𝓝 0) by simpa using e).eventually hu
  filter_upwards [near] with c' h' S reg
  rw [← num]
  apply cover (show (c'-c,ε) ∈ U ×ˢ V from ⟨h',hε⟩) S T
  · simpa only [w,start hz] using reg
  · simpa only [finish] using roots

end
end Max.Hypotheses.PolyMax.Projective.Split
