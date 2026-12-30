import Max.Hypotheses.PolyMax.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! # A translated family on the original index set and a finite stencil

The extra strength correction is supported on the untranslated sites.
All sites in the j-th copy move by the same vector −t j v.
-/

namespace Max.Hypotheses.PolyMax.Shear

set_option autoImplicit false
noncomputable section

variable {n K : ℕ}

def sites (p : Fin n → Space) (K : ℕ) (t : ℝ) (v : Space)
    (r : Fin (n*(K+1))) : Space :=
  let a := finProdFinEquiv.symm r
  p a.1 - (t * (a.2 : ℝ)) • v

def strengths (q e : Fin n → ℝ) (w : Fin (K+1) → ℝ) (m t : ℝ)
    (r : Fin (n*(K+1))) : ℝ :=
  let a := finProdFinEquiv.symm r
  q a.1 * w a.2 + if a.2 = 0 then m * t^(K+1) * e a.1 else 0

@[simp] theorem sites_apply (p : Fin n → Space) (K : ℕ) (t : ℝ) (v : Space)
    (i : Fin n) (j : Fin (K+1)) :
    sites p K t v (finProdFinEquiv (i,j)) = p i - (t * (j : ℝ)) • v := by
  simp only [sites,Equiv.symm_apply_apply]

@[simp] theorem strengths_apply (q e : Fin n → ℝ) (w : Fin (K+1) → ℝ) (m t : ℝ)
    (i : Fin n) (j : Fin (K+1)) :
    strengths q e w m t (finProdFinEquiv (i,j)) =
      q i * w j + if j = 0 then m * t^(K+1) * e i else 0 := by
  simp only [strengths,Equiv.symm_apply_apply]

end
end Max.Hypotheses.PolyMax.Shear
