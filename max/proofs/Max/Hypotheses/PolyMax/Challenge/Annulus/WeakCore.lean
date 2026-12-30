import Max.Hypotheses.PolyMax.Challenge.Annulus.Grid
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Rate

/-! # Polynomial Maxwell for a logarithmic core and a weak tail -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

open Annulus.WeakCore

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n}
  {T : Finset (Fin n)} {M : ℝ}

/-- In the challenge convention. The geometry and charge gap replace
any requirement on the conditioning of individual equilibria. -/
theorem weak_core_polynomial (scale : Scale p o M) (gap : Gap q o T (2*M))
    (size : 2^T.card ≤ n^d)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).encard ≤ (55296000 * n^(4+d) : ℕ) :=
  (encard_mono (le_isolated _ (fun x hx => ⟨hx,reg x hx⟩))).trans
    (Annulus.WeakCore.polynomial scale gap size)

namespace Grid

variable {b : Fin n → Fin 3 → ℤ} {H : ℝ}

theorem weak_core_scale (hn : 4 ≤ n) (gp : GeneralPosition (latticeSite ∘ b))
    (size : (n:ℝ) ≤ H) (coords : ∀ i j, |(b i j : ℝ)| ≤ H) (o : Fin n) :
    Scale (latticeSite ∘ b) o (H^50) := by
  have hH : 2 ≤ H := (by exact_mod_cast (show 2 ≤ n by omega) : (2:ℝ) ≤ n).trans size
  have big : 8 ≤ H^50 := (by norm_num : (8:ℝ) ≤ 2^50).trans (by gcongr)
  exact ⟨big,size.trans (le_self_pow₀ (by linarith) (by decide)),
    fun i => (Annulus.Integer.site_norm hH coords i).trans
      (pow_le_pow_right₀ (by linarith) (by decide)),(margin hn gp hH coords).marked o⟩

/-- No independent upper bound on grid height or charge magnitudes. -/
theorem weak_core (hn : 4 ≤ n) (gp : GeneralPosition (latticeSite ∘ b))
    (size : (n:ℝ) ≤ H) (coords : ∀ i j, |(b i j : ℝ)| ≤ H)
    (gap : Gap q o T (2*H^50)) :
    (nondegenerateEquilibria q (latticeSite ∘ b)).encard ≤ (budget n T.card / 2 : ℕ) :=
  (encard_mono (le_isolated _ (Subset.refl _))).trans
    (Annulus.WeakCore.bound (weak_core_scale hn gp size coords o) gap)

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
