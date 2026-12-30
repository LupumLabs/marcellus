import Max.Hypotheses.PolyMax.Annulus.Survival.Support
import Max.Hypotheses.PolyMax.Annulus.Survival.Levels
import Max.Hypotheses.PolyMax.Annulus.Trace

/-! # A supported weight on the complex distance lift -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n m k B : ℕ} {X : ℝ} {o : Fin n} {p : Fin n → Space} {g : Blocks n m k}

/-- Subtracting the same anchor level keeps all deficits invariant. -/
def relative (X : ℝ) (o : Fin n) (r : Fin n → ℂ) (i : Fin n) :=
  level X r i - level X r o

theorem relative_flip (X : ℝ) (o : Fin n) (r : Fin n → ℂ) (s : Fin n → Bool) :
    relative X o (Path.flip s r) = relative X o r := by
  have eq (i : Fin n) : ‖Path.flip s r i‖ = ‖r i‖ := by
    cases h : s i <;> simp [Path.flip,h]
  funext i
  simp only [relative,level,eq]

private theorem relative_support {r : ℂ → Fin n → ℂ} {w : ℂ}
    (hx : 2 ≤ X) (nz : ∀ i, r w i ≠ 0)
    (an : ∀ i, AnalyticAt ℂ (fun z => r z i) w) (i : Fin n) :
    SupportedAt (fun z => relative X o (r z) i) w := by
  have pos := Real.log_pos (show 1 < X by linarith)
  have h := SupportedAt.log_norm (((an i).pow 2).div ((an o).pow 2) (pow_ne_zero _ (nz o)))
    (div_ne_zero (pow_ne_zero _ (nz i)) (pow_ne_zero _ (nz o)))
  refine (h.scale (inv_nonneg.mpr pos.le)).congr ?_
  filter_upwards [(an i).continuousAt.eventually_ne (nz i),
    (an o).continuousAt.eventually_ne (nz o)] with z hi ho
  change (Real.log X)⁻¹ * Real.log ‖r z i ^ 2 / r z o ^ 2‖ = _
  rw [norm_div,norm_pow,norm_pow,Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hi))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ho))]
  unfold relative level
  ring

namespace Blocks

open Lift

def Adapted (g : Blocks n m k) (p : Fin n → Space) (B : ℕ) (X : ℝ) (o : Fin n) : Prop :=
  ∀ (a : Fin n → ℂ) (z : Point n), system p a z = 0 →
    g.Valid B (relative X o (radii z)) (radii z)

def test (g : Blocks n m k) (B : ℕ) (X : ℝ) (o : Fin n) (z : Point n) :=
  g.value B (relative X o (radii z)) (radii z)

theorem Adapted.support (ok : g.Adapted p B X o) (hx : 2 ≤ X) :
    SupportedWeight p (g.test B X o) where
  nonneg _ := value_nonneg ..
  support {f w} analytic sol := by
    obtain ⟨a,eq⟩ := sol.self_of_nhds
    have an (i : Fin n) : AnalyticAt ℂ (fun z => radii (f z) i) w :=
      ((analyticAt_pi_iff.mp analytic) (.inr i)).inv (active eq i)
    apply Valid.supported (v := fun z => relative X o (radii (f z)))
      (r := fun z => radii (f z)) (ok a (f w) eq) (relative_support hx (nonzero eq) an)
    intro i j
    exact Complex.continuous_re.continuousAt.comp
      ((an _).continuousAt.div (an _).continuousAt (nonzero eq _))

end Blocks

end
end Max.Hypotheses.PolyMax.Annulus.Survival
