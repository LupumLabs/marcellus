import Max.Hypotheses.Electrostatics.KernelJetsRadial

/-! # Supported degree-eight rules and five-contact profiles -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

open JetControl Cubic
set_option autoImplicit false
noncomputable section

/-- A finite rule at physical radius `r` and squared width `s`. -/
def SupportedRule (r s : ℝ) : Prop :=
  ∃ (m n : ℕ) (x : Fin m → UnitNode Ambient) (y : Fin n → UnitNode Ambient)
    (w : Fin m → ℝ) (v : Fin n → ℝ), TwoRadius x y w v r 8 ∧
    (∀ i, 0 < w i → xy (x i).val = 0 ∨ (x i).val 2 ^ 2 ≤ s) ∧
    (∀ i, 0 < v i → (y i).val 2 ^ 2 = 1 ∨ (y i).val 2 ^ 2 ≤ s)

/-- At squared radius `q`, only two meridians, the equator, edge and pole can carry mass.
The longitude coordinates `u` and `v` are values of R. -/
def OcticProfile.Contacts (c : OcticProfile) (q s x y u v : ℝ) : Prop :=
  ∀ {t a : ℝ}, 0 ≤ t → t ≤ 1 → -(1-t)^2 ≤ a → a ≤ (1-t)^2 →
    (a = (1-t)^2 ∨ t ≤ s → 0 ≤ c.value 1 t a ∧
      (c.value 1 t a = 0 → (t = x ∨ t = y) ∧ a = (1-t)^2 ∨ t = 0 ∧ a = u)) ∧
    (t = 1 ∨ t ≤ s → 0 ≤ c.value q t a ∧
      (c.value q t a = 0 → t = 1 ∧ a = 0 ∨ t = s ∧ a = v))

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
