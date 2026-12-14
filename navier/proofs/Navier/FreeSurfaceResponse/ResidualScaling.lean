import Navier.FreeSurfaceResponse.ResidualCharge

/-! Exact common-denominator identities for the bounded integer evaluator.
Every original scalar is N/S. Coefficients carry L*S, and physical time is
D/S. These identities preserve the original parameters; they are not a PDE
coordinate conjugacy or a replacement by rounded modal matrices. -/

namespace Navier.FreeSurfaceResponse.ResidualScaling

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def basisScale : ℕ := 5040
def primitiveScale : ℕ := 27720
def momentScale : ℕ := 321253732800

theorem basisScale_positive : 0 < basisScale := by decide
theorem primitiveScale_positive : 0 < primitiveScale := by decide
theorem momentScale_positive : 0 < momentScale := by decide

theorem basis_denominator_divides :
    ∀ i : Fin 8, 2*((i.val+1)*(i.val+2)) ∣ basisScale := by decide

theorem primitive_denominator_divides :
    ∀ i : Fin 12, i.val+1 ∣ primitiveScale := by decide

/-- Time degree two and spatial degree eleven need denominators at most five
and twenty-three respectively. Their products all divide this one integer. -/
theorem moment_denominator_divides :
    ∀ i : Fin 5, ∀ j : Fin 23, (i.val+1)*(j.val+1) ∣ momentScale := by decide

theorem catalogue_divides : ∀ m : Fin 3, (![1,4,5] : Fin 3 → ℕ) m ∣ 20 := by decide

def poloidalDenominator (L D m Z H S P : ℚ) : ℚ := L*D*m*Z^2*H^3*S^5*P^2
def transverseDenominator (L D H S P : ℚ) : ℚ := L*D*H*S^7*P
def kinematicDenominator (L D S : ℚ) : ℚ := L*D*S
def chargeDenominator (L D U Z H S P M : ℚ) : ℚ := 2*L^2*D*20*U*Z^2*H^3*S^19*P^4*M

theorem poloidalFactor_scale (S H U Z m : ℚ) (s : S ≠ 0) (u : U ≠ 0) :
    2*(m*Z^2/S^2)*(H/S)^3/(U/S) + (m*Z^2/S^2)^2*(H/S)^5/(2*(U/S)) =
      m*Z^2*H^3*(4*S^4+m*Z^2*H^2)/(2*U*S^8) := by
  field_simp [s, u]
  ring

theorem transverseFactor_scale (S H U Z m : ℚ)
    (s : S ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) (hm : m ≠ 0) :
    (H/S)/((U/S)*(m*Z^2/S^2)) = H*S^2/(U*m*Z^2) := by
  field_simp [s, u, z, hm]

theorem restoring_scale (S R G C Z m : ℚ) (s : S ≠ 0) :
    (R/S)*(G/S)+(C/S)*(m*Z^2/S^2) = (R*G*S+C*m*Z^2)/S^3 := by
  field_simp [s]

theorem poloidal_charge_scale (L D S P M H U Z m I : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0) (hM : M ≠ 0)
    (h : H ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) (hm : m ≠ 0) :
    (D/S)*(m*Z^2*H^3*(4*S^4+m*Z^2*H^2)/(2*U*S^8))*
      (I/(M*(poloidalDenominator L D m Z H S P)^2)) =
    ((20/m)*(4*S^4+m*Z^2*H^2)*I)/chargeDenominator L D U Z H S P M := by
  dsimp only [poloidalDenominator, chargeDenominator]
  field_simp [l, d, s, p, hM, h, u, z, hm]

theorem transverse_charge_scale (L D S P M H U Z m I : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0) (hM : M ≠ 0)
    (h : H ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) (hm : m ≠ 0) :
    (D/S)*(H*S^2/(U*m*Z^2))*(I/(M*(transverseDenominator L D H S P)^2)) =
    ((20/m)*2*H^2*S^6*P^2*I)/chargeDenominator L D U Z H S P M := by
  dsimp only [transverseDenominator, chargeDenominator]
  field_simp [l, d, s, p, hM, h, u, z, hm]

theorem kinematic_charge_scale (L D S P M H R U G C Z m I : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0) (hM : M ≠ 0)
    (h : H ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) :
    (D/S)*((R*G*S+C*m*Z^2)/S^3)*(I/(M*(kinematicDenominator L D S)^2)) =
    (2*20*U*Z^2*H^3*S^13*P^4*(R*G*S+C*m*Z^2)*I)/
      chargeDenominator L D U Z H S P M := by
  dsimp only [kinematicDenominator, chargeDenominator]
  field_simp [l, d, s, p, hM, h, u, z]

end Navier.FreeSurfaceResponse.ResidualScaling
