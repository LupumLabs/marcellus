import Navier.FreeSurfaceResponse.ResidualScaling

/-! Exact primitive clearing and original-duration common denominators. -/

namespace Navier.FreeSurfaceResponseResidualSource.RieszScaling

open Navier.FreeSurfaceResponse.ResidualScaling

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def pairScale : ℕ := 2520
def fourthScale : ℕ := 166320

theorem pairScale_positive : 0 < pairScale := by decide
theorem fourthScale_positive : 0 < fourthScale := by decide
theorem pairScale_basis : 2 * pairScale = basisScale := by decide
theorem fourthScale_basis : fourthScale = 33 * basisScale := by decide
theorem fourthScale_primitive : fourthScale = 6 * primitiveScale := by decide
theorem primitive_square_thirtythree : 33 * 23284800 = primitiveScale ^ 2 := by decide

theorem pair_divides : ∀ j : Fin 8, (j.val + 1) * (j.val + 2) ∣ pairScale := by decide

theorem fourth_divides : ∀ j : Fin 8,
    (j.val + 1) * (j.val + 2) * (j.val + 3) * (j.val + 4) ∣ fourthScale := by decide

def commonDenominator (L D U Z h S P M T : ℚ) : ℚ :=
  8 * chargeDenominator L D U Z h S P M * T ^ 2

theorem commonDenominator_positive (L D U Z h S P M T : ℚ)
    (l : 0 < L) (d : 0 < D) (u : 0 < U) (z : 0 < Z) (depth : 0 < h)
    (s : 0 < S) (p : 0 < P) (moment : 0 < M) (t : 0 < T) :
    0 < commonDenominator L D U Z h S P M T := by
  unfold commonDenominator chargeDenominator
  positivity

theorem poloidal_stiffness_scale (L D S P h U Z m T x0 x1 x2 : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0)
    (depth : h ≠ 0) (z : Z ≠ 0) (mode : m ≠ 0) (t : T ≠ 0) :
    ((U / S) / ((m * Z ^ 2 / S ^ 2) * (h / S) ^ 3)) * (x0 / (33 * L * T)) +
      ((U / S) / (h / S)) * (x1 / (33 * L * T)) +
      ((U / S) * (m * Z ^ 2 / S ^ 2) * (h / S)) * (x2 / (33 * L * T)) =
    ((D * S * (P ^ 2 / 33)) * U *
      (S ^ 8 * x0 + (m * Z ^ 2 * h ^ 2) * S ^ 4 * x1 +
        (m * Z ^ 2 * h ^ 2) ^ 2 * x2)) /
      (poloidalDenominator L D m Z h S P * T) := by
  unfold poloidalDenominator
  field_simp [l, d, s, p, depth, z, mode, t]

theorem transverse_stiffness_scale (L D S P h U Z m T x0 x1 : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0)
    (depth : h ≠ 0) (t : T ≠ 0) :
    ((U / S) * (m * Z ^ 2 / S ^ 2) / (h / S)) * (x0 / ((L / 2) * T)) +
      ((U / S) * (h / S) * (m * Z ^ 2 / S ^ 2) ^ 2) * (x1 / ((L / 2) * T)) =
    (2 * D * S * P * m * U * Z ^ 2 *
      (S ^ 4 * x0 + (m * Z ^ 2 * h ^ 2) * x1)) /
      (transverseDenominator L D h S P * T) := by
  unfold transverseDenominator
  field_simp [l, d, s, p, depth, t]

theorem poloidal_pairing_scale (L D S P M h U Z m T I : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0) (moment : M ≠ 0)
    (depth : h ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) (mode : m ≠ 0) (t : T ≠ 0) :
    (D / S) * (I / (M * (poloidalDenominator L D m Z h S P * T) * T)) =
      ((320 / m) * L * D * U * S ^ 13 * P ^ 2 * I) /
        commonDenominator L D U Z h S P M T := by
  unfold commonDenominator poloidalDenominator chargeDenominator
  field_simp [l, d, s, p, moment, depth, u, z, mode, t]
  ring

theorem transverse_pairing_scale (L D S P M h U Z T I : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0) (moment : M ≠ 0)
    (depth : h ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) (t : T ≠ 0) :
    (D / S) * (I / (M * (transverseDenominator L D h S P * T) * T)) =
      (320 * L * D * U * Z ^ 2 * h ^ 2 * S ^ 11 * P ^ 3 * I) /
        commonDenominator L D U Z h S P M T := by
  unfold commonDenominator transverseDenominator chargeDenominator
  field_simp [l, d, s, p, moment, depth, u, z, t]
  ring

theorem poloidal_remainder_scale (L D S P M h U Z m T I : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0) (moment : M ≠ 0)
    (depth : h ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) (mode : m ≠ 0) (t : T ≠ 0) :
    (D / S) * (17 * (m * Z ^ 2 / S ^ 2) * (h / S) ^ 3 / (16 * (U / S))) *
      (I / (M * (poloidalDenominator L D m Z h S P * T) ^ 2)) =
    ((340 / m) * S ^ 4 * I) / commonDenominator L D U Z h S P M T := by
  unfold commonDenominator poloidalDenominator chargeDenominator
  field_simp [l, d, s, p, moment, depth, u, z, mode, t]
  ring

theorem transverse_remainder_scale (L D S P M h U Z m T I : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0) (moment : M ≠ 0)
    (depth : h ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) (mode : m ≠ 0) (t : T ≠ 0) :
    (D / S) * ((h / S) / ((U / S) * (m * Z ^ 2 / S ^ 2))) *
      (I / (M * (transverseDenominator L D h S P * T) ^ 2)) =
    ((320 / m) * h ^ 2 * S ^ 6 * P ^ 2 * I) /
      commonDenominator L D U Z h S P M T := by
  unfold commonDenominator transverseDenominator chargeDenominator
  field_simp [l, d, s, p, moment, depth, u, z, mode, t]
  ring

theorem old_bound_scale (L D S P M h U Z T N : ℚ)
    (l : L ≠ 0) (d : D ≠ 0) (s : S ≠ 0) (p : P ≠ 0) (moment : M ≠ 0)
    (depth : h ≠ 0) (u : U ≠ 0) (z : Z ≠ 0) (t : T ≠ 0) :
    N / chargeDenominator L D U Z h S P M =
      (8 * T ^ 2 * N) / commonDenominator L D U Z h S P M T := by
  unfold commonDenominator chargeDenominator
  field_simp [l, d, s, p, moment, depth, u, z, t]

end Navier.FreeSurfaceResponseResidualSource.RieszScaling
