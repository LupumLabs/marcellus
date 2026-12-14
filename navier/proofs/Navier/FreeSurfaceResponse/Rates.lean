import Navier.FreeSurfaceResponse.PhaseLocality

/-! Exact descriptor rates commute with finite reconstruction. This is algebra
on the original duration and coefficients; recorded floating timestamps do not
establish the physical-time interpretation of the polynomial between stages. -/

namespace Navier.FreeSurfaceResponse.Reconstruction

open Navier.Semantics FreeSurfaceModeFamily FreeSurfaceModeStateSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def eulerRate (dt : ℝ) (old next : Coefficients) : Coefficients := dt⁻¹ • (next-old)

def radauNumerator (old : Coefficients) (stages : Fin 2 → Coefficients) (stage : Fin 2) : Coefficients :=
  if stage = 0 then (3 : ℝ) • stages 0 + stages 1 - (4 : ℝ) • old
  else (-9 : ℝ) • stages 0 + (5 : ℝ) • stages 1 + (4 : ℝ) • old

def radauRate (dt : ℝ) (old : Coefficients) (stages : Fin 2 → Coefficients) (stage : Fin 2) : Coefficients :=
  (2*dt)⁻¹ • radauNumerator old stages stage

theorem value_add (p : Parameters) (k : Frequency) (np nt : ℕ) (a b : Coefficients) :
    value p k np nt (a+b) = value p k np nt a + value p k np nt b :=
  (linear p k np nt).map_add a b

theorem value_sub (p : Parameters) (k : Frequency) (np nt : ℕ) (a b : Coefficients) :
    value p k np nt (a-b) = value p k np nt a - value p k np nt b :=
  (linear p k np nt).map_sub a b

theorem value_smul (p : Parameters) (k : Frequency) (np nt : ℕ) (c : ℝ) (a : Coefficients) :
    value p k np nt (c • a) = c • value p k np nt a :=
  (linear p k np nt).map_smul c a

theorem value_neg (p : Parameters) (k : Frequency) (np nt : ℕ) (a : Coefficients) :
    value p k np nt (-a) = -value p k np nt a := (linear p k np nt).map_neg a

theorem euler_rate_reconstruction (p : Parameters) (k : Frequency) (np nt : ℕ)
    (dt : ℝ) (old next : Coefficients) :
    stateInclusion p.semanticPoint k (value p k np nt (eulerRate dt old next)) =
      dt⁻¹ • (stateInclusion p.semanticPoint k (value p k np nt next) -
        stateInclusion p.semanticPoint k (value p k np nt old)) := by
  simp only [eulerRate, value_smul, value_sub, map_smul, map_sub]

theorem radau_rate_reconstruction (p : Parameters) (k : Frequency) (np nt : ℕ)
    (dt : ℝ) (old : Coefficients) (stages : Fin 2 → Coefficients) (stage : Fin 2) :
    stateInclusion p.semanticPoint k (value p k np nt (radauRate dt old stages stage)) =
      (2*dt)⁻¹ • Temporal.numerator
        (stateInclusion p.semanticPoint k (value p k np nt old))
        (fun j => stateInclusion p.semanticPoint k (value p k np nt (stages j))) stage := by
  fin_cases stage <;> norm_num [radauRate, radauNumerator, Temporal.numerator,
    value_smul, value_add, value_sub, value_neg]

theorem phaseCoefficients_euler (dt : ℝ) (old next : Coefficients) (phase : Fin 2) :
    eulerRate dt (phaseCoefficients old phase) (phaseCoefficients next phase) =
      phaseCoefficients (eulerRate dt old next) phase := by
  funext row other
  by_cases h : other = phase <;> simp [eulerRate, phaseCoefficients, h]

theorem phaseCoefficients_radau (dt : ℝ) (old : Coefficients) (stages : Fin 2 → Coefficients)
    (stage phase : Fin 2) :
    radauRate dt (phaseCoefficients old phase) (fun j => phaseCoefficients (stages j) phase) stage =
      phaseCoefficients (radauRate dt old stages stage) phase := by
  funext row other
  by_cases h : other = phase <;> fin_cases stage <;> simp [radauRate, radauNumerator, phaseCoefficients, h]

end
end Navier.FreeSurfaceResponse.Reconstruction
