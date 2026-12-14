import Navier.FreeSurfaceResponseSurfaceNormalSource.OriginalWords

/-! Denominator clearing for the exact endpoint surface-normal producer.
Every physical parameter is its original integer divided by the same scale.
The rate numerator is divided by twice the original duration integer.
-/

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Cleared

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def denominator (m K H dt S : ℝ) : ℝ := 2 * m * K ^ 2 * H ^ 3 * dt * S ^ 4
def restoringNumerator (rho g gamma m K S : ℝ) : ℝ := rho * g * S + gamma * m * K ^ 2
def normalNumerator (m K H dt S N : ℝ) : ℝ := 2 * m * K ^ 2 * H ^ 3 * dt * S ^ 3 * N
def heightNumerator (rho g gamma m K H dt S E : ℝ) : ℝ :=
  2 * m * K ^ 2 * H ^ 3 * dt * restoringNumerator rho g gamma m K S * E
def stressNumerator (rho mu m K H dt S J1 J3 Jr : ℝ) : ℝ :=
  6 * mu * J1 * m * K ^ 2 * H ^ 2 * dt * S ^ 3 -
    2 * mu * J3 * dt * S ^ 7 + rho * Jr * H ^ 2 * S ^ 6

theorem denominator_positive (m K H dt S : ℝ)
    (modePositive : 0 < m) (wavePositive : 0 < K) (depthPositive : 0 < H)
    (durationPositive : 0 < dt) (scalePositive : 0 < S) :
    0 < denominator m K H dt S := by
  unfold denominator
  positivity

theorem components (rho mu g gamma m K H dt S N E J1 J3 Jr : ℝ)
    (modeNonzero : m ≠ 0) (waveNonzero : K ≠ 0) (depthNonzero : H ≠ 0)
    (durationNonzero : dt ≠ 0) (scaleNonzero : S ≠ 0) :
    normalNumerator m K H dt S N / denominator m K H dt S = N / S ∧
      heightNumerator rho g gamma m K H dt S E / denominator m K H dt S =
        OriginalWords.restoring (rho / S) (g / S) (gamma / S) (m * (K / S) ^ 2) * (E / S) ∧
      stressNumerator rho mu m K H dt S J1 J3 Jr / denominator m K H dt S =
        3 * (mu / S) / (H / S) * (J1 / S) -
          (mu / S) / (m * (K / S) ^ 2 * (H / S) ^ 3) * (J3 / S) +
          (rho / S) / (m * (K / S) ^ 2 * (H / S)) * (Jr / (2 * dt)) := by
  unfold normalNumerator heightNumerator stressNumerator denominator restoringNumerator
    OriginalWords.restoring
  constructor
  · field_simp
  constructor
  · field_simp
  · field_simp; ring

end
end Navier.FreeSurfaceResponseSurfaceNormalSource.Cleared
