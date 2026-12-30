import Max.Hypotheses.PolyMax.Challenge.Sheets.Sphere

/-! # Polynomial Maxwell as simultaneous spherical cancellation -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Sphere

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open ComplexDegree.Spherical

variable {n h C d : ℕ}

theorem transfer (hn : 4 ≤ n) (bound : Adaptive n h (C*n^d)) :
    maxCount n ≤ 384000 * C * n^(d+7) := by
  have pos : 0 < n := by omega
  have small := Budget.cubic n
  have r := Budget.regions_le pos
  have cost_le : cost n ≤ 128000 * n^4 := by
    refine (Nat.mul_le_mul r (show n+1 ≤ 2*n by omega)).trans_eq ?_
    ring
  have one : 1 ≤ n^3 := Nat.one_le_pow _ _ pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 by decide)
  calc
    8 * maxCount n ≤ _ := bound.max_le hn
    _ = cost n * (C*n^d * ((n-1)*(9*(n-1)*(n-2)+16) + 8)) := by ring
    _ ≤ 128000*n^4 * (C*n^d * (24*n^3)) :=
      Nat.mul_le_mul cost_le (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [pow_add]; ring

theorem uniform (hn : 4 ≤ n) (le : maxCount n ≤ C*n^d) :
    Uniform n (13825*C*n^(d+3)) := by
  apply uniform_of_max hn
  have p := Budget.patterns_le (n := n) (by omega)
  have one : n ≤ n^3 := Nat.le_self_pow (by decide) _
  refine (Nat.mul_le_mul (show Angular.patterns n + 1 ≤ 13825*n^3 by omega) le).trans_eq ?_
  rw [pow_add]
  ring

theorem Adaptive.mono {A B : ℕ} (bound : Adaptive n h A) (le : A ≤ B) : Adaptive n h B := by
  intro u b gp live dis full y eq
  obtain ⟨s,size,low⟩ := bound u b gp live dis full y eq
  exact ⟨s,size.trans le,(neg_le_neg (Nat.cast_le.mpr le)).trans low⟩

private theorem of_uniform (level : ℕ → ℕ)
    (bound : ∀ n : ℕ, 4 ≤ n → Uniform n (C*n^d)) :
    ∀ n : ℕ, 4 ≤ n → Adaptive n (level n) ((C+1)*n^d) := by
  intro n hn
  have one : 0 < n := by omega
  have pos : 1 ≤ n^d := Nat.one_le_pow _ _ one
  exact ((bound _ hn).adaptive _).mono (by rw [add_mul,one_mul]; omega)

/-- The bound can choose a different list of omitted labels at each
physical center. The integer relation cutoff is arbitrary. -/
theorem polynomial_iff_adaptive (level : ℕ → ℕ) : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 4 ≤ n → Adaptive n (level n) (C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    exact ⟨13825*C+1,d+3,of_uniform level
      (fun n hn => uniform hn ((bound_iff_maxCount _).mp h n (by omega)))⟩
  rintro ⟨C,d,h⟩
  exact Budget.of_large (384000*C) (d+7) fun n hn => transfer hn (h _ hn)

/-- Equivalently, charge the untested signs at their exact multiplicity
and require a lower bound uniformly over all real-strength full fibers. -/
theorem polynomial_iff_uniform : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 4 ≤ n → Uniform n (C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    exact ⟨13825*C,d+3,fun n hn => uniform hn ((bound_iff_maxCount _).mp h n (by omega))⟩
  rintro ⟨C,d,h⟩
  exact (polynomial_iff_adaptive (fun _ => 1)).mpr ⟨C+1,d,of_uniform _ h⟩

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Sphere
