import Navier.Analysis.HallNecessitySymbol
import Navier.Analysis.HallStencilLive

/-!
# Trace tests on the physical Hall storage

A weak law need only have live symmetry and nonnegative physical residual.
It may send live inputs out of the live space. Four pure-field tests cancel
the within-polarization couplings by symmetry. A tangent to the output
penalty retains the magnetic coupling even before averaging quadratures.
-/

namespace Navier.Analysis.Hall.Necessity

open Matrix Finset Real Stencil

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {l s θ : ℝ} {A : Law n} {a b : ZMod n → ℝ} {q : ℤ}

def Weak (l : ℝ) (A : Law n) : Prop :=
  (∀ X Y, Live X → Live Y → (A *ᵥ X) ⬝ᵥ Y = (A *ᵥ Y) ⬝ᵥ X) ∧
  ∀ X, Live X → 0 ≤ physical l A X

private def axis (r : Fin 4) (a : ZMod n → ℝ) (i : Site n) : ℝ :=
  if i.1 = r then a i.2 else 0

omit [NeZero n] in
private theorem field_axis (r t : Fin 4) (a : ZMod n → ℝ) :
    field (axis r a) t = if t = r then a else 0 := by
  funext i
  by_cases h : t = r <;> simp [axis, field, h]

private theorem dot_axis (r : Fin 4) (a : ZMod n → ℝ) (X : Site n → ℝ) :
    X ⬝ᵥ axis r a = field X r ⬝ᵥ a := by
  simp [dotProduct, Fintype.sum_prod_type, axis, field, mul_ite]

private theorem axis_live (hn : 2 ∣ n) (hs : s ≠ 0) (wave : C n *ᵥ b = s • a) (r : Fin 4) :
    Live (axis r a) := by
  rw [live_iff hn]
  intro t y hy
  rw [field_axis]
  split
  · have orth : y ⬝ᵥ (C n *ᵥ b) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, C_transpose, neg_mulVec, hy, neg_zero,
        zero_dotProduct]
    rw [wave, dotProduct_smul, smul_eq_mul] at orth
    exact (mul_eq_zero.mp orth).resolve_left hs
  exact dotProduct_zero _

private theorem dot_generator (X Y : Site n → ℝ) :
    Y ⬝ᵥ generator X =
      field Y 0 ⬝ᵥ (C n *ᵥ field X 1 - H n *ᵥ field X 2) +
      field Y 1 ⬝ᵥ (C n *ᵥ field X 0) +
      field Y 2 ⬝ᵥ (C n *ᵥ field X 3 + H n *ᵥ field X 0) +
      field Y 3 ⬝ᵥ (C n *ᵥ field X 2) := by
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
  rfl

private theorem axis_response (A : Law n) (a : ZMod n → ℝ) :
    field (A *ᵥ axis 0 a) 2 ⬝ᵥ a = response A a := by
  unfold response
  rw [dotProduct]
  refine sum_congr rfl fun i _ => ?_
  simp only [field, mulVec, dotProduct, Fintype.sum_prod_type, axis, mul_ite, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, Finset.sum_mul]
  exact sum_congr rfl fun j _ => by ring

private theorem penalty_tangent (t : ℝ) (a x y : ZMod n → ℝ) :
    2 * t * (x ⬝ᵥ a) - t ^ 2 * (a ⬝ᵥ a) ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  simp only [dotProduct, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => by linarith only [sq_nonneg (x i - t * a i), sq_nonneg (y i)]

private theorem weak_tangent (weak : Weak l A) {X : Site n → ℝ} (live : Live X)
    (t : ℝ) (a : ZMod n → ℝ) :
    0 ≤ -(field X 0 ⬝ᵥ field X 0 + field X 1 ⬝ᵥ field X 1) +
      7 / 5 * (field X 2 ⬝ᵥ field X 2 + field X 3 ⬝ᵥ field X 3) +
      4 * l * ((A *ᵥ X) ⬝ᵥ generator X) -
      15 / 4 * (2 * t * ((field (A *ᵥ X) 2 - (6 / 5 : ℝ) • field X 2) ⬝ᵥ a) -
        t ^ 2 * (a ⬝ᵥ a)) := by
  have nonneg := weak.2 X live
  unfold physical at nonneg
  exact nonneg.trans (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (penalty_tangent t a _ _) (by norm_num)))

/-- Each displayed trace inequality is a sum of two physical tests.
No invariance of A on these waves, or even on the live space, is needed. -/
theorem wave_traces (hn : 2 ∣ n) (weak : Weak l A) (hs : s ≠ 0)
    (wave : Waves s a b) (t : ℝ) :
    0 ≤ -(a ⬝ᵥ a + b ⬝ᵥ b) + 4 * l * s ^ 2 * response A a -
      15 / 4 * (2 * t * response A a - t ^ 2 * (a ⬝ᵥ a)) ∧
    0 ≤ 7 / 5 * (a ⬝ᵥ a + b ⬝ᵥ b) - 4 * l * s ^ 2 * response A a := by
  have ha := axis_live hn hs wave.2
  have hb := axis_live hn (neg_ne_zero.mpr hs) wave.1
  have x := weak_tangent weak (ha 0) t a
  have v := weak_tangent weak (hb 1) 0 a
  have y := weak_tangent weak (ha 2) 0 a
  have w := weak_tangent weak (hb 3) 0 a
  have cv := weak.1 _ _ (ha 0) (hb 1)
  have uy := weak.1 _ _ (ha 0) (ha 2)
  have fw := weak.1 _ _ (ha 2) (hb 3)
  simp only [dot_axis, axis_response] at cv uy fw
  simp [dot_generator, field_axis, wave.1, wave.2, wave.squared.1, dotProduct_smul,
    axis_response, ← cv, ← uy, ← fw] at x v y w
  constructor
  · linarith only [x, v]
  linarith only [y, w]

private theorem quadrature_traces (hn : 2 ∣ n) (weak : Weak l A) (hs : sin θ ≠ 0)
    (angle : n * θ = (q : ℝ) * (2 * π)) (t : ℝ) :
    0 ≤ -2 * n + 4 * l * sin θ ^ 2 * quadrature A θ -
      15 / 4 * (2 * t * quadrature A θ - t ^ 2 * n) ∧
    0 ≤ 14 / 5 * n - 4 * l * sin θ ^ 2 * quadrature A θ := by
  let a := cosine n θ 0
  let b := sine n θ 0
  have wave : Waves (sin θ) a b := fourier_waves angle 0
  have swap : Waves (sin θ) b (-a) := by
    constructor
    · rw [wave.2, neg_smul, smul_neg, neg_neg]
    rw [mulVec_neg, wave.1, neg_smul, neg_neg]
  have norm : a ⬝ᵥ a + b ⬝ᵥ b = (n : ℝ) := by
    rw [dotProduct, dotProduct, ← sum_add_distrib]
    have unit (i : ZMod n) : a i * a i + b i * b i = 1 := by
      unfold a b sine cosine
      rw [← sq, ← sq, cos_sq_add_sin_sq]
    simp [unit, ZMod.card]
  have one := wave_traces hn weak hs wave t
  have two := wave_traces hn weak hs swap t
  rw [neg_dotProduct, dotProduct_neg, neg_neg] at two
  change 0 ≤ -2 * n + 4 * l * sin θ ^ 2 * (response A a + response A b) -
      15 / 4 * (2 * t * (response A a + response A b) - t ^ 2 * n) ∧
    0 ≤ 14 / 5 * n - 4 * l * sin θ ^ 2 * (response A a + response A b)
  constructor
  · linarith only [one.1, two.1, norm, congrArg (fun r => t ^ 2 * r) norm]
  linarith only [one.2, two.2, norm]

/-- The two reflected traces force a scalar gain and a magnetic penalty.
Averaging is performed on necessary inequalities of the original law. -/
theorem physical_gain (hn : 2 ∣ n) (weak : Weak l A) (hs : sin θ ≠ 0)
    (angle : n * θ = (q : ℝ) * (2 * π)) :
    let u := (extracted A).eval (sin θ ^ 2)
    15 / 8 * u ^ 2 ≤ 2 * l * u * sin θ ^ 2 - 1 ∧ 2 * l * u * sin θ ^ 2 ≤ 7 / 5 := by
  let u := (extracted A).eval (sin θ ^ 2)
  have eval : 2 * n * u = quadrature A θ + quadrature A (π - θ) := extracted_eval A hn angle
  have one := quadrature_traces hn weak hs angle u
  have two := quadrature_traces hn weak (by rw [sin_pi_sub]; exact hs) (reflected hn angle) u
  rw [sin_pi_sub] at two
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  change 15 / 8 * u ^ 2 ≤ 2 * l * u * sin θ ^ 2 - 1 ∧ 2 * l * u * sin θ ^ 2 ≤ 7 / 5
  constructor
  · apply le_of_mul_le_mul_left _ hn'
    linarith only [one.1, two.1, congrArg (fun r => l * sin θ ^ 2 * r) eval,
      congrArg (fun r => u * r) eval]
  apply le_of_mul_le_mul_left _ hn'
  linarith only [one.2, two.2, congrArg (fun r => l * sin θ ^ 2 * r) eval]

end
end Navier.Analysis.Hall.Necessity

/-- info: 'Navier.Analysis.Hall.Necessity.wave_traces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.wave_traces

/-- info: 'Navier.Analysis.Hall.Necessity.physical_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.physical_gain
