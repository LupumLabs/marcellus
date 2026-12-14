import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery.Legendre

/-! Finite scalar recovery on a real interval of length `L`. The input is an arbitrary
sequence of real samples. All rescalings act on the argument of the polynomial. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery

open Polynomial PhysicalRTk Finset

noncomputable section

/-- Pull a unit-interval polynomial back to the rescaled physical coordinate `T`. -/
def rescale (L : ℝ) (p : ℚ[X]) : ℝ[X] :=
  (p.map (algebraMap ℚ ℝ)).comp (C L⁻¹ * X)

/-- The polynomial `Pⱼ(1 - 2T/L)`. -/
def mode (L : ℝ) (j : ℕ) : ℝ[X] := rescale L (legendre j)

@[simp] theorem mode_zero (L : ℝ) (j : ℕ) : (mode L j).eval 0 = 1 := by
  rw [mode, rescale, eval_comp, eval_mul, eval_C, eval_X, mul_zero, eval_zero_map,
    legendre_at_zero, map_one]

@[simp] theorem mode_far {L : ℝ} (hL : 0 < L) (j : ℕ) :
    (mode L j).eval L = (-1 : ℝ) ^ j := by
  rw [mode, rescale, eval_comp, eval_mul, eval_C, eval_X, inv_mul_cancel₀ hL.ne',
    eval_one_map, legendre_at_one, map_pow, map_neg, map_one]

theorem mode_degree_le (L : ℝ) (j : ℕ) : (mode L j).natDegree ≤ j := by
  rw [mode, rescale, natDegree_comp]
  have h := natDegree_map_le (p := legendre j) (f := algebraMap ℚ ℝ)
  rw [natDegree_legendre] at h
  calc
    _ ≤ j * 1 := Nat.mul_le_mul h ((natDegree_C_mul_le _ _).trans natDegree_X.le)
    _ = j := Nat.mul_one j

/-- `c₀ = (a₁-a₀)/2` and `cⱼ = (aⱼ₊₁-aⱼ₋₁)/2` for `j ≥ 1`. -/
def coefficient (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => (1 / 2) * (a 1 - a 0)
  | j + 1 => (1 / 2) * (a (j + 2) - a j)

/-- The modes indexed by `h+1,h+3,…` telescope before any cutoff is imposed. -/
theorem parity_telescope (a : ℕ → ℝ) (h m : ℕ) :
    ∑ r ∈ range m, coefficient a (h + 2*r + 1) = (a (h + 2*m) - a h) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, coefficient, show h + 2*m + 2 = h + 2*(m+1) by omega]
    ring

theorem parity_cutoff (a : ℕ → ℝ) {h n : ℕ} (hh : h < n) (hn : a n = 0)
    (hs : a (n + 1) = 0) :
    ∑ r ∈ range ((n + 1 - h) / 2), coefficient a (h + 2*r + 1) = -a h / 2 := by
  rw [parity_telescope]
  have hx : h + 2*((n+1-h)/2) = n ∨ h + 2*((n+1-h)/2) = n+1 := by omega
  rcases hx with hx | hx <;> simp [hx, hn, hs]

def recover (L : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), C (coefficient a j) * mode L j

private theorem recover_succ (L : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    recover L (n + 1) a = recover L n a + C (coefficient a (n + 1)) * mode L (n + 1) := by
  simp only [recover, sum_range_succ _ (n + 1)]

/-- The two uncancelled endpoints for arbitrary terminal data. -/
theorem endpoint_residuals {L : ℝ} (hL : 0 < L) (n : ℕ) (a : ℕ → ℝ) :
    (recover L n a).eval 0 = -a 0 + (a n + a (n + 1)) / 2 ∧
    (recover L n a).eval L = (-1 : ℝ) ^ n * (a (n + 1) - a n) / 2 := by
  induction n with
  | zero => constructor <;> simp [recover, coefficient, hL] <;> ring
  | succ n ih =>
    rw [recover_succ]
    simp only [eval_add, eval_mul, eval_C, mode_zero, mode_far hL, ih.1, ih.2, coefficient,
      mul_one, pow_succ]
    constructor <;> ring

/-- The prescribed near and remote traces together detect both terminal sample conditions. -/
theorem traces_iff_terminal_zeros {L : ℝ} (hL : 0 < L) (n : ℕ) (a : ℕ → ℝ) :
    ((recover L n a).eval 0 = -a 0 ∧ (recover L n a).eval L = 0) ↔
      a n = 0 ∧ a (n + 1) = 0 := by
  rw [(endpoint_residuals hL n a).1, (endpoint_residuals hL n a).2]
  constructor
  · rintro ⟨hl, hr⟩
    have hz : a (n + 1) - a n = 0 := (mul_eq_zero.mp (by linarith :
      (-1 : ℝ) ^ n * (a (n + 1) - a n) = 0)).resolve_left (by positivity)
    constructor <;> linarith
  · rintro ⟨hn, hs⟩
    simp [hn, hs]

private theorem rescale_primitive (L : ℝ) (j : ℕ) :
    rescale L (primitiveMode j) =
      C (1 / 2 : ℝ) * (rescale L (previous j) - mode L (j + 1)) := by
  simp [rescale, primitiveMode, mode, smul_eq_C_mul, mul_comp, sub_comp]

private theorem rescale_previous_zero (L : ℝ) : rescale L (previous 0) = -mode L 0 := by
  simp [previous, rescale, mode, neg_comp]

/-- Discrete summation by parts including both terminal modes. -/
theorem recover_summation_by_parts (L : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    recover L n a = (∑ j ∈ range n, C (a j) * rescale L (primitiveMode j)) +
      C ((1 / 2) * a n) * rescale L (previous n) +
      C ((1 / 2) * a (n + 1)) * mode L n := by
  induction n with
  | zero =>
    simp only [recover, sum_range_one, coefficient, sum_range_zero, zero_add,
      rescale_previous_zero, C_mul, C_sub]
    ring
  | succ n ih =>
    rw [recover_succ, ih, sum_range_succ]
    simp only [coefficient, rescale_primitive, previous, C_mul, C_sub, mode]
    ring

def weight (L : ℝ) (j : ℕ) : ℝ := (2 * (j : ℝ) + 1) / L

theorem rescale_primitive_derivative (L : ℝ) (j : ℕ) :
    (rescale L (primitiveMode j)).derivative = C (weight L j) * mode L j := by
  rw [rescale, derivative_comp, derivative_map, primitiveMode_derivative]
  have hc : (algebraMap ℚ ℝ) (2 * (j : ℚ) + 1) = 2 * (j : ℝ) + 1 := by norm_num
  simp only [weight, mode, rescale, smul_eq_C_mul, derivative_C_mul, derivative_X, mul_one,
    Polynomial.map_mul, map_C, mul_comp, C_comp, hc, div_eq_mul_inv, C_mul]
  ring

/-- Exact normalized Legendre coefficients of the physical-coordinate derivative. -/
theorem recover_derivative (L : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (hn : a n = 0) (hs : a (n + 1) = 0) :
    (recover L n a).derivative = ∑ j ∈ range n, C (weight L j * a j) * mode L j := by
  rw [recover_summation_by_parts]
  simp only [hn, hs, mul_zero, C_0, zero_mul, add_zero, derivative_sum, derivative_C_mul,
    rescale_primitive_derivative, C_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem recover_degree_le (L : ℝ) (n : ℕ) (a : ℕ → ℝ) : (recover L n a).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact ((natDegree_C_mul_le _ _).trans (mode_degree_le L j)).trans (by simpa using hj)

def node (L : ℝ) (j : ℕ) : ℝ := (j : ℝ) * (j + 1) / L

def terminalZeros (n : ℕ) (a : ℕ → ℝ) : Prop := a n = 0 ∧ a (n + 1) = 0

/-- Both terminal nodes already lie above the spectral edge for every positive order. -/
theorem terminalZeros_of_support {ℓ : ℝ} (hℓ : 0 < ℓ) {k : ℕ} (hk : 0 < k) {a : ℝ → ℝ}
    (ha : ∀ v, 1/ℓ < v → a v = 0) :
    terminalZeros (k + 1) (a ∘ node (ℓ * (k : ℝ)^2)) := by
  have hi (j : ℕ) (hj : k ≤ j) : 1/ℓ < node (ℓ * (k : ℝ)^2) j := by
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast hj
    have hpos : (0 : ℝ) < k := by exact_mod_cast hk
    calc
      1/ℓ = (k : ℝ)^2 / (ℓ * (k : ℝ)^2) := by field_simp
      _ < _ := (div_lt_div_iff_of_pos_right (by positivity)).mpr
        (by nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ k) hkj])
  exact ⟨ha _ (hi _ (by omega)), ha _ (hi _ (by omega))⟩

/-- Original side length `ℓ`, dilation `k²`, and samples at `j(j+1)/(ℓk²)`. -/
theorem sampled_scalar_recovery {ℓ : ℝ} (hℓ : 0 < ℓ) {k : ℕ} (hk : 0 < k) (a : ℝ → ℝ)
    (hn : a (node (ℓ * (k : ℝ)^2) (k + 1)) = 0)
    (hs : a (node (ℓ * (k : ℝ)^2) (k + 2)) = 0) :
    let L := ℓ * (k : ℝ)^2
    let A := recover L (k + 1) (a ∘ node L)
    A.eval 0 = -a 0 ∧ A.eval L = 0 ∧
    A.derivative = (∑ j ∈ range (k + 1), C (weight L j * a (node L j)) * mode L j) ∧
    A.natDegree ≤ k + 1 ∧ A.derivative.natDegree ≤ k := by
  dsimp only
  let L := ℓ * (k : ℝ)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have he := (traces_iff_terminal_zeros hL (k + 1) (a ∘ node L)).mpr ⟨hn, hs⟩
  have hd := recover_degree_le L (k + 1) (a ∘ node L)
  refine ⟨by simpa [node] using he.1, he.2, recover_derivative _ _ _ hn hs, hd, ?_⟩
  exact (natDegree_derivative_le _).trans ((Nat.sub_le_sub_right hd 1).trans (by omega))

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery
