import Max.Hypotheses.Electrostatics.OddSphereFischer
import Mathlib.Tactic.LinearCombination

/-! # Moments on a common sphere

For degree `n` the Laplacian lowers the moment by the factor
`n(n+1)/r²`. Applying the formula to products gives a discrete
integration identity for the gradients.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell.Fischer

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Point} {w : ι → ℝ} {R : ℝ}
  {n D : ℕ} {f g : Poly}

def moment (p : ι → Point) (w : ι → ℝ) : Poly →ₗ[ℝ] ℝ :=
  ∑ i, w i • eval (p i)

theorem moment_apply (f : Poly) : moment p w f = ∑ i, w i * eval (p i) f := by
  simp [moment, LinearMap.sum_apply]

theorem radial_moment (sphere : ∀ i, radiusSq (p i) = R) (hf : f ∈ homogeneous n) :
    moment p w (radial f) = R * moment p w f := by
  simp only [moment_apply, eval_radial _ hf, sphere, Finset.mul_sum, mul_left_comm R]

theorem harmonic_zero (rule : Reproduces p w D) (hn : n ≤ D) (hp : 0 < n)
    (hf : f ∈ homogeneous n) (hz : laplacian f = 0) : moment p w f = 0 := by
  rw [moment_apply, rule f (fun e he => (degree hf e he).trans hn) hz, eval_origin hf hp]

theorem odd_zero (sphere : ∀ i, radiusSq (p i) = R) (rule : Reproduces p w D) (hn : 2*n+1 ≤ D)
    (hf : f ∈ homogeneous (2*n+1)) : moment p w f = 0 := by
  induction n generalizing f with
  | zero => exact harmonic_zero rule hn (by decide) hf (laplacian_small hf (by decide))
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2*n+1+2 by omega] at hf hn
    obtain ⟨h, hh, hz, q, hq, rfl⟩ := decompose hf
    rw [map_add, harmonic_zero rule hn (by omega) hh hz, radial_moment sphere hq,
      ih (by omega) hq, mul_zero, add_zero]

theorem laplacian_moment (sphere : ∀ i, radiusSq (p i) = R) (rule : Reproduces p w D)
    (hn : n ≤ D) (hf : f ∈ homogeneous n) :
    R * moment p w (laplacian f) = (n : ℝ) * (n + 1) * moment p w f := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [laplacian_small hf (by decide)]
    · have hl := laplacian_small hf (by decide)
      simp [hl, harmonic_zero rule hn (by decide) hf hl]
    obtain ⟨h, hh, hz, q, hq, rfl⟩ := decompose hf
    have hq' := ih n (by omega) (by omega) hq
    rw [map_add, hz, zero_add, commute hq, map_add, map_smul,
      radial_moment sphere (laplacian_mem hq), hq', map_add,
      harmonic_zero rule hn (by omega) hh hz, radial_moment sphere hq]
    push_cast
    simp only [smul_eq_mul]
    ring

def times : Poly →ₗ[ℝ] Poly →ₗ[ℝ] Poly :=
  Finsupp.linearCombination ℝ fun e => Finsupp.linearCombination ℝ fun d =>
    X (e.1 + d.1) (e.2.1 + d.2.1) (e.2.2 + d.2.2)

theorem times_X (a b c i j k : ℕ) :
    times (X a b c) (X i j k) = X (a + i) (b + j) (c + k) := by
  simp [times, X]

theorem times_mem {m : ℕ} (hf : f ∈ homogeneous n) (hg : g ∈ homogeneous m) :
    times f g ∈ homogeneous (n + m) := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem _ _ h h' =>
    obtain ⟨a,b,c,e,rfl⟩ := h
    obtain ⟨i,j,k,d,rfl⟩ := h'
    rw [times_X]
    exact X_mem (by omega)
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h h' | add_right _ _ _ _ _ _ h h' =>
    simp only [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ h h'
  | smul_left r _ _ _ _ h | smul_right r _ _ _ _ h =>
    simp only [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r h

theorem eval_times {m : ℕ} (x : Point) (hf : f ∈ homogeneous n) (hg : g ∈ homogeneous m) :
    eval x (times f g) = eval x f * eval x g := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem _ _ h h' =>
    obtain ⟨a,b,c,_,rfl⟩ := h
    obtain ⟨i,j,k,_,rfl⟩ := h'
    simp only [times_X, eval_X, monomial, pow_add]
    ring
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h h' | add_right _ _ _ _ _ _ h h' => simp [h, h', add_mul, mul_add]
  | smul_left r _ _ _ _ h | smul_right r _ _ _ _ h => simp [h]; ring

/-- Cartesian partial derivatives. -/
def deriv (j : Fin 3) : Poly →ₗ[ℝ] Poly :=
  Finsupp.linearCombination ℝ fun e =>
    ![(e.1 : ℝ) • X (e.1 - 1) e.2.1 e.2.2, (e.2.1 : ℝ) • X e.1 (e.2.1 - 1) e.2.2,
      (e.2.2 : ℝ) • X e.1 e.2.1 (e.2.2 - 1)] j

theorem deriv_X (j : Fin 3) (a b c : ℕ) : deriv j (X a b c) =
    ![(a : ℝ) • X (a - 1) b c, (b : ℝ) • X a (b - 1) c, (c : ℝ) • X a b (c - 1)] j := by
  simp [deriv, X]

theorem deriv_mem (j : Fin 3) (hf : f ∈ homogeneous (n + 1)) :
    deriv j f ∈ homogeneous n := by
  have term {i u v z : ℕ} (h : 0 < i → u + v + z = n) :
      (i : ℝ) • X u v z ∈ homogeneous n := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    exact Submodule.smul_mem _ _ (X_mem (h hi))
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,e,rfl⟩ := h
    rw [deriv_X]
    fin_cases j <;> exact term (by omega)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

private theorem second_product (x : ℝ) (a b : ℕ) :
    second (a+b) * x^(a+b-2) =
      second a * x^(a-2) * x^b + second b * x^(b-2) * x^a +
      2 * ((a : ℝ) * x^(a-1)) * ((b : ℝ) * x^(b-1)) := by
  have shift (i j : ℕ) : second i * x^(i-2) * x^j = second i * x^(i+j-2) := by
    rcases lt_or_ge i 2 with hi | hi
    · simp [second, show i - 1 = 0 by omega]
    rw [mul_assoc, ← pow_add, show i - 2 + j = i + j - 2 by omega]
  rw [shift, shift, add_comm b a]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [second]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [second]
  have hs : second (a+b) = second a + second b + 2 * a * b := by
    simp only [second, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb,
      Nat.cast_sub (show 1 ≤ a + b by omega), Nat.cast_one, Nat.cast_add]
    ring
  rw [hs, show x ^ (a+b-2) = x^(a-1) * x^(b-1) by
    rw [← pow_add, show a-1+(b-1) = a+b-2 by omega]]
  ring

theorem laplacian_product (x : Point) (hf : f ∈ homogeneous n) (hg : g ∈ homogeneous n) :
    eval x (laplacian (times f g)) =
      eval x (laplacian f) * eval x g + eval x (laplacian g) * eval x f +
      2 * ∑ j, eval x (deriv j f) * eval x (deriv j g) := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem _ _ h h' =>
    obtain ⟨a,b,c,_,rfl⟩ := h
    obtain ⟨i,j,k,_,rfl⟩ := h'
    simp only [times_X, laplacian_X, laplaceMono, map_add, map_smul, smul_eq_mul, eval_X,
      monomial, Fin.sum_univ_three, deriv_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ∀ u v w : Poly, ![u,v,w] 2 = w from fun _ _ _ => rfl]
    have hx := second_product (x 0) a i
    have hy := second_product (x 1) b j
    have hz := second_product (x 2) c k
    simp only [pow_add]
    linear_combination x 1^b * x 1^j * x 2^c * x 2^k * hx +
      x 0^a * x 0^i * x 2^c * x 2^k * hy + x 0^a * x 0^i * x 1^b * x 1^j * hz
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h h' | add_right _ _ _ _ _ _ h h' =>
    simp only [map_add, LinearMap.add_apply, h, h', add_mul, mul_add, Finset.sum_add_distrib]
    ring
  | smul_left r _ _ _ _ h | smul_right r _ _ _ _ h =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h, Fin.sum_univ_three]
    ring

end
end Max.Hypotheses.Electrostatics.TwoShell.Fischer
