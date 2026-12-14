import Max.Hypotheses.Electrostatics.PoissonFiftyMoments

/-! # A fifty-kernel Poisson realization

Fischer decomposition extends each monomial harmonically into the ball.
The extension differs from its boundary data by a multiple of the sphere
equation, so every functional satisfying the sphere relation agrees on
the two. Evaluating the extensions at the half-radius atoms gives
the Poisson mixture and its exact residual on the cubic Gram matrix.
-/

namespace Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty

open TwoShell TwoShell.Fischer Matrix

set_option autoImplicit false
noncomputable section

private theorem extend_homogeneous {n : ℕ} {f : Poly} (hf : f ∈ homogeneous n) :
    ∃ H : Poly, DegreeLE H n ∧ laplacian H = 0 ∧
      ∃ q : Poly, DegreeLE q (n - 2) ∧ f = H + (radial q - q) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨f, degree hf, laplacian_small hf (by decide), 0, by simp [DegreeLE], by simp⟩
    · exact ⟨f, degree hf, laplacian_small hf (by decide), 0, by simp [DegreeLE], by simp⟩
    obtain ⟨h, hh, hz, g, hg, rfl⟩ := decompose hf
    obtain ⟨H, hH, hZ, q, hq, he⟩ := ih n (by omega) hg
    refine ⟨h + H, (degree hh).add (fun e he => (hH e he).trans (by omega)), ?_,
      g + q, (degree hg).add (fun e he => (hq e he).trans (by omega)), ?_⟩
    · rw [map_add, hz, hZ, add_zero]
    · rw [map_add, he]
      abel

private theorem extend_monomial (e : Exponent) :
    ∃ H : Poly, DegreeLE H (e.1 + e.2.1 + e.2.2) ∧ laplacian H = 0 ∧
      ∃ q : Poly, DegreeLE q (e.1 + e.2.1 + e.2.2 - 2) ∧
        X e.1 e.2.1 e.2.2 = H + (radial q - q) :=
  extend_homogeneous (X_mem (a := e.1) (b := e.2.1) (c := e.2.2) rfl)

/-- Harmonic polynomial with boundary values given by the monomial `e`. -/
def extension (e : Exponent) : Poly := (extend_monomial e).choose

theorem extension_degree (e : Exponent) : DegreeLE (extension e) (e.1 + e.2.1 + e.2.2) :=
  (extend_monomial e).choose_spec.1

theorem extension_harmonic (e : Exponent) : laplacian (extension e) = 0 :=
  (extend_monomial e).choose_spec.2.1

private theorem extension_eq (e : Exponent) (L : Poly →ₗ[ℝ] ℝ)
    (h : ∀ a b c, a + b + c ≤ e.1 + e.2.1 + e.2.2 - 2 →
      L (radial (X a b c)) = L (X a b c)) :
    L (extension e) = L (X e.1 e.2.1 e.2.2) := by
  obtain ⟨q, hq, he⟩ := (extend_monomial e).choose_spec.2.2
  have hL : L (radial q) = L q := agree (L.comp radial) L h q hq
  rw [he, map_add, map_sub, hL, sub_self, add_zero]
  rfl

theorem extension_boundary (e : Exponent) (x : Point) (hx : radiusSq x = 1) :
    eval x (extension e) = monomial x e := by
  rw [extension_eq e (eval x), eval_X]
  intro a b c _
  rw [eval_radial _ (X_mem rfl), hx, one_mul]

private theorem extension_functional (e : Exponent) (he : e.1 + e.2.1 + e.2.2 ≤ 6)
    (m : Exponent → ℝ) (h : ∀ d : Exponent, d.1 + d.2.1 + d.2.2 ≤ 4 →
      m (d + (2, 0, 0)) + m (d + (0, 2, 0)) + m (d + (0, 0, 2)) = m d) :
    functional m (extension e) = m e := by
  rw [extension_eq e (functional m), functional_X]
  intro a b c habc
  simp only [radial_X, map_add, functional_X]
  exact h (a, b, c) (by change a + b + c ≤ 4; omega)

theorem area_origin (e : Exponent) (he : e.1 + e.2.1 + e.2.2 ≤ 6) :
    area e = eval 0 (extension e) := by
  rw [← extension_functional e he area area_radius]
  exact area_harmonic _ (fun d hd => (extension_degree e d hd).trans he) (extension_harmonic e)

def mixture (e : Exponent) : ℝ :=
  ∑ i, weight i * eval ((1 / 2 : ℝ) • direction i) (extension e)

theorem residual_identity (e : Exponent) (he : e.1 + e.2.1 + e.2.2 ≤ 6) :
    1001 / 1000 * area e - mixture e = 1 / 1000 * Motzkin.moment e := by
  rw [← extension_functional e he area area_radius,
    ← extension_functional e he Motzkin.moment moment_radius]
  exact mixture_harmonic _ (fun d hd => (extension_degree e d hd).trans he) (extension_harmonic e)

def poissonGram : Matrix Index Index ℝ := of fun i j => mixture (basis i + basis j)

theorem matrix_identity :
    (1001 / 1000 : ℝ) • areaGram - poissonGram = (1 / 1000 : ℝ) • gram := by
  ext i j
  apply residual_identity
  have hi := (mem_range_basis _).mp ⟨i, rfl⟩
  have hj := (mem_range_basis _).mp ⟨j, rfl⟩
  simp only [Prod.fst_add, Prod.snd_add]
  omega

end
end Max.Hypotheses.Electrostatics.Motzkin.PoissonFifty
