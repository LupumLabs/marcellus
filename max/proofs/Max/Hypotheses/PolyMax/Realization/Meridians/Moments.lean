import Max.Hypotheses.PolyMax.Realization.Latitude
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Complex coordinates for spherical quadrature

Use height along the second coordinate and a complex transverse
coordinate. The monomials in height, transverse coordinate and its
conjugate suffice to test exactness for all real polynomials.
-/

namespace Max.Hypotheses.PolyMax.Realization.Meridians

open Electrostatics SpherePolynomial MeasureTheory Finset
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def transverse (x : Space) : ℂ := x 0 + x 2 * Complex.I

def mode (a b c : ℕ) (x : Space) : ℂ :=
  (x 1 : ℂ)^a * (transverse x)^b * (conj (transverse x))^c

theorem continuous_mode (a b c : ℕ) : Continuous (mode a b c) := by
  unfold mode transverse
  fun_prop

abbrev sphere := Metric.sphere (0 : Space) 1
abbrev σ := (volume : Measure Space).toSphere

def mean (f : Space → ℂ) := ⨍ x, f x.val ∂σ

theorem integrable_sphere {f : Space → ℂ} (h : Continuous f) :
    Integrable (fun x => f x.val) σ :=
  (h.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_scale (r : ℂ) (f : Space → ℂ) :
    mean (fun x => r * f x) = r * mean f := by
  simp only [mean, average_eq, integral_const_mul, Complex.real_smul]
  ring

theorem mean_real (f : Space → ℝ) :
    mean (fun x => (f x : ℂ)) = ↑(⨍ x, f x.val ∂σ) := by
  simp [mean, average_eq, integral_complex_ofReal, Complex.real_smul]

variable {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ}

private def Correct (p : ι → Space) (w : ι → ℝ) (f : Space → ℂ) : Prop :=
  Continuous f ∧ ∑ i, (w i : ℂ) * f (p i) = mean f

private theorem Correct.add {f g : Space → ℂ} (hf : Correct p w f) (hg : Correct p w g) :
    Correct p w (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  simp only [Pi.add_apply, mul_add, sum_add_distrib, hf.2, hg.2, mean, average_eq]
  rw [integral_add (integrable_sphere hf.1) (integrable_sphere hg.1), smul_add]

private theorem Correct.scale {f : Space → ℂ} (hf : Correct p w f) (r : ℂ) :
    Correct p w (r • f) := by
  refine ⟨continuous_const.mul hf.1, ?_⟩
  change ∑ i, (w i : ℂ) * (r * f (p i)) = mean (fun x => r * f x)
  rw [mean_scale, ← hf.2, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem expand (l : Space →ₗ[ℝ] ℝ) (z : Space) :
    l z = z 0 * l (EuclideanSpace.single 0 1) + z 1 * l (EuclideanSpace.single 1 1) +
      z 2 * l (EuclideanSpace.single 2 1) := by
  have eq : z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 +
      z 2 • EuclideanSpace.single 2 1 := by
    ext k
    fin_cases k <;> norm_num [PiLp.single_apply, Fin.ext_iff]
    rfl
  exact (congrArg l eq).trans (by simp)

private theorem affine_expansion {g : Space → ℝ} (hg : g ∈ affine Space) :
    ∃ A B C D : ℂ, ∀ x : Space,
      (g x : ℂ) = A + B * x 1 + C * transverse x + D * conj (transverse x) := by
  obtain ⟨r, l, h⟩ := mem_affine.mp hg
  let u (i : Fin 3) : ℂ := l (EuclideanSpace.single i 1)
  refine ⟨r, u 1, (u 0 - u 2 * Complex.I)/2, (u 0 + u 2 * Complex.I)/2, ?_⟩
  intro x
  rw [h, expand l x]
  apply Complex.ext <;> simp [u, transverse] <;> ring

private def times (f : Space → ℝ) (a b c : ℕ) (x : Space) := (f x : ℂ) * mode a b c x

theorem exact_of_modes {D : ℕ}
    (test : ∀ a b c : ℕ, a+b+c ≤ D →
      ∑ i, (w i : ℂ) * mode a b c (p i) = mean (mode a b c))
    (f : Space → ℝ) (hf : f ∈ space Space D) :
    ∑ i, w i * f (p i) = ⨍ x, f x.val ∂σ := by
  suffices h : ∀ a b c : ℕ, D+a+b+c ≤ D → Correct p w (times f a b c) by
    have eq := (h 0 0 0 (by omega)).2
    have t : times f 0 0 0 = fun x => (f x : ℂ) := by ext; simp [times, mode]
    rw [t, mean_real] at eq
    exact Complex.ofReal_injective (by simpa using eq)
  suffices h : ∀ n (g : Space → ℝ), g ∈ space Space n →
      ∀ a b c : ℕ, n+a+b+c ≤ D → Correct p w (times g a b c) from h _ f hf
  intro n g hg
  refine Submodule.pow_induction_on_left' (affine Space)
    (C := fun k g _ => ∀ a b c : ℕ, k+a+b+c ≤ D → Correct p w (times g a b c))
    ?_ ?_ ?_ hg
  · intro r a b c le
    have ok : Correct p w (mode a b c) := ⟨continuous_mode a b c, test _ _ _ (by omega)⟩
    exact ok.scale r
  · intro u v _ _ _ hu hv a b c le
    rw [show times (u+v) a b c = times u a b c + times v a b c by
      funext x; simp [times, add_mul]]
    exact (hu _ _ _ le).add (hv _ _ _ le)
  · intro u hu k v _ ih a b c le
    obtain ⟨e, r, s, t, eq⟩ := affine_expansion hu
    have step : times (u*v) a b c =
        e • times v a b c + r • times v (a+1) b c +
        s • times v a (b+1) c + t • times v a b (c+1) := by
      funext x
      simp only [times, mode, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Complex.ofReal_mul, pow_succ, eq]
      ring
    rw [step]
    exact ((((ih a b c (by omega)).scale e).add
      ((ih (a+1) b c (by omega)).scale r)).add ((ih a (b+1) c (by omega)).scale s)).add
      ((ih a b (c+1) (by omega)).scale t)

end
end Max.Hypotheses.PolyMax.Realization.Meridians
