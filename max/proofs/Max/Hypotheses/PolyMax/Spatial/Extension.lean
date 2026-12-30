import Max.Hypotheses.PolyMax.Spatial.Mean
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Finite harmonic extension by interpolation

The null powers span all polynomial restrictions of the same degree on
a sphere. Indeed a linear functional annihilating their values on an
unisolvent grid annihilates all affine products by moment recovery.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Electrostatics SpherePolynomial Planar Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {d : ℕ} {f : Space → ℝ}

def extensions (d : ℕ) : Submodule ℝ (Space → ℝ) where
  carrier := {g | g ∈ space Space d ∧ ∀ (m : ℕ) (p : Fin m → Space) (w : Fin m → ℝ)
    (a : Space), Rule p w a d → ∑ i, w i * g (p i) = (∑ i, w i) * g a}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro g h ⟨hg, eg⟩ ⟨hh, eh⟩
    refine ⟨Submodule.add_mem _ hg hh, fun m p w a r => ?_⟩
    simp only [Pi.add_apply, mul_add, sum_add_distrib, eg m p w a r, eh m p w a r]
  smul_mem' := by
    rintro c g ⟨hg, eg⟩
    refine ⟨Submodule.smul_mem _ _ hg, fun m p w a r => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (w _) c, ← mul_sum, eg m p w a r]
    ring

private theorem null_mem (z : NullDirection) (L : ℂ →ₗ[ℝ] ℝ) (k : ℕ) :
    (fun x => L (z.coord x ^ k)) ∈ space Space k := by
  induction k generalizing L with
  | zero => simpa using (const_mem (V := Space) (n := 0) (L 1))
  | succ k ih =>
    have lin (u : Space) : (fun x => ⟪u, x⟫) ∈ space Space 1 := by
      rw [space_one]
      exact ⟨0, innerₗ Space u, by simp⟩
    let M := L.comp (LinearMap.mulLeft ℝ Complex.I)
    have he (x : Space) : L (z.coord x ^ (k+1)) =
        L (z.coord x ^ k) * ⟪z.u, x⟫ + M (z.coord x ^ k) * ⟪z.v, x⟫ := by
      rw [pow_succ, show z.coord x ^ k * z.coord x =
          ⟪z.u, x⟫ • z.coord x ^ k + ⟪z.v, x⟫ • (Complex.I * z.coord x ^ k) by
            rw [Complex.real_smul, Complex.real_smul, z.coord_apply]; ring,
        map_add, map_smul, map_smul]
      simp [M, mul_comm]
    exact (funext he).symm ▸ (space Space (k+1)).add_mem
      (mul_mem (ih L) (lin z.u)) (mul_mem (ih M) (lin z.v))

private theorem null_extension (z : NullDirection) (L : ℂ →ₗ[ℝ] ℝ) {k : ℕ} (hk : k ≤ d) :
    (fun x => L (z.coord x ^ k)) ∈ extensions d := by
  refine ⟨mono hk (null_mem z L k), fun m p w a rule => ?_⟩
  have h := congrArg L (rule z k hk)
  rw [← Complex.ofReal_sum] at h
  simpa only [← Complex.real_smul, map_sum, map_smul, smul_eq_mul] using h

private theorem cancel_polynomial {ι : Type*} [Fintype ι] {p : ι → Space}
    (hf : f ∈ space Space d) (c : ι → ℝ) (hc : Cancels p (fun i => (c i : ℂ)) d) :
    ∑ i, c i * f (p i) = 0 := by
  revert c
  refine Submodule.pow_induction_on_left' (affine Space)
    (C := fun k g _ => ∀ c : ι → ℝ, Cancels p (fun i => (c i : ℂ)) k →
      ∑ i, c i * g (p i) = 0) ?_ ?_ ?_ hf
  · intro r c h
    rw [Cancels, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
    change ∑ i, c i * r = 0
    rw [← sum_mul, h, zero_mul]
  · intro x y i _ _ hx hy c h
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hx c h, hy c h, add_zero]
  · intro x hx i y _ hy c h
    obtain ⟨r, l, eq⟩ := mem_affine.mp hx
    let u := (InnerProductSpace.toDual ℝ Space).symm l.toContinuousLinearMap
    have e (v : Space) : ⟪u, v⟫ - -r = x v := by
      rw [eq, sub_neg_eq_add, add_comm]
      exact congrArg (r + ·) InnerProductSpace.toDual_symm_apply
    rw [Cancels] at h
    have cut' := h.2 u (-r)
    unfold cut at cut'
    simp only [e, ← Complex.ofReal_mul] at cut'
    simpa only [Pi.mul_apply, mul_assoc] using hy (fun i => c i * x (p i)) cut'

private theorem on_grid {m : ℕ} {p : Fin m → Space} (hp : ∀ i, ‖p i‖ = 1)
    (hf : f ∈ space Space d) : ∃ g ∈ extensions d, ∀ i, g (p i) = f (p i) := by
  let E := LinearMap.funLeft ℝ ℝ p
  suffices E f ∈ (extensions d).map E by
    obtain ⟨g, hg, eq⟩ := this
    exact ⟨g, hg, fun i => congrFun eq i⟩
  by_contra bad
  obtain ⟨L, ne, ker⟩ := Submodule.exists_le_ker_of_notMem bad
  let c (i : Fin m) := L (Pi.single i 1)
  have eval (h : Space → ℝ) : L (E h) = ∑ i, c i * h (p i) := by
    have eq : E h = ∑ i, h (p i) • Pi.single i (1 : ℝ) := by
      ext j
      simp [E, Finset.sum_apply, Pi.single_apply]
    rw [eq, map_sum]
    simp only [c, map_smul, smul_eq_mul, mul_comm]
  have vanish (z : NullDirection) (k) (hk : k ≤ d) :
      ∑ i, (c i : ℂ) * z.coord (p i) ^ k = 0 := by
    have test (A : ℂ →ₗ[ℝ] ℝ) : A (∑ i, (c i : ℂ) * z.coord (p i) ^ k) = 0 := by
      have zero := LinearMap.mem_ker.mp (ker (Submodule.mem_map.mpr
        ⟨_, null_extension z A hk, rfl⟩))
      rw [eval] at zero
      simpa only [← Complex.real_smul, map_sum, map_smul, smul_eq_mul] using zero
    exact Complex.ext (test Complex.reLm) (test Complex.imLm)
  have mass : ∑ i, c i = 0 := by
    let z : NullDirection := ⟨0, 0, by simp, rfl⟩
    simpa [← Complex.ofReal_sum] using vanish z 0 (Nat.zero_le _)
  have rule : Rule p c 0 d := by
    intro z k hk
    rw [vanish z k hk, ← Complex.ofReal_sum, mass, Complex.ofReal_zero, zero_mul]
  have sphere : EuclideanGeometry.Cospherical (Set.range p) := by
    refine ⟨0, 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [dist_zero_right, hp]
  exact ne ((eval f).trans (cancel_polynomial hf c (rule.cancel_sphere mass sphere)))

theorem exists_extension (hf : f ∈ space Space d) :
    ∃ g ∈ extensions d, ∀ x, ‖x‖ = 1 → g x = f x := by
  obtain ⟨m, p, hp, grid, _⟩ := exists_mean_grid d
  obtain ⟨g, hg, eq⟩ := on_grid hp hf
  refine ⟨g, hg, fun x hx => sub_eq_zero.mp ?_⟩
  exact grid _ ((space Space d).sub_mem hg.1 hf)
    (fun i => sub_eq_zero.mpr (eq i)) x hx

end
end Max.Hypotheses.PolyMax.Spatial
