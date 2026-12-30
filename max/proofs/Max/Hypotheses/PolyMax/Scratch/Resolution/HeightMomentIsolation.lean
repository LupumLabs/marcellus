import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentSecant

/-! # Isolating a single atom by the secant determinant

For a signed measure supported on distinct equilibria in one small
box, let M bound all its coordinate moments after rescaling. At each
equilibrium the absolute mass times the absolute relative determinant
is at most 2^21 M. The price is independent of the number of sources,
the sample size and the separation, including for arbitrary real data.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentIsolation

open Electrostatics Conditioned BranchFlatMoment BranchFlatCost HeightMomentKernel
open HeightMomentSecant LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {n : ℕ} {p : Fin n → Space}
  {q : Fin n → ℝ} {x c : Space} {R M : ℝ}

theorem entries (box : UnitBox v) (a : ι) (pos : 0 < R)
    (tiny : ∀ i, 64*R ≤ dist x (p i)) (q : Fin n → ℝ) (j k : Fin 3) :
    Cost v (fun i => matrix p q x (delta v a i) (2*R) j k) (56 * slope p q x) := by
  have one (l : Fin n) : Cost v (fun i => q l / dist x (p l)^3 *
      entry (NormedSpace.normalize (x-p l)) (delta v a i) (2*R/dist x (p l)) j k)
      (56 * (|q l| / dist x (p l)^3)) := by
    have near := tiny l
    have hd : 0 < dist x (p l) := by linarith
    have unit := NormedSpace.norm_normalize (sub_ne_zero.mpr (dist_pos.mp hd))
    have small : 32*(2*R/dist x (p l)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hd]
      linarith
    refine ((cost box (centered box a) unit (by positivity) small j k).scale _).mono ?_
    rw [abs_div, abs_of_pos (by positivity : 0 < dist x (p l)^3), mul_comm]
  simpa only [matrix, Matrix.of_apply, Conditioned.slope, mul_sum] using total one

theorem determinant {D : ι → Mat} {B : ℝ}
    (h : ∀ j k, Cost v (fun i => D i j k) B) : Cost v (fun i => (D i).det) (6*B^3) := by
  have triple (a b c : Fin 3) := ((h 0 a).mul (h 1 b)).mul (h 2 c)
  have first := ((triple 0 1 2).sub (triple 0 2 1)).sub (triple 1 0 2)
  have both := ((first.add (triple 1 2 0)).add (triple 2 0 1)).sub (triple 2 1 0)
  exact (both.mono (le_of_eq (by ring))).congr fun i => (Matrix.det_fin_three (D i)).symm

def point (c : Space) (R : ℝ) (v : ι → Space) (i : ι) := c + R • v i

omit [Fintype ι] in
theorem step (a i : ι) :
    point c R v a + (2*R) • delta v a i = point c R v i := by
  rw [point, point, delta, smul_smul, show 2*R*(2:ℝ)⁻¹ = R by ring, smul_sub]
  abel

theorem isolate (live : ∃ i, q i ≠ 0) (box : UnitBox v) (pos : 0 < R)
    (inj : Function.Injective (point c R v))
    (roots : ∀ i, Equilibrium p q (point c R v i))
    (a : ι) (tiny : ∀ i, 64*R ≤ dist (point c R v a) (p i))
    {u : ι → ℝ} (hm : 0 ≤ M) (profile : Profile v u M) :
    |u a| * |relative p q (point c R v a)| ≤ 2^21 * M := by
  classical
  let x := point c R v a
  let D (i : ι) := matrix p q x (delta v a i) (2*R)
  have off (i : ι) (ne : i ≠ a) : (D i).det = 0 := by
    apply vanish (roots a)
    · rw [step]; exact roots i
    rw [step]
    exact inj.ne ne
  have diag : (D a).det = (fderiv ℝ (field p q) x).det := by
    have z : delta v a a = 0 := by simp [delta]
    rw [show D a = matrix p q x (delta v a a) (2*R) from rfl, z]
    exact diagonal (roots a).1 q _
  have h := (determinant (D := D) (entries box a pos tiny q)).control hm profile 0
  rw [moment, sum_eq_single_of_mem a (mem_univ a) (fun i _ ne => by simp [off i ne]),
    mon_zero, mul_one, diag, abs_mul] at h
  have sp : 0 < slope p q x := slope_pos live (roots a).1
  have transfer : |u a| * |relative p q x| =
      (|u a| * |(fderiv ℝ (field p q) x).det|) / slope p q x ^ 3 := by
    rw [relative, abs_mul _ (ContinuousLinearMap.det _),
      abs_of_pos (by positivity : 0 < (slope p q x)⁻¹ ^ 3)]
    field_simp
  rw [transfer, div_le_iff₀ (by positivity : 0 < slope p q x ^ 3)]
  exact h.trans (by nlinarith only [mul_nonneg (pow_nonneg sp.le 3) hm])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentIsolation
