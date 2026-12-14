import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery.Scalar
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.NativeComparison
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! The recovered tensor stream on the original five squares. Both left-column fine cells
use one physical tangential polynomial. The field belongs to the existing native tensor space. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery

open Polynomial RectangularSweep RectangularSweep.Reflection RectangularSweep.NativeComparison

noncomputable section

def tensorStream (p q : ℝ[X]) : Stream :=
  ⟨fun z => p.eval z.re * q.eval z.im, by
    have smoothEval (r : ℝ[X]) : ContDiff ℝ 1 (fun x : ℝ => r.eval x) := by
      simpa only [coe_aeval_eq_eval] using r.contDiff_aeval (𝕜 := ℝ) 1
    exact ((smoothEval p).comp Complex.reCLM.contDiff).mul
      ((smoothEval q).comp Complex.imCLM.contDiff)⟩

theorem tensorStream_mem {n : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    tensorStream p q ∈ tensorStreams n := by
  have gen (i j : Fin (n + 1)) : tensorStream (X ^ i.val) (X ^ j.val) ∈ tensorStreams n := by
    apply Submodule.subset_span
    refine ⟨(i,j), Subtype.ext (funext fun z => ?_)⟩
    change z.re ^ i.val * z.im ^ j.val = (X ^ i.val : ℝ[X]).eval z.re * (X ^ j.val : ℝ[X]).eval z.im
    simp
  have ltDeg (r : ℝ[X]) (hr : r.natDegree ≤ n) : r ∈ degreeLT ℝ (n + 1) :=
    mem_degreeLT.mpr ((degree_le_of_natDegree_le hr).trans_lt (by exact_mod_cast Nat.lt_succ_self n))
  let c := degreeLTEquiv ℝ (n + 1) ⟨p, ltDeg p hp⟩
  let d := degreeLTEquiv ℝ (n + 1) ⟨q, ltDeg q hq⟩
  have hs : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (c i * d j) • tensorStream (X ^ i.val) (X ^ j.val)) ∈ tensorStreams n :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (gen i j)
  convert hs using 1
  apply Subtype.ext
  funext z
  change p.eval z.re * q.eval z.im = _
  rw [eval_eq_sum_degreeLTEquiv (ltDeg p hp), eval_eq_sum_degreeLTEquiv (ltDeg q hq),
    Finset.sum_mul]
  simp only [c, d, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, tensorStream, eval_pow, eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Cell order is coarse, lower-left, lower-right, upper-right, upper-left. -/
def join (coarse fine tangential : ℝ[X]) : State :=
  ![tensorStream coarse tangential, tensorStream fine tangential, 0, 0, tensorStream fine tangential]

theorem rot_tensorStream (p q : ℝ[X]) (z : ℂ) :
    rot (tensorStream p q) z =
      ⟨p.eval z.re * q.derivative.eval z.im, -(p.derivative.eval z.re * q.eval z.im)⟩ := by
  have dx := (p.hasDerivAt z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have dy := (q.hasDerivAt z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hd := dx.mul dy
  change HasFDerivAt (tensorStream p q).val _ z at hd
  apply Complex.ext <;> simp [rot, hd.fderiv, add_apply, smul_apply, smul_eq_mul, mul_comm]

/-- In physical units the two fine normal fields are the two restrictions of one coarse
normal polynomial. The component here is the positive-coordinate normal on the hanging face. -/
theorem both_half_normals {c f b : ℝ[X]} (h : c.eval 1 = f.eval 1) (t : ℝ) :
    let N := C (c.eval 1) * b.derivative
    (rot (join c f b 1) ⟨1, t/2⟩).re = (lowerHalf N).eval t ∧
    (rot (join c f b 4) ⟨1, (1+t)/2⟩).re = (upperHalf N).eval t := by
  change (rot (tensorStream f b) _).re = _ ∧ (rot (tensorStream f b) _).re = _
  simp only [rot_tensorStream, lowerHalf, upperHalf, eval_comp, eval_mul, eval_C,
    eval_X, eval_add, eval_one, h]
  constructor <;> congr 2 <;> ring

theorem join_glued {c f b : ℝ[X]} (hc : c.eval 0 = 0) (hf : f.eval (3/2) = 0)
    (hi : c.eval 1 = f.eval 1) (hb : b.eval 0 = 0) (ht : b.eval 1 = 0) :
    join c f b ∈ Glued := by
  intro t _ j
  fin_cases j
  · change c.eval 0 * b.eval t = 0; rw [hc, zero_mul]
  · change c.eval t * b.eval 0 = 0; rw [hb, mul_zero]
  · change c.eval t * b.eval 1 = 0; rw [ht, mul_zero]
  · change f.eval _ * b.eval 0 = 0; rw [hb, mul_zero]
  · rfl
  · rfl
  · rfl
  · rfl
  · change f.eval _ * b.eval 1 = 0; rw [ht, mul_zero]
  · change c.eval 1 * b.eval _ - f.eval 1 * b.eval _ = 0; rw [hi, sub_self]
  · change c.eval 1 * b.eval _ - f.eval 1 * b.eval _ = 0; rw [hi, sub_self]
  · change f.eval (3/2) * b.eval _ - 0 = 0; rw [hf, zero_mul, sub_zero]
  · exact sub_self 0
  · change 0 - f.eval (3/2) * b.eval _ = 0; rw [hf, zero_mul, sub_zero]
  · exact sub_self _

private theorem join_degree {n : ℕ} {c f b : ℝ[X]}
    (hc : c.natDegree ≤ n) (hf : f.natDegree ≤ n) (hb : b.natDegree ≤ n) :
    join c f b ∈ cellStreams (tensorStreams n) := by
  intro i _
  fin_cases i
  · exact tensorStream_mem hc hb
  · exact tensorStream_mem hf hb
  · exact (tensorStreams n).zero_mem
  · exact (tensorStreams n).zero_mem
  · exact tensorStream_mem hf hb

def affine (p : ℝ[X]) (α β : ℝ) := p.comp (C α * X + C β)

@[simp] theorem affine_eval (p : ℝ[X]) (α β t : ℝ) :
    (affine p α β).eval t = p.eval (α * t + β) := by simp [affine, eval_comp]

/-- The scalar has unit amplitude and its physical derivative acquires the signed dilation. -/
theorem affine_derivative (p : ℝ[X]) (α β : ℝ) :
    (affine p α β).derivative = C α * affine p.derivative α β := by
  simp [affine, derivative_comp, derivative_add]

private theorem affine_degree (p : ℝ[X]) (α β : ℝ) : (affine p α β).natDegree ≤ p.natDegree := by
  rw [affine, natDegree_comp, natDegree_add_C]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.natDegree
    ((natDegree_C_mul_le α X).trans natDegree_X.le)

/-- Physical dilation `D = k²`. The lengths in the recovered variable are `D` and `D/2`. -/
def recoveredState (D : ℝ) (n : ℕ) (c f b : ℕ → ℝ) : State :=
  join (affine (recover D n c) (-D) D) (affine (recover (D/2) n f) D (-D))
    (affine (recover D n b) D 0)

theorem recoveredState_mem {D : ℝ} (hD : 0 < D) (n : ℕ) {c f b : ℕ → ℝ}
    (hc : terminalZeros n c) (hf : terminalZeros n f) (hb : terminalZeros n b)
    (hi : c 0 = f 0) (h0 : b 0 = 0) :
    recoveredState D n c f b ∈ Glued ⊓ cellStreams (tensorStreams n) := by
  have ec := (traces_iff_terminal_zeros hD n c).mpr hc
  have ef := (traces_iff_terminal_zeros (by positivity : 0 < D/2) n f).mpr hf
  have eb := (traces_iff_terminal_zeros hD n b).mpr hb
  constructor
  · apply join_glued
    · simpa using ec.2
    · simpa [show D * (3/2) + -D = D/2 by ring] using ef.2
    · simp [ec.1, ef.1, hi]
    · simp [eb.1, h0]
    · simpa using eb.2
  · exact join_degree ((affine_degree ..).trans (recover_degree_le ..))
      ((affine_degree ..).trans (recover_degree_le ..))
      ((affine_degree ..).trans (recover_degree_le ..))

/-- Rotation of the recovered stream is an actual physical native field of order `k`. -/
theorem recovered_native {k : ℕ} (hk : 0 < k) {c f b : ℕ → ℝ}
    (hc : terminalZeros (k + 1) c) (hf : terminalZeros (k + 1) f)
    (hb : terminalZeros (k + 1) b) (hi : c 0 = f 0) (h0 : b 0 = 0) :
    field (recoveredState ((k : ℝ)^2) (k + 1) c f b) ∈ nativeTensor k := by
  exact ⟨_, recoveredState_mem (by positivity) _ hc hf hb hi h0, rfl⟩

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery
