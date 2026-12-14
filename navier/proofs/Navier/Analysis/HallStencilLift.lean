import Navier.Analysis.HallStencilReadout
import Navier.Analysis.HallStencilFourier
import Navier.Analysis.HallRadiusModal
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Lifting strict Hall mode bounds to all live physical fields

Parseval is applied separately to the supply, the generator pairing and the
actual storage penalty. Modes of zero speed vanish on a live input. Every
nonzero input has a nonzero readout, which supplies all three strict gaps.
-/

namespace Navier.Analysis.Hall.Stencil

open Matrix
open scoped Polynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n]

def spectrum (X : Site n → ℝ) (k : Frequency n) := readout (magnetic k) (velocity k) X

def Amplitudes.dot (p q : Amplitudes) : ℝ := p.x * q.x + p.v * q.v + p.y * q.y + p.w * q.w

theorem parseval_fields (X Y : Site n → ℝ) :
    (∑ k, (spectrum X k).dot (spectrum Y k)) = n * (X ⬝ᵥ Y) := by
  have hd : X ⬝ᵥ Y = field X 0 ⬝ᵥ field Y 0 + field X 1 ⬝ᵥ field Y 1 +
      field X 2 ⬝ᵥ field Y 2 + field X 3 ⬝ᵥ field Y 3 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, field]
  simp only [spectrum, readout, Amplitudes.dot, Finset.sum_add_distrib, (parseval _ _).1,
    (parseval _ _).2, hd, mul_add]

def modeResidual (l : ℝ) (p u g : Amplitudes) : ℝ :=
  -(p.x ^ 2 + p.v ^ 2) + 7 / 5 * (p.y ^ 2 + p.w ^ 2) + 4 * l * u.dot g -
  15 / 4 * ((u.y - 6 / 5 * p.y) ^ 2 + (u.w - 6 / 5 * p.w) ^ 2)

/-- Identity for an arbitrary ambient storage matrix, even one which
does not preserve the live subspace. -/
theorem parseval_residual (l : ℝ) (A : Matrix (Site n) (Site n) ℝ) (X : Site n → ℝ) :
    (∑ k, modeResidual l (spectrum X k) (spectrum (A *ᵥ X) k) (spectrum (generator X) k)) =
      n * physical l A X := by
  let Y := A *ᵥ X - (6 / 5 : ℝ) • X
  have hy (k : Frequency n) : (spectrum (A *ᵥ X) k).y - 6 / 5 * (spectrum X k).y =
      (spectrum Y k).y := by
    change _ = magnetic k ⬝ᵥ (field (A *ᵥ X) 2 - (6 / 5 : ℝ) • field X 2)
    rw [dotProduct_sub, dotProduct_smul]
    rfl
  have hw (k : Frequency n) : (spectrum (A *ᵥ X) k).w - 6 / 5 * (spectrum X k).w =
      (spectrum Y k).w := by
    change _ = velocity k ⬝ᵥ (field (A *ᵥ X) 3 - (6 / 5 : ℝ) • field X 3)
    rw [dotProduct_sub, dotProduct_smul]
    rfl
  simp only [modeResidual, hy, hw, sq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, parseval_fields]
  simp only [spectrum, readout, (parseval _ _).1, (parseval _ _).2, physical, Y]
  ring

def ModeStrict (l s : ℝ) (c u z f : ℝ[X]) : Prop :=
  Hall.Radius.Strict l s (c.eval (s ^ 2) * s) (u.eval (s ^ 2))
    (z.eval (s ^ 2)) (f.eval (s ^ 2) * s)

private theorem gaps {l s : ℝ} {c u z f : ℝ[X]} (strict : ModeStrict l s c u z f)
    (p : Amplitudes) (hp : p ≠ ⟨0, 0, 0, 0⟩) :
    let q := p.store (c.eval (s ^ 2) * s) (u.eval (s ^ 2)) (z.eval (s ^ 2)) (f.eval (s ^ 2) * s)
    0 < modeResidual l p q (p.skew s) ∧ 0 < p.dot q - 1 / 2 * p.dot p ∧
      0 < 2 * p.dot p - p.dot q := by
  have h : p.x ≠ 0 ∨ p.v ≠ 0 ∨ p.y ≠ 0 ∨ p.w ≠ 0 := by
    by_contra! bad
    exact hp (Amplitudes.ext bad.1 bad.2.1 bad.2.2.1 bad.2.2.2)
  have hr := strict.1 p.x p.v p.y p.w h
  have hs := strict.2 p.x p.v p.y p.w h
  dsimp only
  constructor
  · unfold modeResidual Amplitudes.dot Amplitudes.store Amplitudes.skew
    unfold residual linearPart pairing at hr
    convert hr using 1
    ring
  · unfold energy pairing at hs
    simp only [Amplitudes.dot, Amplitudes.store, sub_pos, ← sq]
    constructor <;> linarith only [hs.1, hs.2]

private theorem has_readout {X : Site n → ℝ} (hx : X ≠ 0) :
    ∃ k, spectrum X k ≠ ⟨0, 0, 0, 0⟩ := by
  by_contra! h
  have eq := parseval_fields X X
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp [h, Amplitudes.dot, hn, dotProduct_self_eq_zero, hx] at eq

/-- No normalization of the individual Fourier columns is required. The
common Parseval factor cancels from the residual and both window tests. -/
theorem strict_of_modes (hn : 2 ∣ n) {l : ℝ} {c u z f : ℝ[X]}
    (strict : ∀ k : Frequency n, 0 < speed k → ModeStrict l (speed k) c u z f) :
    Strict l (ambient n c u z f) := by
  refine ⟨symmetric _ _ _ _, fun _ => ambient_live hn c u z f, ?_⟩
  intro X live hx
  let A := ambient n c u z f
  let r (k : Frequency n) :=
    modeResidual l (spectrum X k) (spectrum (A *ᵥ X) k) (spectrum (generator X) k)
  let lo (k : Frequency n) := (spectrum X k).dot (spectrum (A *ᵥ X) k) -
    1 / 2 * (spectrum X k).dot (spectrum X k)
  let hi (k : Frequency n) := 2 * (spectrum X k).dot (spectrum X k) -
    (spectrum X k).dot (spectrum (A *ᵥ X) k)
  have pos (k : Frequency n) (hk : spectrum X k ≠ ⟨0, 0, 0, 0⟩) :
      0 < r k ∧ 0 < lo k ∧ 0 < hi k := by
    have hs : 0 < speed k := by
      refine lt_of_le_of_ne (abs_nonneg _) fun hz => hk (readout_live hn live ?_)
      exact hz.symm ▸ waves k
    simp only [r, lo, hi, spectrum, A, (waves k).readout_ambient, (waves k).readout_generator]
    exact gaps (strict k hs) _ hk
  have nonneg (k : Frequency n) : 0 ≤ r k ∧ 0 ≤ lo k ∧ 0 ≤ hi k := by
    by_cases hk : spectrum X k = ⟨0, 0, 0, 0⟩
    · unfold spectrum at hk
      simp [r, lo, hi, spectrum, A, (waves k).readout_ambient, (waves k).readout_generator,
        hk, modeResidual, Amplitudes.store, Amplitudes.skew, Amplitudes.dot]
    · exact ⟨(pos k hk).1.le, (pos k hk).2.1.le, (pos k hk).2.2.le⟩
  obtain ⟨k, hk⟩ := has_readout hx
  have hr : 0 < ∑ i, r i := Finset.sum_pos' (fun i _ => (nonneg i).1)
    ⟨k, Finset.mem_univ _, (pos k hk).1⟩
  have hl : 0 < ∑ i, lo i := Finset.sum_pos' (fun i _ => (nonneg i).2.1)
    ⟨k, Finset.mem_univ _, (pos k hk).2.1⟩
  have hu : 0 < ∑ i, hi i := Finset.sum_pos' (fun i _ => (nonneg i).2.2)
    ⟨k, Finset.mem_univ _, (pos k hk).2.2⟩
  have np : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  unfold r at hr
  rw [parseval_residual] at hr
  simp only [lo, hi, Finset.sum_sub_distrib, ← Finset.mul_sum, parseval_fields] at hl hu
  refine ⟨pos_of_mul_pos_right hr np.le, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ np.le
    change (n : ℝ) * (1 / 2 * (X ⬝ᵥ X)) < n * (X ⬝ᵥ (A *ᵥ X))
    linarith only [hl]
  · apply lt_of_mul_lt_mul_left _ np.le
    change (n : ℝ) * (X ⬝ᵥ (A *ᵥ X)) < n * (2 * (X ⬝ᵥ X))
    linarith only [hu]

end
end Navier.Analysis.Hall.Stencil

/-- info: 'Navier.Analysis.Hall.Stencil.parseval_fields' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.parseval_fields

/-- info: 'Navier.Analysis.Hall.Stencil.parseval_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.parseval_residual

/-- info: 'Navier.Analysis.Hall.Stencil.strict_of_modes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.strict_of_modes
