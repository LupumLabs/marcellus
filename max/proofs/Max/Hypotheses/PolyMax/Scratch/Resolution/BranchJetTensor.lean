import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSphere
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Actual vector Taylor coefficients as ternary forms

The polynomial for each coordinate is the diagonal of the full
multilinear derivative, including the scale and factorial. Evaluating
the polynomial on any real vector recovers the line derivative at
the same base point. No analyticity along the whole line is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTensor

open MvPolynomial Finset BranchFormShear Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

abbrev Tensor (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => Space) Space

def standard (j : Fin 3) : Space := EuclideanSpace.single j 1

variable {k n : ℕ} {p : Fin n → Space} {c : Space}

def diagonal (A : Tensor k) (i : Fin 3) : Form :=
  ∑ w : Fin k → Fin 3, C ((A (standard ∘ w)) i) * ∏ j, X (w j)

theorem homogeneous (A : Tensor k) (i : Fin 3) : (diagonal A i).IsHomogeneous k := by
  apply IsHomogeneous.sum
  intro w _
  have h := IsHomogeneous.prod univ (fun j => (X (w j) : Form)) (fun _ => 1)
    (fun _ _ => isHomogeneous_X ℝ _)
  simpa using h.C_mul ((A (standard ∘ w)) i)

theorem expand (u : Space) : ∑ j, u j • standard j = u := by
  ext j
  simp [standard,Pi.single_apply]

theorem evaluate (A : Tensor k) (i : Fin 3) (u : Space) :
    eval u (diagonal A i) = A (fun _ => u) i := by
  have h := A.map_sum (α := fun _ => Fin 3) (fun _ j => u j • standard j)
  simp only [expand] at h
  rw [h,diagonal,map_sum,WithLp.ofLp_sum,Finset.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  rw [map_mul,eval_C,map_prod]
  simp only [eval_X]
  rw [A.map_smul_univ (fun j => u (w j)) (fun j => standard (w j)),
    PiLp.smul_apply,smul_eq_mul,mul_comm]
  rfl

private theorem comp {f : Space → Space} (L : ℝ →L[ℝ] Space) {k : ℕ}
    (hf : ContDiffAt ℝ k f (L 0)) : iteratedFDeriv ℝ k (f ∘ L) 0 =
      (iteratedFDeriv ℝ k f (L 0)).compContinuousLinearMap fun _ => L := by
  obtain ⟨s,mem,h⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U,sub,op,hx⟩ := mem_nhds_iff.mp mem
  have pre := op.preimage L.continuous
  have eq := L.iteratedFDerivWithin_comp_right (h.mono sub)
    op.uniqueDiffOn pre.uniqueDiffOn (x := 0) hx (i := k) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k pre (show 0 ∈ L ⁻¹' U from hx),
    iteratedFDerivWithin_of_isOpen k op hx] at eq

theorem line {f : Space → Space} (smooth : ContDiffAt ℝ k f c) (u : Space) :
    iteratedDeriv k (fun s : ℝ => f (c + s • u)) 0 =
      iteratedFDeriv ℝ k f c (fun _ => u) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ u
  let g (v) := f (c+v)
  have cs : ContDiffAt ℝ k f (c+L 0) := by simpa using smooth
  have smooth' : ContDiffAt ℝ k g (L 0) := cs.comp _ (f := fun y => c+y)
    (contDiffAt_const.add contDiffAt_id)
  change iteratedDeriv k (g ∘ L) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,comp L smooth',
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold g
  rw [iteratedFDeriv_comp_add_left,map_zero,add_zero]
  simp [L]

def tensor (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ) (k : ℕ) : Tensor k :=
  (r^k / (k.factorial:ℝ)) • iteratedFDeriv ℝ k (field p q) c

def jet (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ) (k : ℕ) :=
  diagonal (tensor p q c r k)

theorem physical (off : ∀ j, c ≠ p j) (q : Fin n → ℝ) (r : ℝ) (k : ℕ)
    (i : Fin 3) (u : Space) :
    eval u (jet p q c r k i) =
      ((r^k / (k.factorial:ℝ)) • iteratedDeriv k
        (fun s : ℝ => field p q (c + s • u)) 0) i := by
  rw [jet,evaluate,tensor,line (analyticAt_field off q).contDiffAt]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTensor
