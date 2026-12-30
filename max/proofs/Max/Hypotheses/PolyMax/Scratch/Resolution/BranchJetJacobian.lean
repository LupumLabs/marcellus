import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTensor
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! # Differentiating the polynomial of a physical field jet

The partial derivative of the diagonal polynomial is the sum over
all locations of a single changed vector. Analyticity of the physical
field makes all terms equal. Moving that vector into the last slot
leaves exactly a higher derivative of the physical Jacobian.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetJacobian

open MvPolynomial Finset BranchFormShear BranchJetTensor Electrostatics
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {p : Fin n → Space} {c : Space}

theorem differentiate (P : Form) (j : Fin 3) (u : Space) :
    HasDerivAt (fun s : ℝ => eval (u + s • standard j : Space) P)
      (eval u (pderiv j P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const (0:ℝ) a)
  | add P Q h k => simpa only [map_add] using h.fun_add k
  | mul_X P i h =>
    have d : HasDerivAt (fun s : ℝ => (u + s • standard j : Space) i) (standard j i) 0 := by
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,one_mul] using
        ((hasDerivAt_id' (0:ℝ)).mul_const (standard j i)).const_add (u i)
    by_cases same : i = j <;>
      simpa [pderiv_mul,pderiv_X,Pi.single_apply,standard,same,add_comm,mul_comm] using h.fun_mul d

theorem slots (A : Tensor k) (i j : Fin 3) (u : Space) :
    eval u (pderiv j (diagonal A i)) =
      (∑ l, A (Function.update (fun _ => u) l (standard j))) i := by
  let g (s : ℝ) (_ : Fin k) := u + s • standard j
  have dg : HasDerivAt g (fun _ => standard j) 0 := by
    apply hasDerivAt_pi.mpr
    intro l
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (standard j)).const_add u
  have d := (A.hasFDerivAt _).comp_hasDerivAt _ dg
  have e := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt _ d
  rw [ContinuousMultilinearMap.linearDeriv_apply,show g 0 = fun _ => u by ext; simp [g]] at e
  apply (differentiate _ _ _).unique
  simp only [evaluate]
  exact e

private theorem replace {I : Type} [DecidableEq I] (j l : I) (u v : Space) :
    Function.update (fun _ : I => u) l v =
      Function.update (fun _ : I => u) j v ∘ Equiv.swap l j := by
  ext i : 1
  by_cases h : i = l
  · simp [h]
  simp [h,Function.update_apply,Equiv.swap_apply_def]
  split <;> grind

theorem jacobian (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (r : ℝ) (k : ℕ)
    (i j : Fin 3) (u : Space) :
    eval u (pderiv j (jet p q c r (k+1) i)) =
      (k+1:ℕ) * (r^(k+1) / ((k+1).factorial:ℝ)) *
        (iteratedFDeriv ℝ k (fderiv ℝ (field p q)) c (fun _ => u) (standard j)) i := by
  let a := Fin.last k
  let v := Function.update (fun _ : Fin (k+1) => u) a (standard j)
  have sym : ContDiffAt ℝ ω (field p q) c := (analyticAt_field off q).contDiffAt
  have eq (l : Fin (k+1)) :
      tensor p q c r (k+1) (Function.update (fun _ => u) l (standard j)) =
      tensor p q c r (k+1) v := by
    rw [replace a l]
    simp only [tensor,ContinuousMultilinearMap.smul_apply,sym.iteratedFDeriv_comp_perm,v]
  rw [jet,slots]
  simp_rw [eq]
  rw [sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,PiLp.smul_apply,
    smul_eq_mul]
  simp only [tensor,ContinuousMultilinearMap.smul_apply,v,a,iteratedFDeriv_succ_apply_right,
    Fin.init_update_last,Function.update_self,PiLp.smul_apply,smul_eq_mul,mul_assoc]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetJacobian
