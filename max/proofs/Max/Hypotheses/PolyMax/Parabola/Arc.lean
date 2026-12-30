import Max.Hypotheses.PolyMax.Parabola.Turn
import Max.Hypotheses.PolyMax.Projective.Level.Local

/-! # Nondegenerate equilibria on the curve of three vanishing rows -/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set Filter Topology
open scoped Classical ComplexConjugate

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments Finset

variable {n : ℕ} {t c : Fin (n+1) → ℝ} {x : Space}

private theorem eval_conj (Q : ℝ[X]) (u : ℂ) :
    (Q.map Complex.ofRealHom).eval (conj u) = conj ((Q.map Complex.ofRealHom).eval u) := by
  rw [eval_map,eval_map,hom_eval₂]
  congr 1
  exact RingHom.ext fun r => (Complex.conj_ofReal r).symm

/-- A nondegenerate equilibrium off the plane shares no root with the Cauchy numerator. -/
theorem free (h : x ∈ outside t c)
    (nd : HasNondegenerateHessianAt (potential c (site ∘ t)) x) :
    Level.Free t c (3/2) (quartic x) := by
  intro u root zero
  rcases lt_trichotomy u.im 0 with neg | real | pos
  · refine degenerate h ⟨conj u,by simpa using neg,?_,?_⟩ nd
    · rw [eval_conj,root,map_zero]
    · have eq := congrArg (starRingEnd ℂ) zero
      simpa [map_sum,map_div₀] using eq
  · have eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using real)
    rw [eq] at root
    have bad := (eval_map_apply (p := quartic x) Complex.ofRealHom u.re).symm.trans root
    exact (positive h.2 u.re).ne' (Complex.ofReal_eq_zero.mp bad)
  · exact degenerate h ⟨u,pos,root,zero⟩ nd

/-- At a nondegenerate equilibrium every nonzero tangent direction of the
three rows moves the cubic coefficient. -/
theorem tangent_cubic (h : x ∈ outside t c)
    (nd : HasNondegenerateHessianAt (potential c (site ∘ t)) x) {P : ℝ[X]}
    (tan : Level.Tangent t c (3/2) 1 (quartic x) P) (ne : P ≠ 0) : P.coeff 3 ≠ 0 := by
  intro zero
  refine ne ((hessian_iff_drift h).mp nd P ?_ tan.2)
  refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rcases Nat.lt_or_ge 3 N with big | small
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le tan.1 big)
  · obtain rfl : N = 3 := by omega
    exact zero

/-- A nondegenerate equilibrium off the plane lies on a continuously differentiable
arc of the three rows, parametrized by the third moment. Nearby quartics with the
three rows all lie on it, and its cubic coefficient crosses zero at nonzero speed. -/
theorem crossing (h : x ∈ outside t c)
    (nd : HasNondegenerateHessianAt (potential c (site ∘ t)) x) :
    ∃ γ : ℝ → Fin (2*1+2) → ℝ, Level.poly 1 (γ (third t c x)) = quartic x ∧
      ContDiffAt ℝ 1 γ (third t c x) ∧
      (∀ᶠ s in 𝓝 (third t c x), Level.poly 1 (γ s) ∈ Level.level t c (3/2) 1 s) ∧
      (∀ᶠ p in 𝓝 (γ (third t c x)), Level.poly 1 p ∈ Phase.rows t c (3/2) 2 3 →
        p = γ (Level.top t c (3/2) 1 (Level.poly 1 p))) ∧
      γ (third t c x) 3 = 0 ∧ deriv (fun s => γ s 3) (third t c x) ≠ 0 := by
  have mem := (quartic_mem_level h).1
  have chart : Level.poly 1 (fun i => (quartic x).coeff i) = quartic x :=
    Level.poly_coeff mem.1 mem.2.1
  obtain ⟨γ,base,smooth,lvl,uniq,v,dγ,tan,one⟩ :=
    Level.arc (chart.symm ▸ mem) (chart.symm ▸ free h nd) (by norm_num : (3/2 : ℝ) ≠ 0)
  rw [chart,top_quartic] at base smooth lvl dγ
  rw [chart] at tan one
  refine ⟨γ,by rw [base,chart],smooth,lvl,by rwa [base],by rw [base]; exact cubic_zero x,?_⟩
  have ne : (∑ i : Fin (2*1+2), C (v i) * X ^ (i : ℕ)) ≠ 0 := by
    intro zero
    rw [zero] at one
    simp [Level.drift] at one
  have c3 : (∑ i : Fin (2*1+2), C (v i) * X ^ (i : ℕ)).coeff 3 = v 3 := Level.lower_coeff v 3
  rw [(hasDerivAt_pi.mp dγ 3).deriv,← c3]
  exact tangent_cubic h nd tan ne

end
end Max.Hypotheses.PolyMax.Parabola
