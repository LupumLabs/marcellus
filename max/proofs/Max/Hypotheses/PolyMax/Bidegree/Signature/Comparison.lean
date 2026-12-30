import Max.Hypotheses.PolyMax.Bidegree.Signature.Family
import Max.Hypotheses.PolyMax.Bidegree.Signature.Index
import Max.Hypotheses.PolyMax.Bidegree.Signature.Projection
import Max.Hypotheses.PolyMax.Bidegree.Stability

/-! # Comparison with a fiber attaining the full real degree -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Filter Topology

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {D : α ⊕ β → Degree} {H : Form α β} {e : Degree}
    {F U W : Point α β → α ⊕ β → ℝ}

variable {h : Degree} {m : ℕ} {x : Fin m → Point α β}

open Polynomial in
theorem comparison (G : Grid α β h)
    (degF : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (degU : ∀ i, (fun z => U z i) ∈ level α β (D i))
    (degW : ∀ i, (fun z => W z i) ∈ level α β (D i))
    (degH : H ∈ level α β e) (le : ∀ i, D i ≤ h) (fits : e + ∑ i, D i ≤ h)
    (inj : Function.Injective x) (geometric : ∀ i, F (x i) + U (x i) + W (x i) = 0 ∧
      Function.Bijective (fderiv ℝ (fun z => F z + U z + W z) (x i))) :
    let L := fun (t : ℝ) z => F z + t • U z + t^2 • W z
    ∃ K : ℝ → Kernel α β,
      (∀ t, PairBound (Fintype.card α,Fintype.card β) (e + ∑ i, D i) (K t)) ∧
      (∀ t x, K t x x = ((1-t)*H x+t) * (jacobian (L t) x).det) ∧
      ∀ᶠ t : ℝ in cofinite, Witness G (L t) (K t) m := by
  intro L
  obtain ⟨K,poly,bound,off,diag⟩ := family degF degU degW degH
  refine ⟨K,bound,diag,generic ?_ poly ?_⟩
  · intro z i
    refine ⟨C (F z i) + X * C (U z i) + X^2 * C (W z i),fun t => ?_⟩
    simp [L]
    ring
  have roots (i) : L 1 (x i) = 0 := by simpa [L] using (geometric i).1
  have simple (i) : Function.Bijective (fderiv ℝ (L 1) (x i)) := by
    simpa [L] using (geometric i).2
  let P := fun (t : ℝ) (z : Point α β) => (1-t)*H z+t ≠ 0
  have near (i) : ∀ᶠ z : ℝ × Point α β in 𝓝 (1,x i), P z.1 z.2 := by
    have c : Continuous fun z : ℝ × Point α β => (1-z.1)*H z.2+z.1 :=
      ((continuous_const.sub continuous_fst).mul
        ((smooth degH).continuous.comp continuous_snd)).add continuous_fst
    exact c.continuousAt.eventually_ne (by simp)
  have many := persist_simple (P := P) degF degU degW 1 inj roots simple near
  apply infinite_of_mem_nhds (1:ℝ)
  filter_upwards [many] with t ht
  obtain ⟨y,uniq,reg⟩ := ht
  refine ⟨fun i => G.atom (y i),
    fun i => G.solution (rows degF degU degW t) le (reg i).1,?_,?_⟩
  · intro i j ne
    rw [G.pair_atom (bound t) fits,off t _ _ (reg i).1 (reg j).1 (uniq.ne ne)]
    simp
  intro i
  rw [G.pair_atom (bound t) fits,diag,Complex.ofReal_ne_zero]
  exact mul_ne_zero (reg i).2.2 (det_jacobian_ne_zero (reg i).2.1)

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
