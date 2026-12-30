import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTriple

/-! # Independent variations of the source force vectors

Moving only the locations can realize arbitrary prescribed derivatives
of all unit Coulomb contributions at a common observation. The total
field and the three scalar projections use those same derivatives.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteJet

open Electrostatics Conditioned.WeakSite Challenge JointWeakDeleteTriple
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {x : Space}

def velocity (q : Fin n → ℝ) (j : Fin n) (i : Fin 3 ↪ Fin n)
    (e : Fin 3 → ℝ) (u : Fin n → Space) : State :=
  (∑ k, q k • u k,fun a => ⟪u j - u (i a),WithLp.toLp 2 e⟫)

theorem move (off : ∀ k, x ≠ p k) (u : Fin n → Space) :
    ∃ v : Fin n → Space, ∀ k, HasDerivAt (fun t : ℝ => atom (p-t • v) x k) (u k) 0 := by
  choose v hv using fun k => SignSpread.GenericField.onto one_ne_zero
    (sub_ne_zero.mpr (off k)) (u k)
  refine ⟨v,fun k => ?_⟩
  have d : HasDerivAt (fun t : ℝ => x-p k+t • v k) (v k) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (v k)).const_add (x-p k)
  have g : HasFDerivAt (source 1) (derivative 1 (x-p k)) (x-p k+(0:ℝ) • v k) := by
    simpa using hasFDerivAt_source 1 (sub_ne_zero.mpr (off k))
  have iden : (fun t : ℝ => atom (p-t • v) x k) =
      source 1 ∘ (fun t : ℝ => x-p k+t • v k) := by
    funext t
    simp [atom,sub_eq_add_neg,add_comm,add_left_comm]
  rw [iden,← hv k]
  exact g.comp_hasDerivAt 0 d

theorem effect (q : Fin n → ℝ) (j : Fin n) (i : Fin 3 ↪ Fin n)
    (e : Fin 3 → ℝ) (off : ∀ k, x ≠ p k) (u : Fin n → Space) :
    ∃ V, fderiv ℝ (test j i) ((p,q),x,e) V = velocity q j i e u := by
  obtain ⟨v,hv⟩ := move off u
  let f : ℝ → Path.P n × State := fun t => ((p-t • v,q),x,e)
  have start : f 0 = ((p,q),x,e) := by simp [f]
  have g := (smooth j i q e off).differentiableAt one_ne_zero
  have d : DifferentiableAt ℝ f 0 := by unfold f; fun_prop
  have diff : HasFDerivAt (test j i) (fderiv ℝ (test j i) ((p,q),x,e)) (f 0) :=
    start.symm ▸ g.hasFDerivAt
  have der : HasDerivAt (test j i ∘ f) (velocity q j i e u) 0 := by
    unfold f
    simp only [Function.comp_def,JointWeakDeleteTriple.test,velocity]
    apply HasDerivAt.prodMk
    · exact HasDerivAt.fun_sum (fun k _ => (hv k).const_smul (q k))
    apply hasDerivAt_pi.mpr
    intro a
    simpa only [inner_zero_right,zero_add] using
      (((hv j).fun_sub (hv (i a))).inner ℝ (hasDerivAt_const (x := (0:ℝ))
        (WithLp.toLp 2 e : Space)))
  exact ⟨_,(diff.comp_hasDerivAt 0 d.hasDerivAt).unique der⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteJet
