import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCast

/-! # Completeness of the finite integer test for S1

A positive result from any table gives two actual opposite critical points
with Hessians −I in a common chart. Conversely if separation fails anywhere
then some table passes. The converse uses openness, rational parametrization
and conic support reduction, and need not preserve the original observations.
No bounded search on coordinates or strengths is claimed to suffice.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependDecide

open Jet Exclusion ConverseSigned DependCheck DependScale DependCast DependIntegral

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a b x y : V}

/-- An accepted table gives signed sources with the specified integral positions,
strengths and distances. Its marks and observations have opposite orientation. -/
theorem sound (d : Data n) (h : check d = true) :
    real (d.p d.k) ≠ real (d.p d.l) ∧
      Opposite (real (d.p d.k)) (real (d.p d.l)) (real d.x) (real d.y) ∧
      Witness (real (d.p d.k)) (real (d.p d.l)) (real d.x) (real d.y) := by
  obtain ⟨bd,inj,ne,hk,hl,pos,opp,hx,hy,cx,cy⟩ := (check_iff d).mp h
  have mon : Function.Injective (real ∘ d.p) := real_inj.comp (fun i j => inj i j)
  have ab : real (d.p d.k) ≠ real (d.p d.l) := mon.ne ne
  refine ⟨ab,(DependRays.opposite_iff ab).mpr ?_,integral_iff.mpr ⟨_,rfl⟩,
    integral_iff.mpr ⟨_,rfl⟩,n,bd,real ∘ d.p,(fun i => (d.q i : ℝ)),d.k,d.l,?_,rfl,rfl,?_,
    (equations_iff hx).mp cx,(equations_iff hy).mp cy⟩
  · simp only [← DependCast.sub, area]
    exact_mod_cast opp
  · refine ⟨mon,fun i => (length_iff.mp (hx i)).1,fun i => (length_iff.mp (hy i)).1,?_,?_⟩
    · intro i hi
      rcases hi with e | e
      · rw [show i = d.k from mon e]
        exact_mod_cast hk
      rw [show i = d.l from mon e]
      exact_mod_cast hl
    intro i h₁ h₂
    exact_mod_cast pos i (fun eq => h₁ (congrArg (real ∘ d.p) eq))
      (fun eq => h₂ (congrArg (real ∘ d.p) eq))
  intro i
  exact ⟨⟨integral_iff.mpr ⟨_,rfl⟩, (int_iff _).mpr ⟨_,(length_iff.mp (hx i)).2.symm⟩,
    (int_iff _).mpr ⟨_,(length_iff.mp (hy i)).2.symm⟩⟩,(int_iff _).mpr ⟨_,rfl⟩⟩

/-- Conversely the table can be read off every integral witness. -/
theorem encode (ab : a ≠ b) (opp : Opposite a b x y) (h : Witness a b x y) :
    ∃ (n : ℕ) (d : Data n), check d = true := by
  obtain ⟨dx,dy,n,bd,p,q,k,l,sign,hk,hl,good,cx,cy⟩ := h
  obtain ⟨X,rfl⟩ := integral_iff.mp dx
  obtain ⟨Y,rfl⟩ := integral_iff.mp dy
  choose P hP using fun i => integral_iff.mp (good i).1.1
  choose r hr using fun i => (int_iff _).mp (good i).1.2.1
  choose s hs using fun i => (int_iff _).mp (good i).1.2.2
  choose Q hQ using fun i => (int_iff _).mp (good i).2
  have ep : real ∘ P = p := funext hP
  have eq : (fun i => (Q i : ℝ)) = q := funext hQ
  subst a b
  have ix : distances P X r := by
    intro i
    apply length_iff.mpr
    rw [hP]
    exact ⟨sign.avoid₁ i,(hr i).symm⟩
  have iy : distances P Y s := by
    intro i
    apply length_iff.mpr
    rw [hP]
    exact ⟨sign.avoid₂ i,(hs i).symm⟩
  refine ⟨n,⟨P,Q,k,l,X,Y,r,s⟩,(check_iff _).mpr ⟨bd,?_,?_,?_,?_,?_,?_,ix,iy,
    (equations_iff ix).mpr ?_,(equations_iff iy).mpr ?_⟩⟩
  · intro i j he
    exact sign.inj ((hP i).symm.trans ((congrArg real he).trans (hP j)))
  · exact fun e => ab (congrArg p e)
  · have hn := sign.negative k (Or.inl rfl)
    rw [← hQ k] at hn
    exact_mod_cast hn
  · have hn := sign.negative l (Or.inr rfl)
    rw [← hQ l] at hn
    exact_mod_cast hn
  · intro i hi hj
    have hpos := sign.positive i (sign.inj.ne hi) (sign.inj.ne hj)
    rw [← hQ i] at hpos
    exact_mod_cast hpos
  · have ho := (DependRays.opposite_iff ab).mp opp
    rw [← hP l, ← hP k] at ho
    simp only [← DependCast.sub, area] at ho
    exact_mod_cast ho
  · rwa [ep,eq]
  rwa [ep,eq]

/-- A universal statement about one decidable integer predicate is equivalent
to the global two-point separator problem. -/
theorem separates_iff : Separates ↔ Rejects := by
  rw [integer_iff]
  constructor
  · intro h n d
    by_contra! bad
    obtain ⟨ab,opp,w⟩ := sound d (Bool.eq_true_of_not_eq_false bad)
    exact h _ _ _ _ ab opp w
  intro h a b x y ab opp w
  obtain ⟨n,d,ok⟩ := encode ab opp w
  exact Bool.noConfusion (ok.symm.trans (h d))

theorem eight_iff : Converse.Eight ↔ Rejects :=
  Converse.separates_iff_eight.symm.trans separates_iff

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependDecide
