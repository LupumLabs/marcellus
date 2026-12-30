import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependScale

/-! # A reduction of S1 to integral data

Simultaneously clearing the positions, the distances to both observations
and the strengths yields a witness with all these quantities integral.
No assumption is made on the distance between the observations. The test
below still uses real arithmetic. Its finite integer form is derived separately.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependIntegral

open Jet Cone Exclusion ConverseSigned DependScale DependExact

set_option autoImplicit false
noncomputable section

variable {a b x y : V}

/-- A pair of prescribed jets for a signed configuration on the integer
lattice, with both gradients zero and both Hessians exactly −I. -/
def Witness (a b x y : V) : Prop :=
  Integral x ∧ Integral y ∧ ∃ (n : ℕ) (_ : n ≤ 10) (p : Fin n → V) (q : Fin n → ℝ) (k l : Fin n),
    Signed a b x y p q ∧ p k = a ∧ p l = b ∧
    (∀ i, GoodInt x y (p i) ∧ q i ∈ Z) ∧
    load p x q = roundJet ∧ load p y q = roundJet

theorem integrize (ab : a ≠ b) (opp : Opposite a b x y) (h : Realized a b x y) :
    ∃ A B X Y, A ≠ B ∧ Opposite A B X Y ∧ Witness A B X Y := by
  obtain ⟨hx,hy,n,bd,p,q,k,l,sign,hk,hl,good,crit₁,crit₂⟩ := h
  obtain ⟨d,hd,dx,dy,ints⟩ := common hx hy good
  exact ⟨d • a,d • b,d • x,d • y,(smul_right_injective V hd.ne').ne ab,side_scale hd opp,
    dx,dy,n,bd,_,_,k,l,signed_scale hd sign,congrArg (fun z : V => d • z) hk,
    congrArg (fun z : V => d • z) hl,ints,round_scale hd crit₁,round_scale hd crit₂⟩

/-- The open integral exclusion problem. Both negative sites count towards ten. -/
def IntegerExclusion : Prop :=
  ∀ a b x y : V, a ≠ b → Opposite a b x y → ¬Witness a b x y

theorem integer_iff : Separates ↔ IntegerExclusion := by
  constructor
  · rintro sep a b x y ab opp ⟨_,_,n,bd,p,q,k,l,sign,hk,hl,_,cx,cy⟩
    exact (alternative opp).mpr ⟨n,bd,p,q,k,l,sign,hk,hl,cx,cy⟩ (sep _ _ _ _ ab opp)
  intro h
  apply rational_iff.mpr
  intro a b x y ab opp hreal
  obtain ⟨A,B,X,Y,ne,side,w⟩ := integrize ab opp hreal
  exact h A B X Y ne side w

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependIntegral
