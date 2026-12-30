import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Check
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Relation
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Images

/-! # A four-point obstruction over the real numbers -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

variable {V : ValuationSubring ℝ} {K : Type} [Field K] [CharP K 97]

theorem Model.exclude (M : Model V K) {t k : Fin 4 → ℝ}
    (pairs : ∀ i, M.Accepts (t i) (k i))
    (unique : ∀ i j, t i = t j → k i = k j → k i ≠ 0 → i = j)
    (eq : ∀ i, relation (fun j => t j ^ 3) k i = 0) : False := by
  classical
  let I (i) := Classical.choice (Model.image (pairs i))
  let T (i) : V := ⟨t i,(I i).ht⟩
  let X (i) : V := (T i)^3
  let Y (i) : V := ⟨k i,(I i).hk⟩
  have val (i) : M.σ (X i) = Digit.val M.z (I i).u.r := by
    rw [show X i = T i^3 from rfl,map_pow,(Table.read M.pow (I i).hu).1]
    exact congrArg (· ^ 3) (I i).ratio
  have inj : Function.Injective (M.σ ∘ X) := by
    intro i j h
    have same := Sample.vertical_unique M.pow vertical (I i).hu (I j).hu
      ((val i).symm.trans (h.trans (val j)))
    have e := (I i).same (I j) ((I i).ratio.trans
      ((congrArg (fun u => Digit.val M.z u.t) same).trans (I j).ratio.symm))
    exact unique i j e (Model.same_k (pairs i) (e.symm ▸ pairs j)) (I i).ne
  have up (i) : relation X Y i = 0 := by
    apply (show Function.Injective V.subtype from fun _ _ h => Subtype.ext h)
    rw [map_relation,map_zero]
    exact eq i
  have down (i) : relation (M.σ ∘ X) (M.σ ∘ Y) i = 0 := by
    rw [← map_relation,up,map_zero]
  obtain ⟨a,b,c,inter⟩ := interpolation inj down
  obtain ⟨s,small,cover⟩ := Sample.quadratic_case M.pow vertical quadratic a b c
  have sub : Finset.univ.image (M.σ ∘ X) ⊆ s := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    rw [Function.comp_apply,val]
    apply cover _ (I i).hu
    rw [← val,← (I i).coord]
    exact inter i
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at le
  omega

/-- No four distinct branches can meet all four scalar moment constraints
when the five Gram parameters are algebraically independent. -/
theorem obstruction {p q s a b : ℝ}
    (ind : AlgebraicIndependent ℚ ![p,q,s,a,b]) {t k : Fin 4 → ℝ}
    (pairs : ∀ i, Pair p q s a b (t i) (k i))
    (unique : ∀ i j, t i = t j → k i = k j → k i ≠ 0 → i = j)
    (eq : ∀ i, relation (fun j => t j ^ 3) k i = 0) : False := by
  letI : Fact (Nat.Prime 97) := ⟨by decide⟩
  obtain ⟨V,m,σ,cp,ms,iv⟩ := Parametric.specialize (p := 97) _ ind ![1,10,61,63,23]
  let K := AlgebraicClosure (IsLocalRing.ResidueField V)
  letI : CharP K 97 := cp
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (by decide : 0 < 4)
  let M : Model V K := ⟨σ,iv,⟨p,m 0⟩,⟨q,m 1⟩,⟨s,m 2⟩,⟨a,m 3⟩,⟨b,m 4⟩,
    by simpa using ms 0,by simpa using ms 1,by simpa using ms 2,by simpa using ms 3,
    by simpa using ms 4,z,hz⟩
  exact M.exclude pairs unique eq

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
