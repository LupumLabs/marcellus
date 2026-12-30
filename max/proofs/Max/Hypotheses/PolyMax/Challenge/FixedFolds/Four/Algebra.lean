import Mathlib.FieldTheory.AlgebraicClosure
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Chart

/-! # Algebraic recovery of both coordinates -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

open Polynomial

variable {K : IntermediateField ℚ ℝ}

theorem ratio_alg {p q s a b t : ℝ} (hp : p ∈ K) (hq : q ∈ K) (hs : s ∈ K)
    (ha : a ∈ K) (hb : b ∈ K) (pos : 0 < p) (diff : p ≠ a^2)
    (zero : (eliminant p q s a b t).E = 0) : IsAlgebraic K t := by
  let f : Polynomial K :=
    (eliminant (C ⟨p,hp⟩) (C ⟨q,hq⟩) (C ⟨s,hs⟩) (C ⟨a,ha⟩) (C ⟨b,hb⟩) X).E
  have ev (x : ℝ) : aeval x f = (eliminant p q s a b x).E := by
    have map := (preserves (aeval (R := K) x).toRingHom).E (C ⟨p,hp⟩) (C ⟨q,hq⟩)
      (C ⟨s,hs⟩) (C ⟨a,ha⟩) (C ⟨b,hb⟩) X
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,aeval_X] at map
    exact map
  refine ⟨f,?_,(ev t).trans zero⟩
  intro bad
  have eq := ev 0
  rw [bad,map_zero,origin] at eq
  have nz := sub_ne_zero.mpr diff
  exact (by positivity : -1296*p^6*(p-a^2)^2*(3*a^2+p)^3 ≠ 0) eq.symm

private theorem quartic_alg {F : Type} [Field F] [Algebra F ℝ] (S : System F) {z : ℝ}
    (root : (S.map (algebraMap F ℝ)).quartic z = 0) : IsAlgebraic F z := by
  have step {f : Polynomial F} (h : f ≠ 0) (c : F) : f*X+C c ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_add_C,natDegree_mul_X h]; omega)
  refine ⟨(((X+C S.f₃)*X+C S.f₂)*X+C S.f₁)*X+C S.f₀,
    step (step (step (monic_X_add_C _).ne_zero _) _) _,?_⟩
  simp only [map_add,map_mul,aeval_X,aeval_C]
  exact root

theorem linear_alg {p q s a b t l : ℝ} (hp : p ∈ K) (hq : q ∈ K) (hs : s ∈ K)
    (ha : a ∈ K) (hb : b ∈ K) (ht : IsAlgebraic K t)
    (root : (chart p q s a b t).quartic l = 0) : IsAlgebraic K l := by
  let L := algebraicClosure K ℝ
  let lift (x : ℝ) (h : x ∈ K) : L := ⟨x,L.algebraMap_mem ⟨x,h⟩⟩
  let T : L := ⟨t,mem_algebraicClosure_iff.mpr ht⟩
  let f := chart (lift p hp) (lift q hq) (lift s hs) (lift a ha) (lift b hb) T
  apply (Algebra.IsAlgebraic.isAlgebraic_iff K L).mpr
  apply quartic_alg f
  unfold f
  rw [(preserves (algebraMap L ℝ)).chart]
  exact root

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
