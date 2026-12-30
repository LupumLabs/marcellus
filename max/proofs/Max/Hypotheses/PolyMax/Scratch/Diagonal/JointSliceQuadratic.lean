import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceDouble
import Max.Hypotheses.PolyMax.Conditioned.Polynomial.Degree

/-! # The proper parabolic map and its quartic equality test -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceQuadratic

open Set Conditioned Parabolic MvPolynomial JointSlicePanel JointSliceFreeze JointSliceDouble
set_option autoImplicit false
noncomputable section

abbrev Param := Lift (Fin 3)

def view (c : Space) (a : Param) := point c (a ∘ some)

theorem continuous (c : Space) : Continuous (view c) :=
  (Parabolic.continuous _).comp (continuous_pi fun i => continuous_apply (some i))

theorem onto (c : Space) : Function.Surjective fun a => (a none,view c a) := by
  rintro ⟨t,x⟩
  obtain ⟨z,hz⟩ := Parabolic.surjective c x
  exact ⟨atTime t z,Prod.ext rfl hz⟩

theorem proper (c : Space) (S : Set (ℝ × Space)) (cp : IsCompact S) :
    IsCompact ((fun a => (a none,view c a)) ⁻¹' S) := by
  let g (y : ℝ × Parameter) := atTime y.1 y.2
  have cg : Continuous g := by
    apply continuous_pi
    intro i
    cases i with
    | none => exact continuous_fst
    | some j => exact (continuous_apply j).comp continuous_snd
  have cf := (continuous_apply (none : Option (Fin 3))).prodMk (continuous c)
  refine (((cp.image continuous_fst).prod
    (Parabolic.proper c (cp.image continuous_snd))).image cg).of_isClosed_subset
    (cp.isClosed.preimage cf) ?_
  intro a ha
  exact ⟨(a none,a ∘ some),⟨⟨_,ha,rfl⟩,⟨_,ha,rfl⟩⟩,funext fun j => by cases j <;> rfl⟩

theorem compatible {D : ℕ} {P Q : Panel (Fin 3) Space D} {c d : Space}
    (hp : P.f = view c) (hq : Q.f = view d) : Compatible P Q := by
  choose A da ea using Degree.point_coord c
  choose B db eb using Degree.point_coord d
  let l : Fin 3 → Option (Fin 3 ⊕ Fin 3) := some ∘ Sum.inl
  let r : Fin 3 → Option (Fin 3 ⊕ Fin 3) := some ∘ Sum.inr
  let f (i) := rename l (A i) - rename r (B i)
  refine ⟨0 - ∑ i, f i ^ 2,?_,fun z => ?_⟩
  · refine (totalDegree_sub ..).trans (max_le (by simp) (totalDegree_finsetSum_le fun i _ => ?_))
    exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 ((totalDegree_sub ..).trans
      (max_le ((totalDegree_rename_le ..).trans (da i)) ((totalDegree_rename_le ..).trans (db i)))))
  have ev (i) : eval z (f i) = P.f (left z) i - Q.f (right z) i := by
    rw [hp,hq]
    simp only [f,map_sub,eval_rename,ea,eb]
    rfl
  rw [map_sub,map_zero,sub_nonneg,map_sum]
  simp only [map_pow,ev]
  constructor
  · intro le
    have eq := le.antisymm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp eq i (Finset.mem_univ _)))
  intro eq
  simp [eq]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceQuadratic
