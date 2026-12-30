import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Model

/-! # Lifting the ratio and its associated linear coordinate -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

namespace Model

variable {V : ValuationSubring ℝ} {K : Type} [Field K] [CharP K 97]

structure Image (M : Model V K) (t k : ℝ) where
  hit : M.Accepts t k
  ht : t ∈ V
  hk : k ∈ V
  u : Sample
  hu : u ∈ samples
  ratio : M.σ ⟨t,ht⟩ = Digit.val M.z u.t
  coord : M.σ ⟨k,hk⟩ = Digit.val M.z u.k

variable {M : Model V K} {t k s l : ℝ}

theorem leading (h : M.Accepts t k) (ht : t ∈ V) :
    M.σ (eliminant M.p M.q M.s M.a M.b ⟨t,ht⟩).L ≠ 0 := by
  obtain ⟨u,hu,r⟩ := sample h ht
  rw [(preserves M.σ).L,M.mp,M.mq,M.ms,M.ma,M.mb,r]
  exact (Table.read M.pow hu).2.2.1

theorem unit_L (h : M.Accepts t k) :
    (eliminant (M.p:ℝ) M.q M.s M.a M.b t).L ≠ 0 ∧
      (eliminant (M.p:ℝ) M.q M.s M.a M.b t).L⁻¹ ∈ V := by
  let T : V := ⟨t,(units h).1⟩
  let L := (eliminant M.p M.q M.s M.a M.b T).L
  have nz := leading h T.property
  have eq : V.subtype L = (eliminant (M.p:ℝ) M.q M.s M.a M.b t).L :=
    (preserves V.subtype).L _ _ _ _ _ _
  rw [← eq]
  exact ⟨fun e => nz ((congrArg M.σ (show L = 0 from Subtype.ext e)).trans (map_zero _)),
    M.inv L nz⟩

theorem same_k (h : M.Accepts t k) (g : M.Accepts t l) : k = l := by
  apply mul_left_cancel₀ (unit_L h).1
  exact add_right_cancel (h.line.trans g.line.symm)

theorem image (h : M.Accepts t k) : Nonempty (Image M t k) := by
  have ht := (units h).1
  obtain ⟨u,hu,r⟩ := sample h ht
  let T : V := ⟨t,ht⟩
  let A := eliminant M.p M.q M.s M.a M.b T
  obtain ⟨nz,iv⟩ := unit_L h
  have mn : (eliminant (M.p:ℝ) M.q M.s M.a M.b t).N ∈ V := by
    rw [← show V.subtype A.N = (eliminant (M.p:ℝ) M.q M.s M.a M.b t).N from
      (preserves V.subtype).N M.p M.q M.s M.a M.b T]
    exact A.N.property
  have hk : k ∈ V := by
    have eq := eq_neg_of_add_eq_zero_left h.line
    have m := V.toSubring.mul_mem iv (V.toSubring.neg_mem mn)
    rw [← eq,inv_mul_cancel_left₀ nz] at m
    exact m
  refine ⟨h,ht,hk,u,hu,r,?_⟩
  have e : A.L * (⟨k,hk⟩ : V) + A.N = 0 := by
    apply (show Function.Injective V.subtype from fun _ _ f => Subtype.ext f)
    unfold A
    rw [map_add,map_mul,(preserves V.subtype).L,(preserves V.subtype).N,map_zero]
    exact h.line
  have m := congrArg M.σ e
  unfold A T at m
  rw [map_add,map_mul,(preserves M.σ).L,(preserves M.σ).N,M.mp,M.mq,M.ms,M.ma,M.mb,r,map_zero] at m
  obtain ⟨_,_,nl,eq,_⟩ := Table.read M.pow hu
  exact mul_left_cancel₀ nl (add_right_cancel (m.trans eq.symm))

theorem Image.ne (i : Image M t k) : k ≠ 0 := by
  intro e
  have z := congrArg M.σ (show (⟨k,i.hk⟩ : V) = 0 from Subtype.ext e)
  rw [i.coord,map_zero] at z
  exact (Table.read M.pow i.hu).2.1 z

theorem Image.same (i : Image M t k) (j : Image M s l)
    (eq : M.σ ⟨t,i.ht⟩ = M.σ ⟨s,j.ht⟩) : t = s := by
  have e := unique M.σ (root i.hit i.ht) (root j.hit j.ht) eq (by
    rw [M.mp,M.mq,M.ms,M.ma,M.mb,i.ratio]
    simp only [map_one,map_ofNat]
    exact (Table.read M.pow i.hu).2.2.2.2)
  exact congrArg Subtype.val e

end Model

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
