import Max.Hypotheses.PolyMax.Challenge.Transverse.Transfer

/-! # A freely placed pair costs two sites

Insert a tiny charge close to the desired point, gaining one equilibrium.
Then split this particular charge at a strength calibrated to the original
array. The marked inequalities are tested before either perturbation.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Transverse

open Electrostatics Record Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {b : Space}
    {j : Fin n} {T : ℝ} {J : Type} [Fintype J] {x : J → Space}

private theorem augmented {v : Space} (h : Nondegenerate p q v) (off : v ≠ b) :
    Nondegenerate (Fin.cons b p) (Fin.cons 0 q) v := by
  have same : field (Fin.cons b p) (Fin.cons (0 : ℝ) q) = field p q := by
    funext u
    rw [Insertion.field_cons, Conditioned.WeakSite.source, zero_div, zero_smul, zero_add]
  unfold Nondegenerate Equilibrium
  rw [same]
  refine ⟨⟨?_,h.1.2⟩,h.2⟩
  rw [Fin.forall_fin_succ]
  exact ⟨by simpa using off,fun i => by simpa using h.1.1 i⟩

private theorem near_insert (inj : Function.Injective x)
    (roots : ∀ k, Nondegenerate p q (x k)) (h : ∀ k, Target p q (x k) b T j) :
    ∀ᶠ v : Space × ℝ in 𝓝 (b,0), ∃ y : J → Space, Function.Injective y ∧
      (∀ k, Nondegenerate (Fin.cons v.1 p) (Fin.cons v.2 q) (y k)) ∧
      ∀ k, Target (Fin.cons v.1 p) (Fin.cons v.2 q) (y k) v.1 T j.succ := by
  let z := ((Fin.cons b p : Fin (n+1) → Space), (Fin.cons 0 q : Fin (n+1) → ℝ))
  have old (k) : Nondegenerate z.1 z.2 (x k) := augmented (roots k) (h k).away
  choose g base cont reg using fun k => regular_branch (old k)
  have stay := eventually_injective_family cont (by simpa only [base] using inj)
  have hit (k) : ∀ᶠ w in 𝓝 z, Target w.1 w.2 (g k w) (w.1 0) T j.succ := by
    have near : Tendsto (g k) (𝓝 z) (𝓝 (x k)) := (base k) ▸ (cont k)
    have head := tendsto_pi_nhds.mp (continuous_fst.tendsto z) 0
    have hb : Tendsto (fun w => w.1 0) (𝓝 z) (𝓝 b) := by simpa [z] using head
    exact (h k).cons.stable (old k).1.1 (continuous_fst.tendsto z)
      (continuous_snd.tendsto z) near hb tendsto_const_nhds
  let a (v : Space × ℝ) := ((Fin.cons v.1 p : Fin (n+1) → Space),
    (Fin.cons v.2 q : Fin (n+1) → ℝ))
  have lim : Tendsto a (𝓝 (b,0)) (𝓝 z) := by
    apply Tendsto.prodMk_nhds
    · rw [tendsto_pi_nhds,Fin.forall_fin_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact ⟨continuous_fst.tendsto _,fun _ => tendsto_const_nhds⟩
    · rw [tendsto_pi_nhds,Fin.forall_fin_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact ⟨continuous_snd.tendsto _,fun _ => tendsto_const_nhds⟩
  filter_upwards [lim.eventually stay,lim.eventually (eventually_all.mpr reg),
    lim.eventually (eventually_all.mpr hit)] with v dist good test
  exact ⟨_,dist,good,by simpa only [a,Fin.cons_zero] using test⟩

/-- No condition on the original field at the auxiliary site `b` is
needed. It may even be an unmarked equilibrium or another pole. -/
theorem insert_transfer (hp : Function.Injective p) (active : q j ≠ 0)
    (inj : Function.Injective x) (roots : ∀ k, Nondegenerate p q (x k))
    (h : ∀ k, Target p q (x k) b T j) :
    Output (n+2) ((nondegenerateEquilibria q p).encard + 1) (Fintype.card J) := by
  obtain ⟨U,hU,V,hV,rect⟩ := mem_nhds_prod_iff.mp (near_insert inj roots h)
  obtain ⟨W,sub,op,hb⟩ := mem_nhds_iff.mp hU
  have add := insertion hp ⟨j,active⟩ op ⟨b,hb⟩
  obtain ⟨c,(hc : c ≠ 0),cv,b',bw,_,reg,count⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ c in 𝓝[≠] (0:ℝ), c ∈ V from mem_nhdsWithin_of_mem_nhds hV).and add)).exists
  obtain ⟨y,hy,good,test⟩ := rect (show (b',c) ∈ U ×ˢ V from ⟨sub bw,cv⟩)
  have live : (Fin.cons c q : Fin (n+1) → ℝ) 0 ≠ 0 := by simpa using hc
  have inc : equilibria (Fin.cons c q) (Fin.cons b' p) ⊆
      nondegenerateEquilibria (Fin.cons c q) (Fin.cons b' p) := fun v hv => ⟨hv,reg v hv⟩
  have tgt (k) : Target (Fin.cons b' p) (Fin.cons c q) (y k)
      ((Fin.cons b' p : Fin (n+1) → Space) 0) T j.succ := by
    rw [Fin.cons_zero]
    exact test k
  obtain ⟨a,r,S,gp,nz,all,le,mark⟩ := split_transfer live j.succ_ne_zero hy good tgt
  exact ⟨a,r,S,gp,nz,all,count.trans ((encard_mono inc).trans le),mark⟩

end
end Max.Hypotheses.PolyMax.Challenge.Transverse
