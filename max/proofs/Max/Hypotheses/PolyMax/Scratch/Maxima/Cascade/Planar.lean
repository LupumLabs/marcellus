import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Iteration

/-! # At least m true planar maxima with m positive sites

The two negative sites are symmetric about the origin and the transverse
direction w has unit length. The source count is exact, with m−1 above
and one below. All m selected maxima are above. Maxima are counted as
points, with no global assumption on the size of the equilibrium set.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Planar

open Electrostatics Challenge Offplane Scale Types Frame Retain Growth Iteration Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m r : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l j : Fin n}
variable {u w v : Space}

/-- Use extended cardinality throughout, so an infinite set still dominates every finite bound. -/
theorem count {P : Space → Prop} (h : Plenty r P) :
    (r : ℕ∞) ≤ {x | P x}.encard := by
  obtain ⟨X,inj,all⟩ := h
  have sub : Set.MapsTo X Set.univ {x | P x} := fun i _ => all i
  simpa [Set.encard_univ,ENat.card_eq_coe_fintype_card] using
    Set.encard_le_encard_of_injOn sub inj.injOn

theorem height (h : Layout p q u w v k l j) (x : Space) : ⟪w,x - p k⟫ = ⟪w,x⟫ := by
  rw [h.left,inner_sub_right,inner_neg_right,real_inner_comm u w,h.axes.uw,neg_zero,sub_zero]

theorem label (h : Layout p q u w v k l j) (i : Fin n) :
    0 < q i ↔ i ≠ k ∧ i ≠ l := by
  refine ⟨fun pos => ⟨?_,?_⟩,fun hi => h.pos i hi.1 hi.2⟩
  · rintro rfl
    rw [h.fst] at pos
    exact Start.signs.1.not_gt pos
  rintro rfl
  rw [h.snd] at pos
  exact Start.signs.1.not_gt pos

theorem sites (h : Layout p q u w v k l j) (size : n = r + 3) :
    {i | 0 < q i}.encard = ↑(r+1) ∧
    {i | 0 < q i ∧ 0 < ⟪w,p i - p k⟫}.encard = r ∧
    {i | 0 < q i ∧ ⟪w,p i - p k⟫ < 0} = {j} := by
  have pair : {i | 0 < q i}ᶜ = {k,l} := by
    ext i
    simp only [Set.mem_compl_iff,Set.mem_setOf_eq,label h,Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have three : {i | 0 < q i ∧ 0 < ⟪w,p i - p k⟫}ᶜ = {j,k,l} := by
    ext i
    simp only [Set.mem_compl_iff,Set.mem_setOf_eq,label h,height h,Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_cases ij : i = j
    · subst i
      simp [h.below.not_gt]
    by_cases ik : i = k
    · simp [ik]
    by_cases il : i = l
    · simp [il]
    simp [ij,ik,il,(h.above i ik il ij).2]
  have low : {i | 0 < q i ∧ ⟪w,p i - p k⟫ < 0} = {j} := by
    ext i
    rw [Set.mem_setOf_eq,height h,Set.mem_singleton_iff,label h]
    exact ⟨fun hi => by_contra fun ij =>
      hi.2.not_gt (h.above i hi.1.1 hi.1.2 ij).2,
      by rintro rfl; exact ⟨⟨h.jk,h.jl⟩,h.below⟩⟩
  have np := Set.ncard_add_ncard_compl {i | 0 < q i}
  have nt := Set.ncard_add_ncard_compl {i | 0 < q i ∧ 0 < ⟪w,p i - p k⟫}
  rw [pair,Set.ncard_pair h.kl,Nat.card_eq_fintype_card,Fintype.card_fin] at np
  rw [three,Set.ncard_insert_of_notMem (by simp [h.jk,h.jl]),Set.ncard_pair h.kl,
    Nat.card_eq_fintype_card,Fintype.card_fin] at nt
  refine ⟨?_,?_,low⟩ <;> rw [← (Set.toFinite _).cast_ncard_eq] <;> exact_mod_cast (by omega)

theorem maximum (h : Layout p q u w v k l j) (g : Stock p q v w r) :
    (↑(r+1) : ℕ∞) ≤ {x | 0 < ⟪w,x - p k⟫ ∧ Peak.Maximum p q v 0 x}.encard := by
  simp only [height h]
  exact count g.top

/-- For every positive m, the conjectured global planar upper bound cannot be lowered. -/
theorem lower (hm : 0 < m) :
    ∃ (p : Fin (m+2) → Space) (q : Fin (m+2) → ℝ) (k l : Fin (m+2)) (v w : Space),
      Function.Injective p ∧ k ≠ l ∧ q k < 0 ∧ q l < 0 ∧
      (∀ i, i ≠ k → i ≠ l → 0 < q i) ∧ ‖v‖ = 1 ∧ (∀ i, ⟪v,p i⟫ = 0) ∧
      ‖w‖ = 1 ∧ ⟪v,w⟫ = 0 ∧ ⟪w,p l - p k⟫ = 0 ∧ {i | 0 < q i}.encard = m ∧
      {i | 0 < q i ∧ 0 < ⟪w,p i - p k⟫}.encard + 1 = m ∧
      (m : ℕ∞) ≤ {x | 0 < ⟪w,x - p k⟫ ∧ Peak.Maximum p q v 0 x}.encard ∧
      (m : ℕ∞) ≤ {x | Peak.Maximum p q v 0 x}.encard := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let v : Space := !₂[0,0,1]
  have unit : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [v,Fin.sum_univ_three]
  obtain ⟨u,w,un,wn,uw,vu,vw,_⟩ := Offplane.frame unit
  obtain ⟨p,q,k,l,j,h,g⟩ := every (u := u) (w := w) (v := v) ⟨un,wn,unit,uw,vu,vw⟩ r
  obtain ⟨total,up,_⟩ := sites h (r := r) rfl
  have top := maximum h g
  refine ⟨p,q,k,l,v,w,h.inj,h.kl,h.fst.trans_lt Start.signs.1,h.snd.trans_lt Start.signs.1,
    h.pos,unit,h.flat,wn,vw,?_,total,?_,top,top.trans (Set.encard_mono fun x hx => hx.2)⟩
  · rw [height h,h.right,real_inner_comm u w,uw]
  rw [up,Nat.cast_succ]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Planar
