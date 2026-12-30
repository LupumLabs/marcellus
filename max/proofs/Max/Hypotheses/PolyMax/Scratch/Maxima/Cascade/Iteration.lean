import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Start

/-! # Arbitrarily many insertions with the same two negative sites

The two negative sites and the sole lower positive site keep their
positions and strengths. All the new labels lie strictly above the
marked line. A closed finite set argument keeps the sites distinct.
Each induction step may use its own scale.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Iteration

open Electrostatics Challenge Filter Topology Offplane Scale Types Frame Retain Growth
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n r : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l j : Fin n}
variable {u w v s a : Space} {c t : ℝ}

structure Layout (p : Fin n → Space) (q : Fin n → ℝ) (u w v : Space)
    (k l j : Fin n) : Prop where
  axes : Axes u w v
  inj : Function.Injective p
  flat : ∀ i, ⟪v,p i⟫ = 0
  kl : k ≠ l
  jk : j ≠ k
  jl : j ≠ l
  left : p k = -u
  right : p l = u
  source : p j = (-Start.depth) • w
  fst : q k = Start.left
  snd : q l = Start.left
  charge : q j = Start.right
  above : ∀ i, i ≠ k → i ≠ l → i ≠ j → 0 < q i ∧ 0 < ⟪w,p i⟫

theorem initial (h : Axes u w v) : Layout (Start.p u w) Start.q u w v 0 1 2 := by
  refine ⟨h,Seed.distinct h _,Seed.flat h _,by decide,by decide,by decide,
    rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i ik il ij
  fin_cases i
  · exact (ik rfl).elim
  · exact (il rfl).elim
  exact (ij rfl).elim

theorem Layout.pos (h : Layout p q u w v k l j) (i : Fin n) (ik : i ≠ k) (il : i ≠ l) :
    0 < q i := by
  by_cases eq : i = j
  · rw [eq,h.charge]
    exact Start.signs.2
  exact (h.above i ik il eq).1

theorem Layout.below (h : Layout p q u w v k l j) : ⟪w,p j⟫ < 0 := by
  rw [h.source,real_inner_smul_right,real_inner_self_eq_norm_sq,h.axes.second]
  norm_num [Start.depth]

theorem Layout.fresh (h : Layout p q u w v k l j) (sad : Saddle p q s) (a : Space) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (Scale.insert p s a t) := by
  have outside : s ∉ Set.range p := by rintro ⟨i,rfl⟩; exact sad.1.1 i rfl
  have lim : Tendsto (fun t => point s t a) (𝓝[>] (0:ℝ)) (𝓝 s) := by
    have cont : Continuous (fun t => point s t a) := by unfold point; fun_prop
    simpa [point] using (cont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have mem := (Set.finite_range p).isClosed.isOpen_compl.mem_nhds outside
  exact (lim.eventually mem).mono fun _ far => Fin.cons_injective_of_injective far h.inj

theorem Layout.extend (h : Layout p q u w v k l j) (sad : Saddle p q s)
    (axis : ⟪v,a⟫ = 0) (pos : 0 < c) (ht : 0 < t)
    (inj : Function.Injective (Scale.insert p s a t)) (up : 0 < ⟪w,point s t a⟫) :
    Layout (Scale.insert p s a t) (load q c t) u w v k.succ l.succ j.succ := by
  refine ⟨h.axes,inj,Birth.level h.flat (in_plane h.flat sad.1 sad.2.1) axis t,
    Fin.succ_injective _ |>.ne h.kl,Fin.succ_injective _ |>.ne h.jk,
    Fin.succ_injective _ |>.ne h.jl,h.left,h.right,h.source,h.fst,h.snd,h.charge,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact fun _ _ _ => ⟨mul_pos (pow_pos ht 3) pos,up⟩
  | succ i =>
    exact fun ik il ij => h.above i (fun e => ik (congrArg Fin.succ e))
      (fun e => il (congrArg Fin.succ e)) (fun e => ij (congrArg Fin.succ e))

/-- The parameter r is the number of insertions, so there are r+1 positive sites. -/
theorem every (h : Axes u w v) (r : ℕ) :
    ∃ (p : Fin (r+3) → Space) (q : Fin (r+3) → ℝ) (k l j : Fin (r+3)),
      Layout p q u w v k l j ∧ Stock p q v w r := by
  induction r with
  | zero => exact ⟨_,_,_,_,_,initial h,Start.bound h⟩
  | succ r ih =>
    obtain ⟨p,q,k,l,j,cfg,stock⟩ := ih
    obtain ⟨s,a,c,sad,axis,pos,increase⟩ := grow h.third cfg.flat stock
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,inj,up,more⟩ := (small.and ((cfg.fresh sad a).and increase)).exists
    exact ⟨_,_,_,_,_,cfg.extend sad axis pos ht inj up,more⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Iteration
