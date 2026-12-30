import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Step

/-! # Keeping preexisting crests during an insertion

At scale zero the new label has charge zero at the saddle. A previously
chosen crest differs from that saddle by the determinant sign, so it
remains an admissible root. Continue the selected roots simultaneously.
For spatial roots the weight need not retain a strict sign. It is
identically zero by the exact normal equation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Retain

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}
variable {v e x : Space} {r : ℕ}

def Plenty (r : ℕ) (P : Space → Prop) : Prop :=
  ∃ X : Fin r → Space, Function.Injective X ∧ ∀ i, P (X i)

def High (p : Fin n → Space) (q : Fin n → ℝ) (v e x : Space) : Prop :=
  0 < ⟪e,x⟫ ∧ Peak.Maximum p q v 0 x

def Sky (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) : Prop :=
  0 < ⟪v,x⟫ ∧ Crest p q x

def path (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c t : ℝ) : Stable.Data (n+1) :=
  (Scale.insert p s a t, load q c t)

theorem continuity (p : Fin n → Space) (q : Fin n → ℝ) (s a : Space) (c : ℝ) :
    Continuous (path p q s a c) := by
  refine continuous_prodMk.mpr ⟨continuous_pi fun i => ?_,continuous_pi fun i => ?_⟩
  · cases i using Fin.cases with
    | zero => simp only [Scale.insert,Fin.cons_zero,point]; fun_prop
    | succ i => exact continuous_const
  cases i using Fin.cases with
  | zero => simp only [load,Fin.cons_zero]; fun_prop
  | succ i => exact continuous_const

theorem old (h : Saddle p q s) (g : Crest p q x) (a : Space) (c : ℝ) :
    Crest (Scale.insert p s a 0) (load q c 0) x ∧
    mass (Scale.insert p s a 0) (load q c 0) x = mass p q x := by
  have eq : mass (Scale.insert p s a 0) (load q c 0) x = mass p q x := by
    simp [mass,weight,Scale.insert,load,Fin.sum_univ_succ]
  have root := mem_iff.mp g.1.1
  refine ⟨⟨⟨mem_iff.mpr ⟨?_,by rw [field_zero,root.2]⟩,eq.trans_le g.1.2⟩,?_⟩,eq⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [Scale.insert,point] using (distinct h g).symm
    | succ i => exact root.1 i
  rw [linear,field_zero]
  exact g.2

theorem sky_branch (g : Sky p q v x) :
    ∃ f : Stable.Data n → Space, f (p,q) = x ∧ ContinuousAt f (p,q) ∧
    ∀ᶠ d in 𝓝 (p,q), (∀ i, ⟪v,d.1 i⟫ = 0) → Sky d.1 d.2 v (f d) := by
  obtain ⟨f,eq,cont,good⟩ := signed_regular_branch (regular_crest g.2)
  have ht : ContinuousAt (fun d => ⟪v,f d⟫) (p,q) := continuousAt_const.inner cont
  have pos := ht.eventually (lt_mem_nhds (by rw [eq]; exact g.1 : 0 < ⟪v,f (p,q)⟫))
  refine ⟨f,eq,cont,?_⟩
  filter_upwards [good,pos] with d h hg plane
  exact ⟨hg,of_spatial plane hg.ne' h.1.1 (neg_of_mul_pos_right h.2 g.2.2.le)⟩

/-- Move any finite set of sky observations into prescribed neighborhoods. -/
theorem sky_retain {X : Fin r → Space} {U : Set Space}
    (inj : Function.Injective X) (g : ∀ i, Sky p q v (X i)) (near : ∀ i, U ∈ 𝓝 (X i)) :
    ∀ᶠ d in 𝓝 (p,q), (∀ i, ⟪v,d.1 i⟫ = 0) → Plenty r (fun y => y ∈ U ∧ Sky d.1 d.2 v y) := by
  choose f eq cont good using fun i => sky_branch (g i)
  have sep := eventually_injective_family cont (by simpa only [eq] using inj)
  have inside : ∀ᶠ d in 𝓝 (p,q), ∀ i, f i d ∈ U :=
    eventually_all.mpr fun i => (cont i).tendsto (by rw [eq]; exact near i)
  filter_upwards [sep,inside,eventually_all.mpr good] with d hi hu hg plane
  exact ⟨_,hi,fun i => ⟨hu i,hg i plane⟩⟩

theorem create {P : Space → Prop} {U : Set Space} (new : ∃ x ∈ U, P x)
    (keep : Plenty r (fun x => x ∈ Uᶜ ∧ P x)) : Plenty (r+1) P := by
  obtain ⟨x,hx,h⟩ := new
  obtain ⟨X,inj,all⟩ := keep
  have out : x ∉ Set.range X := by
    rintro ⟨i,rfl⟩
    exact (all i).1 hx
  refine ⟨Fin.cons x X,Fin.cons_injective_of_injective out inj,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact (all i).2

theorem separate {X : Fin r → Space} (h : Saddle p q s) (g : ∀ i, Crest p q (X i)) :
    ∃ U ∈ 𝓝 s, ∀ i, Uᶜ ∈ 𝓝 (X i) := by
  have off : s ∉ Set.range X := by
    rintro ⟨i,e⟩
    exact distinct h (g i) e.symm
  have close := (Set.finite_range X).isClosed
  obtain ⟨U,mem,cl,sub⟩ := exists_mem_nhds_isClosed_subset (close.isOpen_compl.mem_nhds off)
  exact ⟨U,mem,fun i => cl.isOpen_compl.mem_nhds (fun hx => sub hx ⟨i,rfl⟩)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Retain
