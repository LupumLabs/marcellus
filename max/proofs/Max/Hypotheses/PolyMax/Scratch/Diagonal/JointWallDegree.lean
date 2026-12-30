import Max.Hypotheses.PolyMax.LocalDegree
import Max.Hypotheses.PolyMax.Splitting.Generic
import Max.Hypotheses.PolyMax.SignSpread.StableCompact

/-! # A common smooth comparison on disjoint walls

Absolute values are taken separately on each open set. A single
small translation of the comparison map makes every endpoint regular.
No regularity of its original zero fiber is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallDegree

open Electrostatics Set Filter Topology MeasureTheory Index
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {f g : Space → Space} {U : Set Space} {s : Finset Space} {b : Space}

def balance (f : Space → Space) (s : Finset Space) :=
  ∑ x ∈ s, orientation (fderiv ℝ f x).det

structure Wall (f g : Space → Space) (U : Set Space) (s : Finset Space) : Prop where
  op : IsOpen U
  cp : IsCompact (closure U)
  before : ∀ x ∈ closure U, ContDiffAt ℝ 2 f x
  after : ∀ x ∈ closure U, ContDiffAt ℝ 2 g x
  margin : ∀ x ∈ frontier U, ‖g x - f x‖ < ‖f x‖
  zeros : ∀ x, x ∈ s ↔ x ∈ U ∧ f x = 0
  simple : ∀ x ∈ s, Function.Bijective (fderiv ℝ f x)

def Good (g : Space → Space) (b : Space) :=
  ∀ x, g x = b → DifferentiableAt ℝ g x → Function.Bijective (fderiv ℝ g x)

theorem Wall.near (h : Wall f g U s) :
    ∀ᶠ b in 𝓝 (0 : Space), Wall f (fun x => g x - b) U s := by
  have keep : ∀ᶠ b in 𝓝 (0 : Space), ∀ x ∈ frontier U, ‖g x - b - f x‖ < ‖f x‖ := by
    apply SignSpread.StableCompact.uniform
      (test := fun w : Space × Space => ‖g w.2 - w.1 - f w.2‖ < ‖f w.2‖)
      (h.cp.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    intro x hx
    have mem := frontier_subset_closure (s := U) hx
    have a : ContinuousAt (fun w : Space × Space => f w.2) (0,x) :=
      (h.before _ mem).continuousAt.comp (f := Prod.snd) continuousAt_snd
    have z : ContinuousAt (fun w : Space × Space => g w.2) (0,x) :=
      (h.after _ mem).continuousAt.comp (f := Prod.snd) continuousAt_snd
    exact ((z.sub continuousAt_fst).sub a).norm.eventually_lt a.norm (by
      simpa using h.margin _ hx)
  filter_upwards [keep] with b ok
  exact ⟨h.op,h.cp,h.before,fun x hx => (h.after x hx).sub contDiffAt_const,
    ok,h.zeros,h.simple⟩

def line (f g : Space → Space) (z : ℝ × Space) := f z.2 + z.1 • (g z.2 - f z.2)

theorem Wall.smooth (h : Wall f g U s) (t : ℝ) {x : Space} (hx : x ∈ closure U) :
    ContDiffAt ℝ 2 (line f g) (t,x) := by
  have a := (h.before _ hx).comp (t,x) (contDiffAt_snd (𝕜 := ℝ))
  have z := (h.after _ hx).comp (t,x) (contDiffAt_snd (𝕜 := ℝ))
  exact a.add (contDiffAt_fst.smul (z.sub a))

theorem Wall.avoid (h : Wall f g U s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : Space} (hx : x ∈ frontier U) : line f g (t,x) ≠ 0 := by
  intro bad
  have e : t • (g x - f x) = -f x := eq_neg_of_add_eq_zero_right bad
  have le := congrArg norm e
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,norm_neg] at le
  exact (h.margin _ hx).not_ge (le.symm.trans_le (mul_le_of_le_one_left (norm_nonneg _) ht.2))

theorem Wall.transport (h : Wall f g U s)
    (reg : ∀ x ∈ U, g x = 0 → Function.Bijective (fderiv ℝ g x)) :
    ∃ t : Finset Space, (∀ x, x ∈ t ↔ x ∈ U ∧ g x = 0) ∧ balance f s = balance g t := by
  let F := line f g
  let D := Icc (0:ℝ) 1 ×ˢ closure U
  let K := Prod.snd '' (D ∩ F ⁻¹' {0})
  have cp : IsCompact D := isCompact_Icc.prod h.cp
  have cont : ContinuousOn F D := fun z hz =>
    (h.smooth z.1 hz.2).continuousAt.continuousWithinAt
  have cK : IsCompact K := (cp.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed cp.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left).image continuous_snd
  have sub : K ⊆ U := by
    rintro _ ⟨⟨u,y⟩,⟨⟨hu,hy⟩,zero⟩,rfl⟩
    by_contra out
    exact h.avoid hu (show y ∈ frontier U from ⟨hy,fun k => out (interior_subset k)⟩) zero
  have first : (fun y => F (0,y)) = f := by ext; simp [F,line]
  have last : (fun y => F (1,y)) = g := by ext; simp [F,line]
  have trap (u) (hu : u ∈ Icc (0:ℝ) 1) (y) (hy : y ∈ U) (zero : F (u,y) = 0) : y ∈ K :=
    ⟨(u,y),⟨⟨hu,subset_closure hy⟩,zero⟩,rfl⟩
  have fin := LocalDegree.finite (g := g) cK sub
    (fun y hy e => trap 1 (right_mem_Icc.mpr zero_le_one) y hy ((congrFun last y).trans e))
    (fun x hx => (h.after _ (subset_closure hx)).of_le (by norm_num)) reg
  have new (x) : x ∈ fin.toFinset ↔ x ∈ U ∧ g x = 0 := Set.Finite.mem_toFinset _
  refine ⟨_,new,?_⟩
  generalize fin.toFinset = t at new ⊢
  unfold balance
  rw [← first,← last]
  apply LocalDegree.invariant h.op (fun u _ _ hy => h.smooth u (subset_closure hy)) cK sub trap
  · simpa only [F,line,zero_smul,add_zero] using h.zeros
  · simpa only [F,line,one_smul,add_sub_cancel] using new
  · rw [first]
    exact h.simple
  · rw [last]
    exact fun x hx => reg x ((new x).mp hx).1 ((new x).mp hx).2

theorem Wall.shift (h : Wall f (fun x => g x - b) U s) (good : Good g b) :
    ∃ t : Finset Space, |balance f s| ≤ t.card ∧
      ∀ x ∈ t, x ∈ U ∧ g x = b ∧ Function.Bijective (fderiv ℝ g x) := by
  have reg (x) (hx : x ∈ U) (zero : g x - b = 0) : Function.Bijective (fderiv ℝ g x) := by
    refine good x (sub_eq_zero.mp zero) ?_
    have smooth := (h.after x (subset_closure hx)).add (contDiffAt_const (c := b))
    simpa only [sub_add_cancel] using smooth.differentiableAt (by norm_num)
  obtain ⟨t,new,e⟩ := h.transport (fun x hx zero => by
    rw [fderiv_sub_const]; exact reg x hx zero)
  refine ⟨t,?_,fun x hx => ?_⟩
  · rw [e,balance]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have le (d : ℝ) : |orientation d| ≤ 1 := by
      unfold orientation
      split_ifs <;> norm_num
    exact (Finset.sum_le_sum fun i _ => le _).trans_eq (by simp)
  obtain ⟨hu,hz⟩ := (new x).mp hx
  exact ⟨hu,sub_eq_zero.mp hz,reg x hu hz⟩

def Cap (g : Space → Space) (B : ℕ) :=
  ∀ b (t : Finset Space), (∀ x ∈ t, g x = b ∧ Function.Bijective (fderiv ℝ g x)) → t.card ≤ B

theorem count {ι : Type*} [Fintype ι] {V : ι → Set Space} {S : ι → Finset Space} {B : ℕ}
    (sep : Pairwise fun i j => Disjoint (V i) (V j))
    (walls : ∀ i, Wall f g (V i) (S i)) (cap : Cap g B) :
    ∑ i, |balance f (S i)| ≤ (B : ℝ) := by
  have near := mem_closure_iff_frequently.mp (Measure.dense_of_ae (ae_regular_value g) 0)
  obtain ⟨a,good,h⟩ := (near.and_eventually (eventually_all.mpr fun i => (walls i).near)).exists
  choose t le all using fun i => Wall.shift (h i) good
  have bound := cap a (Finset.univ.biUnion t) (by
    intro x hx
    obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact (all i x hx).2)
  rw [Finset.card_biUnion (by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp (sep ne) (all i x hi).1 (all j x hj).1)] at bound
  refine (Finset.sum_le_sum fun i _ => le i).trans ?_
  exact_mod_cast bound

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallDegree
