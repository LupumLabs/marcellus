import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Census

/-! # A controlled one-site tilt gives strict negative mass

Displace one positive label by −t v, where v is the unit normal. At any
equilibrium the normal component of the moment identity becomes
W ⟪v,x⟫ = −t wⱼ. Thus each upper branch gets negative mass, with a
strict sign for every positive t, while a planar maximum starts with
negative mass. The allowable size of t depends on the configuration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Tilt

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Retain Split Coordinates
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n r : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
variable {v x : Space} {t : ℝ}

def shift (p : Fin n → Space) (j : Fin n) (v : Space) (t : ℝ) (i : Fin n) :=
  if i = j then p i - t • v else p i

def Strict (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  Crest p q x ∧ mass p q x < 0

theorem start (p : Fin n → Space) (j : Fin n) (v : Space) : shift p j v 0 = p := by
  funext i
  simp [shift]

theorem tends (p : Fin n → Space) (j : Fin n) (v : Space) :
    Tendsto (shift p j v) (𝓝[>] 0) (𝓝 p) := by
  have cont : Continuous (shift p j v) := by
    apply continuous_pi
    intro i
    by_cases eq : i = j <;> simp only [shift,eq,↓reduceIte] <;> fun_prop
  simpa only [start] using (cont.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))

theorem height (unit : ‖v‖ = 1) (flat : ∀ i, ⟪v,p i⟫ = 0) (j i : Fin n) (t : ℝ) :
    ⟪v,shift p j v t i⟫ = if i = j then -t else 0 := by
  by_cases hi : i = j <;>
    simp [shift,hi,inner_sub_right,real_inner_smul_right,unit,flat]

theorem sign (unit : ‖v‖ = 1) (flat : ∀ i, ⟪v,p i⟫ = 0) (pos : 0 < q j)
    (ht : 0 < t) (g : Equilibrium (shift p j v t) q x) (up : 0 < ⟪v,x⟫) :
    mass (shift p j v t) q x < 0 := by
  have eq := congrArg (fun z => ⟪v,z⟫) (Coordinates.moment g)
  simp only [real_inner_smul_right,inner_sum,height unit flat, mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at eq
  have wp : 0 < weight (shift p j v t) q x j :=
    div_pos pos (pow_pos (dist_pos.mpr (g.1 j)) 3)
  exact neg_of_mul_neg_left (eq.trans_lt (mul_neg_of_pos_of_neg wp (neg_neg_of_pos ht))) up.le

theorem branch (unit : ‖v‖ = 1) (flat : ∀ i, ⟪v,p i⟫ = 0) (pos : 0 < q j)
    (h : Selected p q v x) :
    ∃ f : Stable.Data n → Space, f (p,q) = x ∧ ContinuousAt f (p,q) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Strict (shift p j v t) q (f (shift p j v t,q)) := by
  obtain ⟨f,eq,cont,good⟩ := signed_regular_branch (regular_crest h.1)
  let d := fun t => (shift p j v t,q)
  have lim : Tendsto d (𝓝[>] 0) (𝓝 (p,q)) := (tends p j v).prodMk_nhds tendsto_const_nhds
  have root := lim.eventually good
  have loc : Tendsto (fun t => f (d t)) (𝓝[>] 0) (𝓝 x) :=
    eq ▸ cont.tendsto.comp lim
  have low : ∀ᶠ t in 𝓝[>] (0:ℝ), mass (shift p j v t) q (f (d t)) < 0 := by
    rcases h.2 with m | y
    · have mlim := (Stable.mass_cont q (mem_iff.mp h.1.1.1).1).tendsto.comp (lim.prodMk_nhds loc)
      exact mlim.eventually (gt_mem_nhds m)
    have high : ContinuousAt (fun z => ⟪v,z⟫) x := by fun_prop
    filter_upwards [self_mem_nhdsWithin,root,
      loc.eventually (high.eventually (lt_mem_nhds y))] with t ht a b
    exact sign unit flat pos ht a.1.1 b
  refine ⟨f,eq,cont,?_⟩
  filter_upwards [root,low] with t h' m
  exact ⟨⟨⟨mem_iff.mpr h'.1.1,m.le⟩,neg_of_mul_pos_right h'.2 h.1.2.le⟩,m⟩

theorem many (inj : Function.Injective p) (unit : ‖v‖ = 1) (flat : ∀ i, ⟪v,p i⟫ = 0)
    (pos : 0 < q j) (h : Plenty r (Selected p q v)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (shift p j v t) ∧
      Plenty r (Strict (shift p j v t) q) := by
  obtain ⟨X,ix,all⟩ := h
  choose f eq cont good using fun i => branch unit flat pos (all i)
  have lin := tends p j v
  have sites := lin.eventually (eventually_injective_family
    (g := fun i (p : Fin n → Space) => p i) (fun i => (continuous_apply i).continuousAt) inj)
  have lim := lin.prodMk_nhds (tendsto_const_nhds (x := q))
  have sep := lim.eventually (eventually_injective_family cont (by simpa only [eq] using ix))
  filter_upwards [sites,sep,eventually_all.mpr good] with t hi hh success
  exact ⟨hi,_,hh,success⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Tilt
