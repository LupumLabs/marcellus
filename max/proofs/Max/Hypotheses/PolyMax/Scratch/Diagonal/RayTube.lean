import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDirection

/-! # A common inverse on a short time interval

In a neighborhood of a regular point on the moving level, a single
field inverse works for every sufficiently close terminal target.
The resulting graphs are connected and contain all nearby regular
solutions. This controls the motion of one connected component without
any separation from critical values elsewhere.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTube

open Electrostatics Level RayChart Set Filter Topology
set_option autoImplicit false
noncomputable section

abbrev Point := unitInterval × Space

def path (c : Space) (t : unitInterval) : Space := (t:ℝ) • c

def graph (g : Space → Space) (b : Space) (t : unitInterval) : Point := (t,g (path b t))

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c x : Space} {u : Point} {t : unitInterval}

theorem continuous : Continuous (fun z : unitInterval × Space => path z.2 z.1) := by
  unfold path
  fun_prop

theorem time_cont (c : Space) : Continuous (path c) :=
  continuous.comp (continuous_id.prodMk continuous_const)

theorem space_cont (t : unitInterval) : Continuous (fun c => path c t) :=
  continuous.comp (continuous_const.prodMk continuous_id)

/-- A preconnected open time interval, including at either endpoint. -/
theorem interval {U : Set unitInterval} (near : U ∈ 𝓝 t) :
    ∃ T ∈ 𝓝 t, T ⊆ U ∧ IsOpen T ∧ IsPreconnected T := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨_,Metric.ball_mem_nhds _ pos,sub,Metric.isOpen_ball,OrdConnected.isPreconnected ?_⟩
  constructor
  intro a ha b hb d hd
  change ((a : ℝ) ≤ (d : ℝ)) ∧ ((d : ℝ) ≤ (b : ℝ)) at hd
  have lo : |(a:ℝ) - (t:ℝ)| < r := by rw [← Real.dist_eq]; exact ha
  have hi : |(b:ℝ) - (t:ℝ)| < r := by rw [← Real.dist_eq]; exact hb
  change dist (d:ℝ) (t:ℝ) < r
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [abs_lt.mp lo,abs_lt.mp hi]

theorem inverse (h : Regular p q c x) :
    ∃ E : OpenPartialHomeomorph Space Space, E.toFun = field p q ∧ x ∈ E.source ∧
      ∀ᶠ b in 𝓝 c, b ∈ E.target ∧ Regular p q b (E.symm b) := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ (field p q) x)
    (LinearMap.ker_eq_bot.mpr h.bij.1) (LinearMap.range_eq_top.mpr h.bij.2)
  have d : HasStrictFDerivAt (field p q) (e : Space →L[ℝ] Space) x :=
    (analyticAt_field h.off q).contDiffAt.hasStrictFDerivAt (n := 1) one_ne_zero
  let E := d.toOpenPartialHomeomorph (field p q)
  have hx : x ∈ E.source := d.mem_toOpenPartialHomeomorph_source
  have hc : c ∈ E.target := h.value ▸ E.map_source hx
  obtain ⟨g,base,cg,hg⟩ := LevelBranch.branch h
  have ct : Continuous (fun b : Space => (p,q,b)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have inside := E.open_source.mem_nhds (show g (p,q,c) ∈ E.source by rwa [base])
  refine ⟨E,rfl,hx,?_⟩
  filter_upwards [E.open_target.mem_nhds hc,ct.continuousAt.eventually hg,
    (cg.comp (f := fun b => (p,q,b)) ct.continuousAt).eventually inside] with b hb reg mem
  have eq : E.symm b = g (p,q,b) :=
    (congrArg E.symm reg.1.value.symm).trans (E.left_inv mem)
  exact ⟨hb,eq.symm ▸ reg.1⟩

structure Tube (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) where
  U : Set Point
  V : Set Space
  T : Set unitInterval
  g : Space → Space
  op : IsOpen U
  near : V ∈ 𝓝 c
  connected : ∀ b ∈ V, IsPreconnected (graph g b '' T)
  sub : ∀ b ∈ V, graph g b '' T ⊆ locus p q (path b)
  all : ∀ b ∈ V, U ∩ locus p q (path b) ⊆ graph g b '' T
  stable : ∀ t ∈ T, ContinuousAt (fun b => graph g b t) c

theorem exists_tube (h : u ∈ locus p q (path c)) : ∃ B : Tube p q c, u ∈ B.U := by
  obtain ⟨E,eq,base,good⟩ := inverse (show Regular p q (path c u.1) u.2 from h)
  obtain ⟨W,hw,V,hv,ok⟩ := mem_nhds_prod_iff.mp
    ((continuous.continuousAt (x := (u.1,c))).eventually good)
  obtain ⟨T,ht,s,op,conn⟩ := interval hw
  have localReg (b) (hb : b ∈ V) (t) (mem : t ∈ T) :
      path b t ∈ E.target ∧ Regular p q (path b t) (E.symm (path b t)) :=
    ok (a := (t,b)) ⟨s mem,hb⟩
  have localCont (b) (hb : b ∈ V) (t) (mem : t ∈ T) :
      ContinuousAt E.symm (path b t) :=
    E.continuousOn_symm.continuousAt (E.open_target.mem_nhds (localReg b hb t mem).1)
  refine ⟨⟨T ×ˢ E.source,V,T,E.symm,op.prod E.open_source,hv,?_,?_,?_,?_⟩,
    mem_of_mem_nhds ht,base⟩
  · intro b hb
    refine conn.image _ fun t mem => ?_
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_id.prodMk_nhds ((localCont b hb t mem).comp (time_cont b).continuousAt)
  · rintro b hb _ ⟨t,mem,rfl⟩
    exact (localReg b hb t mem).2
  · intro b _ v hv
    have val := (show Regular p q (path b v.1) v.2 from hv.2).value
    have e : E v.2 = path b v.1 := by rw [← val,← eq]; rfl
    exact ⟨v.1,hv.1.1,Prod.ext rfl ((congrArg E.symm e.symm).trans (E.left_inv hv.1.2))⟩
  intro t mem
  exact continuousAt_const.prodMk_nhds
    ((localCont c (mem_of_mem_nhds hv) t mem).comp (f := fun b => path b t)
      (space_cont t).continuousAt)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTube
