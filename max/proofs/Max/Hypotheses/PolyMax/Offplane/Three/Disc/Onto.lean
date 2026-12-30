import Max.Hypotheses.PolyMax.Offplane.Three.Covering
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Local
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Region
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # The map of a triangle to the disc is a bijection

Three sites p of the complex plane, not on one line. `Disc.map p` is a
bijection of the parameters with positive weights, the open triangle,
onto the open unit disc (`Disc.bijOn`), and its inverse is continuous on
the disc (`Disc.inverse_continuousOn`).

Injectivity (`Disc.injOn`). Two parameters x and y of the open triangle
are the ends of a segment in it, on which ‖Ξ‖ has a largest value below
1. Take ρ between that value and 1. The parameters of the open triangle
with ‖Ξ‖ ≤ ρ form a compact set (`Disc.compact`), on which Ξ is
continuous, and those with ‖Ξ‖ < ρ form an open set near each point of
which Ξ is a homeomorphism (`Disc.local`). The open disc of radius ρ is
simply connected, and the segment is connected. So Ξ is injective on the
segment (`Covering.injOn_of_isCompact`), and Ξ x = Ξ y gives x = y.

Surjectivity (`Disc.image`). The image of the open triangle is open
(`Disc.image_open`) and lies in the open unit disc (`Disc.norm_lt_one`).
For ρ < 1 its part in the closed disc of radius ρ is the image of a
compact set, so the points of the open unit disc outside the image form
an open set. The disc is connected and the image is not empty.

Consequences. There is exactly one parameter of the open triangle with
Ξ = 0 (`Disc.centre`). For 0 < ρ ≤ 1 the parameters of the open triangle
with ‖Ξ‖ < ρ form a connected open set (`Disc.sublevel_connected`,
`Disc.sublevel_open`), the image of the disc of radius ρ under the
inverse (`Disc.sublevel_eq`). For 0 < ρ < 1 its closure is the set
‖Ξ‖ ≤ ρ and its frontier the set ‖Ξ‖ = ρ, within the open triangle
(`Disc.sublevel_closure`, `Disc.sublevel_frontier`).

For three sites of space not on one line, with Ξ the map of their copy
in the complex plane, the region of the triangle is the set ‖Ξ‖ < 1/3
(`Disc.region_eq`). So the region is connected
(`Disc.region_connected`), its closure is the set ‖Ξ‖ ≤ 1/3 and its
frontier the set ‖Ξ‖ = 1/3, within the open triangle
(`Disc.region_closure`, `Disc.region_frontier`), and every point of the
closure has positive weights (`Disc.region_closure_inside`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open Set Metric Triangle Topology

set_option autoImplicit false

variable {p : Fin 3 → ℂ}

/-- The parameters with positive weights are those with positive entries of sum less
than 1. -/
theorem inside_eq : inside = {x : ℝ × ℝ | 0 < x.1} ∩ {x | 0 < x.2} ∩ {x | x.1 + x.2 < 1} := by
  ext x
  simp only [inside,weights,mem_setOf_eq,Fin.forall_fin_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,mem_inter_iff]
  constructor
  · rintro ⟨a,b,c,-⟩
    exact ⟨⟨b,c⟩,by linarith⟩
  · rintro ⟨⟨b,c⟩,a⟩
    exact ⟨by linarith,b,c,fun i => i.elim0⟩

/-- The set of parameters with positive weights is open. -/
theorem inside_open : IsOpen inside := by
  rw [inside_eq]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)

/-- The set of parameters with positive weights is convex. -/
theorem inside_convex : Convex ℝ inside := by
  rw [inside_eq]
  exact ((convex_halfSpace_gt (f := fun x : ℝ × ℝ => x.1) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0).inter
    (convex_halfSpace_gt (f := fun x : ℝ × ℝ => x.2) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0)).inter
      (convex_halfSpace_lt (f := fun x : ℝ × ℝ => x.1 + x.2)
        ⟨fun x y => by simp only [Prod.fst_add,Prod.snd_add]; ring,
          fun c x => by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring⟩ 1)

/-- The parameters (1/3, 1/3) have positive weights. -/
theorem inside_nonempty : inside.Nonempty := by
  refine ⟨(1 / 3,1 / 3),?_⟩
  rw [inside_eq]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> simp only [mem_setOf_eq] <;> norm_num

/-- For sites not on one line the map to the disc is injective on the parameters with
positive weights. -/
theorem injOn (line : area p ≠ 0) : InjOn (map p) inside := by
  intro x hx y hy e
  have seg : segment ℝ x y ⊆ inside := inside_convex.segment_subset hx hy
  have cpt : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨m,hm,max⟩ := cpt.exists_isMaxOn ⟨x,left_mem_segment ℝ x y⟩
    (continuous_norm.comp_continuousOn ((continuousOn line).mono seg))
  have m1 := norm_lt_one line (seg hm)
  have ρ1 : (‖map p m‖ + 1) / 2 < 1 := by linarith
  have mρ : ‖map p m‖ < (‖map p m‖ + 1) / 2 := by linarith
  have ρ0 : 0 < (‖map p m‖ + 1) / 2 := by linarith [norm_nonneg (map p m)]
  generalize (‖map p m‖ + 1) / 2 = ρ at ρ1 mρ ρ0
  have KA : {z | z ∈ inside ∧ ‖map p z‖ ≤ ρ} ∩ map p ⁻¹' ball 0 ρ =
      inside ∩ map p ⁻¹' ball 0 ρ := by
    ext z
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage,mem_ball_zero_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  haveI : ContractibleSpace (ball (0 : ℂ) ρ) :=
    (convex_ball (0 : ℂ) ρ).contractibleSpace ⟨0,mem_ball_self ρ0⟩
  haveI : LocPathConnectedSpace (ball (0 : ℂ) ρ) := isOpen_ball.locPathConnectedSpace
  refine Covering.injOn_of_isCompact (A := ball 0 ρ) (compact line ρ1)
    ((continuousOn line).mono fun z hz => hz.1) ?_ (fun z hz => ?_)
    (convex_segment x y).isPreconnected (fun z hz => ?_) (left_mem_segment ℝ x y)
    (right_mem_segment ℝ x y) e
  · rw [KA]
    exact (continuousOn line).isOpen_inter_preimage inside_open isOpen_ball
  · obtain ⟨φ,hφ,eq⟩ := Disc.«local» line hz.1.1
    exact ⟨φ,hφ,fun _ _ => by rw [eq]⟩
  · have le : ‖map p z‖ ≤ ‖map p m‖ := max hz
    exact ⟨⟨seg hz,le.trans mρ.le⟩,mem_ball_zero_iff.mpr (le.trans_lt mρ)⟩

/-- For sites not on one line the image of the parameters with positive weights under the
map to the disc is open. -/
theorem image_open (line : area p ≠ 0) : IsOpen (map p '' inside) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨φ,hφ,eq⟩ := Disc.«local» line hx
  have opn : IsOpen (φ '' (φ.source ∩ inside)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter inside_open) inter_subset_left
  refine Filter.mem_of_superset (opn.mem_nhds ⟨x,⟨hφ,hx⟩,by rw [eq]⟩) ?_
  rintro _ ⟨e,he,rfl⟩
  exact ⟨e,he.2,by rw [eq]⟩

/-- For sites not on one line the map to the disc takes the parameters with positive
weights onto the open unit disc. -/
theorem image (line : area p ≠ 0) : map p '' inside = ball 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_ball_zero_iff.mpr (norm_lt_one line hx)
  have closed (ρ : ℝ) (hρ : ρ < 1) : IsClosed (map p '' {x | x ∈ inside ∧ ‖map p x‖ ≤ ρ}) :=
    ((compact line hρ).image_of_continuousOn
      ((continuousOn line).mono fun z hz => hz.1)).isClosed
  have opn : IsOpen (⋃ ρ : {ρ : ℝ // ρ < 1},
      ball (0 : ℂ) ρ \ map p '' {x | x ∈ inside ∧ ‖map p x‖ ≤ ρ}) :=
    isOpen_iUnion fun ρ => isOpen_ball.sdiff (closed ρ ρ.2)
  refine isPreconnected_ball.subset_left_of_subset_union (image_open line) opn ?_ ?_ ?_
  · refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ hu
    obtain ⟨ρ,hρ⟩ := mem_iUnion.mp hu
    exact hρ.2 ⟨x,⟨hx,(mem_ball_zero_iff.mp hρ.1).le⟩,rfl⟩
  · intro y hy
    by_cases h : y ∈ map p '' inside
    · exact Or.inl h
    · have y1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
      refine Or.inr (mem_iUnion.mpr ⟨⟨(‖y‖ + 1) / 2,by linarith⟩,?_,?_⟩)
      · exact mem_ball_zero_iff.mpr (by linarith)
      · rintro ⟨x,hx,rfl⟩
        exact h ⟨x,hx.1,rfl⟩
  · obtain ⟨x,hx⟩ := inside_nonempty
    exact ⟨map p x,mem_ball_zero_iff.mpr (norm_lt_one line hx),x,hx,rfl⟩

/-- For sites not on one line the map to the disc is a bijection of the parameters with
positive weights onto the open unit disc. -/
theorem bijOn (line : area p ≠ 0) : BijOn (map p) inside (ball 0 1) :=
  ⟨fun _ hx => mem_ball_zero_iff.mpr (norm_lt_one line hx),injOn line,(image line).ge⟩

/-- For sites not on one line there is exactly one pair of parameters with positive weights
at which the map to the disc is 0. -/
theorem centre (line : area p ≠ 0) : ∃! x, x ∈ inside ∧ map p x = 0 := by
  obtain ⟨x,hx,e⟩ := (bijOn line).surjOn (mem_ball_self one_pos)
  exact ⟨x,⟨hx,e⟩,fun y hy => injOn line hy.1 hx (hy.2.trans e.symm)⟩

/-- For sites not on one line the inverse of the map to the disc is continuous on the open
unit disc. -/
theorem inverse_continuousOn (line : area p ≠ 0) :
    ContinuousOn (Function.invFunOn (map p) inside) (ball 0 1) := by
  intro y hy
  rw [← image line] at hy
  have gy := Function.invFunOn_mem hy
  have ey := Function.invFunOn_eq hy
  obtain ⟨φ,hφ,eq⟩ := Disc.«local» line gy
  have opn : IsOpen (φ '' (φ.source ∩ inside)) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter inside_open) inter_subset_left
  have mem : y ∈ φ '' (φ.source ∩ inside) := ⟨_,⟨hφ,gy⟩,by rw [eq,ey]⟩
  have tgt : y ∈ φ.target := by
    obtain ⟨e,he,rfl⟩ := mem
    exact φ.map_source he.1
  refine ((φ.continuousAt_symm tgt).congr ?_).continuousWithinAt
  filter_upwards [opn.mem_nhds mem]
  rintro _ ⟨e,he,rfl⟩
  have im : φ e ∈ map p '' inside := ⟨e,he.2,by rw [eq]⟩
  rw [φ.left_inv he.1]
  exact (injOn line (Function.invFunOn_mem im) he.2
    ((Function.invFunOn_eq im).trans (by rw [eq]))).symm

/-- For sites not on one line and ρ ≤ 1, the parameters with positive weights at which the
norm of the map to the disc is less than ρ are the image of the open disc of radius ρ under
the inverse. -/
theorem sublevel_eq (line : area p ≠ 0) {ρ : ℝ} (h1 : ρ ≤ 1) :
    {x | x ∈ inside ∧ ‖map p x‖ < ρ} = Function.invFunOn (map p) inside '' ball 0 ρ := by
  ext x
  constructor
  · rintro ⟨hx,lt⟩
    exact ⟨map p x,mem_ball_zero_iff.mpr lt,(injOn line).leftInvOn_invFunOn hx⟩
  · rintro ⟨y,hy,rfl⟩
    have im : y ∈ map p '' inside := by
      rw [image line]
      exact ball_subset_ball h1 hy
    refine ⟨Function.invFunOn_mem im,?_⟩
    rw [Function.invFunOn_eq im]
    exact mem_ball_zero_iff.mp hy

/-- For sites not on one line and 0 < ρ ≤ 1, the parameters with positive weights at which
the norm of the map to the disc is less than ρ form a connected set. -/
theorem sublevel_connected (line : area p ≠ 0) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    IsConnected {x | x ∈ inside ∧ ‖map p x‖ < ρ} := by
  rw [sublevel_eq line h1]
  exact ⟨(nonempty_ball.mpr h0).image _,
    isPreconnected_ball.image _ ((inverse_continuousOn line).mono (ball_subset_ball h1))⟩

/-- For sites not on one line, the parameters with positive weights at which the norm of the
map to the disc is less than ρ form an open set. -/
theorem sublevel_open (line : area p ≠ 0) (ρ : ℝ) :
    IsOpen {x | x ∈ inside ∧ ‖map p x‖ < ρ} := by
  have e : {x | x ∈ inside ∧ ‖map p x‖ < ρ} = inside ∩ map p ⁻¹' ball 0 ρ := by
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,mem_ball_zero_iff]
  rw [e]
  exact (continuousOn line).isOpen_inter_preimage inside_open isOpen_ball

/-- For sites not on one line and 0 < ρ < 1, the closure of the set of parameters with
positive weights at which the norm of the map to the disc is less than ρ is the set of those
at which it is at most ρ. -/
theorem sublevel_closure (line : area p ≠ 0) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    closure {x | x ∈ inside ∧ ‖map p x‖ < ρ} = {x | x ∈ inside ∧ ‖map p x‖ ≤ ρ} := by
  refine Subset.antisymm
    (closure_minimal (fun x hx => ⟨hx.1,hx.2.le⟩) (compact line h1).isClosed) ?_
  rintro x ⟨hx,le⟩
  have mem : map p x ∈ closure (ball (0 : ℂ) ρ) := by
    rw [closure_ball 0 h0.ne']
    exact mem_closedBall_zero_iff.mpr le
  have one : map p x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (norm_lt_one line hx)
  have c := ((inverse_continuousOn line (map p x) one).mono
    (ball_subset_ball h1.le)).mem_closure_image mem
  rwa [(injOn line).leftInvOn_invFunOn hx,← sublevel_eq line h1.le] at c

/-- For sites not on one line and 0 < ρ < 1, the frontier of the set of parameters with
positive weights at which the norm of the map to the disc is less than ρ is the set of those
at which it is ρ. -/
theorem sublevel_frontier (line : area p ≠ 0) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    frontier {x | x ∈ inside ∧ ‖map p x‖ < ρ} = {x | x ∈ inside ∧ ‖map p x‖ = ρ} := by
  rw [(sublevel_open line ρ).frontier_eq,sublevel_closure line h0 h1]
  ext x
  simp only [mem_sdiff,mem_setOf_eq,not_and,not_lt]
  exact ⟨fun h => ⟨h.1.1,le_antisymm h.1.2 (h.2 h.1.1)⟩,
    fun h => ⟨⟨h.1,h.2.le⟩,fun _ => h.2.ge⟩⟩

section Region

open scoped RealInnerProductSpace

variable {s : Fin 3 → Space}

/-- The region of three sites not on one line is connected. -/
theorem region_connected (line : ¬Collinear ℝ (Set.range s)) : IsConnected (region s) := by
  rw [region_eq line]
  exact sublevel_connected (area_copy line) (by norm_num) (by norm_num)

/-- The closure of the region of three sites not on one line is the set of parameters with
positive weights at which the map to the disc of the copy has norm at most 1/3. -/
theorem region_closure (line : ¬Collinear ℝ (Set.range s)) :
    closure (region s) = {x | x ∈ inside ∧ ‖map (copy s) x‖ ≤ 1 / 3} := by
  rw [region_eq line]
  exact sublevel_closure (area_copy line) (by norm_num) (by norm_num)

/-- The frontier of the region of three sites not on one line is the set of parameters with
positive weights at which the map to the disc of the copy has norm 1/3. -/
theorem region_frontier (line : ¬Collinear ℝ (Set.range s)) :
    frontier (region s) = {x | x ∈ inside ∧ ‖map (copy s) x‖ = 1 / 3} := by
  rw [region_eq line]
  exact sublevel_frontier (area_copy line) (by norm_num) (by norm_num)

/-- Every point of the closure of the region of three sites not on one line has positive
weights. -/
theorem region_closure_inside (line : ¬Collinear ℝ (Set.range s)) :
    closure (region s) ⊆ inside := by
  rw [region_closure line]
  exact fun x hx => hx.1

end Region

end Max.Hypotheses.PolyMax.Offplane.Disc
