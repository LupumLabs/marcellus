import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Wide
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Count
import Max.Hypotheses.PolyMax.Offplane.Three.Lobe.Outer
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Whole

/-!
# Three nonzero charges: at most four equilibria, with no hypothesis on them

Three sites s of space not on one line, with copy `Disc.copy s`. Write λ for the weights, Ξ for
the map to the disc of the copy, ratio for `Lobe.ratio s`, that is (m₀/m₂, m₁/m₂) with
mᵢ = λᵢrᵢ³ for the copy (where the power is not zero, charges 0 and 1 of the parameter divided by
its charge 2, `Lobe.ratio_eq_beyond`), and `Lobe.rest` for the set of parameters with nonzero
weights at which ‖Ξ‖ > 1/3. Call a value regular when it is the ratio of no point of the
frontier of the lobe.

* `Lobe.fibre_le`: for sites not on one line and a value with two negative entries, at most
  four parameters with nonzero weights have that value as ratio.
* `Lobe.mixed_le`: charges q with q₀, q₁ < 0 < q₂ at sites not on one line have at most four
  equilibria.
* `Offplane.three_any`: three nonzero charges at sites of space not on one line have at most
  four equilibria.

Sites on one line are not treated here; with every equilibrium nondegenerate, three nonzero
charges at distinct sites on one line have at most two equilibria (`Offplane.three_collinear`).

Proofs. For q₀, q₁ < 0 < q₂ the equilibria of q are the points of the parameters with nonzero
weights whose ratio is P = (q₀/q₂, q₁/q₂) (`Lobe.equilibria_mixed`), and the point is injective
in the parameter (`Triangle.point_injective`). Every value P with two negative entries is of
this form, with q = (P₁, P₂, 1).

Over a regular value P with two negative entries every equilibrium is nondegenerate: a
parameter over P with ‖Ξ‖ = 1/3 has λ₀λ₁ > 0 > λ₀λ₂ (`Lobe.signs_of_ratio`), so it lies on the
frontier of the lobe (`Lobe.third_far`), and elsewhere `Lobe.regular_mixed` applies. So at most
three equilibria are not crests (`Offplane.three_rest`), and the crests are the points of the
parameters of the lobe over P (`Lobe.crests_eq`). On the lobe the ratio is the charge map
beyond the edge (`Lobe.ratio_eqOn_beyond`), injective there (`Triangle.wide`), so at most one
parameter of the lobe lies over P. Hence at most four parameters with nonzero weights lie over
P, and at most three of them in `Lobe.rest`.

Let x be a point of the frontier of the lobe and P its ratio, with two negative entries. Then
the lobe is not empty and `Lobe.rim` applies. On the closure of the lobe, in the far region, the
ratio is the charge map beyond the edge. No point of the lobe lies over P (`Rim.apart` with
`Triangle.wide`). At most two points of the frontier lie over P (`Rim.over` with `Lobe.turns`
and `Lobe.cusps`). At most two points of `Lobe.rest` lie over P: suppose three do. Near each of
them the ratio is a homeomorphism (`Lobe.ratio_local`), so every value close to P has a
preimage close to each of the three. The point x is a limit of points of `Lobe.rest`
(`Lobe.frontier_rest`), the ratio is continuous at x (`Lobe.ratio_contDiffAt`) and open near
each point of `Lobe.rest`, and the image of the frontier has measure zero
(`Lobe.caustic_null`). So some point of `Lobe.rest` close to x has a regular image close to P,
with two negative entries. That value has four preimages in `Lobe.rest`, one near x and one
near each of the three, against the bound of three. A parameter with nonzero weights over P is
in the lobe, on its frontier or in `Lobe.rest` (`Lobe.cases_of_signs`), so at most four lie
over P.

`three_any`: charges all positive or all negative are `Offplane.three_same_any`. Otherwise
one charge has the sign opposite to the other two; negating the charges keeps the equilibria
(`Lone.equilibria_neg`), and relabelling the sites and the charges by the transposition of the
odd site and site 2 keeps the equilibria (`Dual.equilibrium_comp`) and the sites off a line, so
`Lobe.mixed_le` applies.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Lobe

open Electrostatics Challenge Lone Set Filter Topology MeasureTheory
open Triangle (weights point beyond point_injective)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space}

/-- For sites not on one line, the frontier of the lobe of the copy and the parameters with
nonzero weights at which the map to the disc of the copy has norm above 1/3 are disjoint. -/
private theorem frontier_not_rest (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ frontier (Disc.lobe (Disc.copy s))) (ho : x ∈ rest (Disc.copy s)) : False := by
  rw [Disc.lobe_frontier (Disc.area_copy line)] at hx
  exact ho.2.ne' hx.2

/-- For sites not on one line, the frontier of the lobe of the copy lies in the far region. -/
private theorem frontier_far (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ frontier (Disc.lobe (Disc.copy s))) : x ∈ Disc.far (Disc.copy s) := by
  rw [Disc.lobe_frontier (Disc.area_copy line)] at hx
  exact hx.1

/-- A parameter of the far region of the copy has nonzero weights. -/
private theorem far_weights {x : ℝ × ℝ} (hx : x ∈ Disc.far (Disc.copy s)) (i : Fin 3) :
    weights x i ≠ 0 := by
  fin_cases i
  exacts [hx.1.ne',hx.2.1.ne',hx.2.2.1.ne]

/-- For sites not on one line and a value P with two negative entries that is the ratio of no
point of the frontier of the lobe of the copy: at most four parameters with nonzero weights
have ratio P, and at most three parameters with nonzero weights at which the map to the disc of
the copy has norm above 1/3. -/
private theorem regular_count (line : ¬Collinear ℝ (Set.range s)) {P : ℝ × ℝ} (h0 : P.1 < 0)
    (h1 : P.2 < 0) (off : ∀ x ∈ frontier (Disc.lobe (Disc.copy s)), ratio s x ≠ P) :
    {x | (∀ i, weights x i ≠ 0) ∧ ratio s x = P}.encard ≤ 4 ∧
      {x | x ∈ rest (Disc.copy s) ∧ ratio s x = P}.encard ≤ 3 := by
  obtain ⟨v,hv,b,level⟩ := three_level s
  obtain ⟨q,hq⟩ : ∃ q : Fin 3 → ℝ, q = ![P.1, P.2, 1] := ⟨_,rfl⟩
  have q0 : q 0 < 0 := by rw [hq]; exact h0
  have q1 : q 1 < 0 := by rw [hq]; exact h1
  have q2 : 0 < q 2 := by rw [hq]; exact one_pos
  have qP : (q 0 / q 2, q 1 / q 2) = P := by
    rw [hq]
    simp
  obtain ⟨A,hA⟩ : ∃ A : Set (ℝ × ℝ), A = {x | (∀ i, weights x i ≠ 0) ∧ ratio s x = P} :=
    ⟨_,rfl⟩
  obtain ⟨L,hL⟩ : ∃ L : Set (ℝ × ℝ), L = {x | x ∈ Disc.lobe (Disc.copy s) ∧ ratio s x = P} :=
    ⟨_,rfl⟩
  obtain ⟨R,hR⟩ : ∃ R : Set (ℝ × ℝ), R = {x | x ∈ rest (Disc.copy s) ∧ ratio s x = P} :=
    ⟨_,rfl⟩
  have eqA : equilibria q s = point s '' A := by
    rw [equilibria_mixed line q0 q1 q2,qP,hA]
  have reg : ∀ z ∈ equilibria q s, HasNondegenerateHessianAt (potential q s) z := by
    intro z hz
    rw [eqA,hA] at hz
    obtain ⟨x,⟨hx,e⟩,rfl⟩ := hz
    refine regular_mixed line q0 q1 q2 hx (by rw [qP]; exact e) fun hn => off x ?_ e
    obtain ⟨s01,s02⟩ := signs_of_ratio line hx (by rw [e]; exact h0) (by rw [e]; exact h1)
    exact third_far line s01 s02 hn
  have cnt := three_rest hv level line (k := 2) q2 (fun j hj => by
    fin_cases j
    exacts [q0,q1,absurd rfl hj]) reg
  rw [crests_eq hv level line q0 q1 q2,qP,eqA,← hL,
    ← image_sdiff (point_injective line),(point_injective line).encard_image] at cnt
  have one : L.encard ≤ 1 := by
    refine encard_le_one_iff.mpr fun x y hx hy => ?_
    rw [hL] at hx hy
    refine Triangle.wide line hx.1 hy.1 ?_
    rw [← ratio_eqOn_beyond line hx.1.1,← ratio_eqOn_beyond line hy.1.1,hx.2,hy.2]
  have RA : R ⊆ A \ L := by
    rw [hR,hA,hL]
    intro x hx
    refine ⟨⟨hx.1.1,hx.2⟩,fun h => ?_⟩
    exact lt_asymm h.1.2 hx.1.2
  constructor
  · have AL : A ⊆ A \ L ∪ L := by
      rw [sdiff_union_self]
      exact subset_union_left
    rw [← hA]
    calc A.encard ≤ (A \ L ∪ L).encard := encard_le_encard AL
      _ ≤ (A \ L).encard + L.encard := encard_union_le _ _
      _ ≤ 3 + 1 := add_le_add cnt one
      _ = 4 := by norm_num
  · rw [← hR]
    exact (encard_le_encard RA).trans cnt

/-- For sites not on one line and a point x of the frontier of the lobe of the copy whose ratio
has two negative entries, at most two parameters with nonzero weights at which the map to the
disc of the copy has norm above 1/3 have the ratio of x. -/
private theorem rest_le (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ frontier (Disc.lobe (Disc.copy s))) (h0 : (ratio s x).1 < 0)
    (h1 : (ratio s x).2 < 0) :
    {y | y ∈ rest (Disc.copy s) ∧ ratio s y = ratio s x}.encard ≤ 2 := by
  by_contra big
  rw [not_le] at big
  have three : (3 : ℕ∞) ≤ {y | y ∈ rest (Disc.copy s) ∧ ratio s y = ratio s x}.encard := by
    have h := Order.add_one_le_of_lt big
    norm_num at h
    exact h
  obtain ⟨T,TS,T3⟩ := exists_subset_encard_eq three
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := encard_eq_three.mp T3
  have ha := TS (show a ∈ ({a, b, c} : Set (ℝ × ℝ)) by simp)
  have hb := TS (show b ∈ ({a, b, c} : Set (ℝ × ℝ)) by simp)
  have hc := TS (show c ∈ ({a, b, c} : Set (ℝ × ℝ)) by simp)
  have xa : x ≠ a := fun h => frontier_not_rest line hx (h ▸ ha.1)
  have xb : x ≠ b := fun h => frontier_not_rest line hx (h ▸ hb.1)
  have xc : x ≠ c := fun h => frontier_not_rest line hx (h ▸ hc.1)
  have xw : ∀ i, weights x i ≠ 0 := far_weights (frontier_far line hx)
  -- pairwise disjoint open sets about the four points
  obtain ⟨U,hU,pd⟩ := (toFinite ({x, a, b, c} : Set (ℝ × ℝ))).t2_separation
  have mx : x ∈ ({x, a, b, c} : Set (ℝ × ℝ)) := by simp
  have ma : a ∈ ({x, a, b, c} : Set (ℝ × ℝ)) := by simp
  have mb : b ∈ ({x, a, b, c} : Set (ℝ × ℝ)) := by simp
  have mc : c ∈ ({x, a, b, c} : Set (ℝ × ℝ)) := by simp
  -- near each of the three points every value close to that of x has a preimage
  have near : ∀ w : ℝ × ℝ, w ∈ rest (Disc.copy s) → ratio s w = ratio s x →
      ∃ V : Set (ℝ × ℝ), IsOpen V ∧ ratio s x ∈ V ∧
        ∀ P ∈ V, ∃ y, y ∈ rest (Disc.copy s) ∧ y ∈ U w ∧ ratio s y = P := by
    intro w hw e
    obtain ⟨φ,wφ,eq⟩ := ratio_local line hw.1 hw.2.ne'
    have opn : IsOpen (φ.source ∩ rest (Disc.copy s) ∩ U w) :=
      (φ.open_source.inter (rest_open (Disc.area_copy line))).inter (hU w).2
    refine ⟨φ '' (φ.source ∩ rest (Disc.copy s) ∩ U w),
      φ.isOpen_image_of_subset_source opn fun y hy => hy.1.1,
      ⟨w,⟨⟨wφ,hw⟩,(hU w).1⟩,by rw [eq,e]⟩,?_⟩
    rintro P ⟨y,⟨⟨-,yo⟩,yU⟩,rfl⟩
    exact ⟨y,yo,yU,by rw [eq]⟩
  obtain ⟨Va,oa,xVa,pa⟩ := near a ha.1 ha.2
  obtain ⟨Vb,ob,xVb,pb⟩ := near b hb.1 hb.2
  obtain ⟨Vc,oc,xVc,pc⟩ := near c hc.1 hc.2
  obtain ⟨N,hN⟩ : ∃ N : Set (ℝ × ℝ), N = {Q | Q.1 < 0 ∧ Q.2 < 0} := ⟨_,rfl⟩
  have oN : IsOpen N := by
    rw [hN]
    exact (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)
  have oV : IsOpen (Va ∩ Vb ∩ Vc ∩ N) := ((oa.inter ob).inter oc).inter oN
  have xV : ratio s x ∈ Va ∩ Vb ∩ Vc ∩ N := ⟨⟨⟨xVa,xVb⟩,xVc⟩,by rw [hN]; exact ⟨h0,h1⟩⟩
  -- a point of the rest close to x with image close to that of x
  have nb : U x ∩ ratio s ⁻¹' (Va ∩ Vb ∩ Vc ∩ N) ∈ 𝓝 x :=
    inter_mem ((hU x).2.mem_nhds (hU x).1)
      (((ratio_contDiffAt line xw).continuousAt).preimage_mem_nhds (oV.mem_nhds xV))
  obtain ⟨y₀,⟨y₀U,y₀V⟩,y₀o⟩ := mem_closure_iff_nhds.mp (frontier_rest line hx) _ nb
  obtain ⟨φ,yφ,eq⟩ := ratio_local line y₀o.1 y₀o.2.ne'
  obtain ⟨W,hW⟩ : ∃ W : Set (ℝ × ℝ),
      W = φ.source ∩ φ ⁻¹' (Va ∩ Vb ∩ Vc ∩ N) ∩ (rest (Disc.copy s) ∩ U x) := ⟨_,rfl⟩
  have oW : IsOpen W := by
    rw [hW]
    exact (φ.continuousOn.isOpen_inter_preimage φ.open_source oV).inter
      ((rest_open (Disc.area_copy line)).inter (hU x).2)
  have y₀W : y₀ ∈ W := by
    rw [hW]
    exact ⟨⟨yφ,by rw [mem_preimage,eq]; exact y₀V⟩,y₀o,y₀U⟩
  have Wsub : W ⊆ φ.source := by
    rw [hW]
    exact fun y hy => hy.1.1
  -- its image is open, so not inside the image of the frontier
  have oim : IsOpen (φ '' W) := φ.isOpen_image_of_subset_source oW Wsub
  have posv : 0 < volume (φ '' W) := oim.measure_pos volume ⟨φ y₀,y₀,y₀W,rfl⟩
  obtain ⟨Q,⟨y,yW,rfl⟩,Qn⟩ :
      ∃ Q ∈ φ '' W, Q ∉ ratio s '' frontier (Disc.lobe (Disc.copy s)) := by
    by_contra h
    push Not at h
    exact posv.ne' (measure_mono_null h (caustic_null line))
  rw [hW] at yW
  have yo : y ∈ rest (Disc.copy s) := yW.2.1
  have yU : y ∈ U x := yW.2.2
  have yV : ratio s y ∈ Va ∩ Vb ∩ Vc ∩ N := by
    have h := yW.1.2
    rwa [mem_preimage,eq] at h
  have yN : ratio s y ∈ N := yV.2
  rw [hN] at yN
  rw [eq] at Qn
  -- the count over this value
  have cnt := (regular_count line yN.1 yN.2 fun z hz e => Qn ⟨z,hz,e⟩).2
  obtain ⟨ya,yao,yaU,ea⟩ := pa _ yV.1.1.1
  obtain ⟨yb,ybo,ybU,eb⟩ := pb _ yV.1.1.2
  obtain ⟨yc,yco,ycU,ec⟩ := pc _ yV.1.2
  have apart {u w y₁ y₂ : ℝ × ℝ} (hu : u ∈ ({x, a, b, c} : Set (ℝ × ℝ)))
      (hw : w ∈ ({x, a, b, c} : Set (ℝ × ℝ))) (ne : u ≠ w) (h₁ : y₁ ∈ U u) (h₂ : y₂ ∈ U w) :
      y₁ ≠ y₂ := fun h => disjoint_left.mp (pd hu hw ne) h₁ (h ▸ h₂)
  have four : ({y, ya, yb, yc} : Set (ℝ × ℝ)).encard = 4 := by
    rw [encard_insert_of_notMem,encard_insert_of_notMem,encard_pair (apart mb mc bc ybU ycU)]
    · norm_num
    · simp only [mem_insert_iff,mem_singleton_iff,not_or]
      exact ⟨apart ma mb ab yaU ybU,apart ma mc ac yaU ycU⟩
    · simp only [mem_insert_iff,mem_singleton_iff,not_or]
      exact ⟨apart mx ma xa yU yaU,apart mx mb xb yU ybU,apart mx mc xc yU ycU⟩
  have sub : ({y, ya, yb, yc} : Set (ℝ × ℝ)) ⊆
      {z | z ∈ rest (Disc.copy s) ∧ ratio s z = ratio s y} := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨yo,rfl⟩
    · exact ⟨yao,ea⟩
    · exact ⟨ybo,eb⟩
    · exact ⟨yco,ec⟩
  have le := (encard_le_encard sub).trans cnt
  rw [four] at le
  norm_num at le

/-- For sites not on one line and a value P with two negative entries, at most four parameters
with nonzero weights have ratio P. -/
theorem fibre_le (line : ¬Collinear ℝ (Set.range s)) {P : ℝ × ℝ} (h0 : P.1 < 0)
    (h1 : P.2 < 0) : {x | (∀ i, weights x i ≠ 0) ∧ ratio s x = P}.encard ≤ 4 := by
  by_cases hD : ∃ x ∈ frontier (Disc.lobe (Disc.copy s)), ratio s x = P
  · obtain ⟨x,hx,rfl⟩ := hD
    have ne : (Disc.lobe (Disc.copy s)).Nonempty := by
      refine nonempty_iff_ne_empty.mpr fun e => ?_
      rw [e,frontier_empty] at hx
      exact hx
    have xf := frontier_far line hx
    have sub : {y | (∀ i, weights y i ≠ 0) ∧ ratio s y = ratio s x} ⊆
        {z | z ∈ frontier (Disc.lobe (Disc.copy s)) ∧ beyond s z = beyond s x} ∪
          {y | y ∈ rest (Disc.copy s) ∧ ratio s y = ratio s x} := by
      rintro y ⟨hy,e⟩
      obtain ⟨s01,s02⟩ := signs_of_ratio line hy (by rw [e]; exact h0) (by rw [e]; exact h1)
      rcases cases_of_signs line s01 s02 with r | f | o
      · refine absurd ?_ ((Lobe.rim line ne).apart (Triangle.wide line) r hx)
        rw [← ratio_eqOn_beyond line r.1,← ratio_eqOn_beyond line xf,e]
      · refine Or.inl ⟨f,?_⟩
        rw [← ratio_eqOn_beyond line (frontier_far line f),← ratio_eqOn_beyond line xf,e]
      · exact Or.inr ⟨o,e⟩
    refine (encard_le_encard sub).trans ((encard_union_le _ _).trans ?_)
    refine (add_le_add ((Lobe.rim line ne).over (fun _ hn => Lobe.turns line ne hn)
      (Lobe.cusps line ne) (beyond s x)) (rest_le line hx h0 h1)).trans ?_
    norm_num
  · exact (regular_count line h0 h1 fun z hz e => hD ⟨z,hz,e⟩).1

variable {q : Fin 3 → ℝ}

/-- Charges q with q₀, q₁ < 0 < q₂ at sites not on one line have at most four equilibria. -/
theorem mixed_le (line : ¬Collinear ℝ (Set.range s)) (h0 : q 0 < 0) (h1 : q 1 < 0)
    (h2 : 0 < q 2) : (equilibria q s).encard ≤ 4 := by
  rw [equilibria_mixed line h0 h1 h2]
  exact (encard_image_le _ _).trans
    (Lobe.fibre_le line (div_neg_of_neg_of_pos h0 h2) (div_neg_of_neg_of_pos h1 h2))

end

end Max.Hypotheses.PolyMax.Offplane.Lobe

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Challenge Lone

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ}

/-- Relabelling the sites and the charges keeps the equilibria. -/
private theorem equilibria_relabel (e : Fin 3 ≃ Fin 3) :
    equilibria (q ∘ e) (p ∘ e) = equilibria q p :=
  Set.ext fun x => by rw [mem_iff,mem_iff,Dual.equilibrium_comp]

/-- Relabelling keeps the sites off a line. -/
private theorem line_relabel (e : Fin 3 ≃ Fin 3) (line : ¬Collinear ℝ (Set.range p)) :
    ¬Collinear ℝ (Set.range (p ∘ e)) := by
  rwa [e.surjective.range_comp]

/-- Three nonzero reals are all positive, or all negative, or one of them is positive and the
other two negative, or one is negative and the other two positive. -/
private theorem sign_cases (nz : ∀ i, q i ≠ 0) :
    (∀ i, 0 < q i) ∨ (∀ i, q i < 0) ∨
      ∃ k, (0 < q k ∧ ∀ j, j ≠ k → q j < 0) ∨ (0 < (-q) k ∧ ∀ j, j ≠ k → (-q) j < 0) := by
  rcases lt_or_gt_of_ne (nz 0) with a | a <;> rcases lt_or_gt_of_ne (nz 1) with b | b <;>
    rcases lt_or_gt_of_ne (nz 2) with c | c
  · exact Or.inr (Or.inl (by simp [Fin.forall_fin_succ,a,b,c]))
  · exact Or.inr (Or.inr ⟨2,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨1,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨0,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨0,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨1,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨2,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inl (by simp [Fin.forall_fin_succ,a,b,c])

/-- Charges at sites not on one line, positive at site k and negative at the other two, have at
most four equilibria. -/
private theorem one_positive (line : ¬Collinear ℝ (Set.range p)) {k : Fin 3} (hk : 0 < q k)
    (neg : ∀ j, j ≠ k → q j < 0) : (equilibria q p).encard ≤ 4 := by
  have hn (j : Fin 3) (hj : j ≠ 2) : (q ∘ Equiv.swap k 2) j < 0 := by
    refine neg _ ?_
    rwa [Ne,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]
  have h2 : 0 < (q ∘ Equiv.swap k 2) 2 := by
    rwa [Function.comp_apply,Equiv.swap_apply_right]
  rw [← equilibria_relabel (Equiv.swap k 2)]
  exact Lobe.mixed_le (line_relabel _ line) (hn 0 (by decide)) (hn 1 (by decide)) h2

/-- Three nonzero charges at sites of space not on one line have at most four equilibria. -/
theorem three_any (line : ¬Collinear ℝ (Set.range p)) (nz : ∀ i, q i ≠ 0) :
    (equilibria q p).encard ≤ 4 := by
  rcases sign_cases nz with h | h | ⟨k,⟨hk,hn⟩ | ⟨hk,hn⟩⟩
  · exact three_same_any (three_injective line) (Or.inl h)
  · exact three_same_any (three_injective line) (Or.inr h)
  · exact one_positive line hk hn
  · rw [← equilibria_neg]
    exact one_positive line hk hn

end

end Max.Hypotheses.PolyMax.Offplane
