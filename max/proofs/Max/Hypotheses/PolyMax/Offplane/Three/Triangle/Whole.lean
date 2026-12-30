import Max.Hypotheses.PolyMax.Offplane.Row
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Exact
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Outer
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Param

/-!
# Three charges of one sign: at most four equilibria, with no hypothesis on them

Three sites s of space not on one line. Write N for the normalised charges
(`Triangle.normal`), K for the region, and call a value regular when it is the image of no
point of the frontier of K.

* `Triangle.fibre_le`: at most four parameters with positive weights have a given image
  under N.
* `Offplane.three_positive_any`: three positive charges at distinct sites have at most four
  equilibria.
* `Offplane.three_same_any`: the same for three charges all positive or all negative.

Proofs. The equilibria of positive charges t are the points of the parameters with positive
weights whose image under N is the ratio of t (`Triangle.equilibria_eq`). A parameter with
positive weights is in K, on its frontier or in the outer set (`Triangle.inside_cases`).

Over a regular value every equilibrium is nondegenerate (`Triangle.regular`), so the count
from the minima in the plane applies (`Offplane.like_card`): the number of parameters over
the value plus 1 is 3 plus twice the number of those in K, and K holds at most one
(`Triangle.sheet`). Hence at most four parameters lie over a regular value, and at most three
of them in the outer set.

Let x be a point of the frontier and P its image. No point of K lies over P (`Rim.apart`).
At most two points of the frontier lie over P (`Rim.over`). At most two points of the outer
set lie over P: suppose three do. Near each of them N is a homeomorphism
(`Triangle.normal_local_outer`), so every value close to P has a preimage close to each of
the three. The point x is a limit of points of the outer set (`Triangle.frontier_outer`),
N is open there, and the image of the frontier has measure zero (`Triangle.caustic_null`).
So some point of the outer set close to x has a regular image close to P. That value has
four preimages in the outer set, one near x and one near each of the three, against the
bound of three. So at most four parameters lie over P.

Sites on one line: `Offplane.like_row`.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Challenge Lone Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space}

/-- For sites not on one line, the region and the outer set are disjoint. -/
private theorem region_outer (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ region s) (ho : x ∈ outer s) : False := by
  rw [Disc.region_eq line] at hx
  exact lt_asymm hx.2 ho.2

/-- For sites not on one line, the frontier of the region and the outer set are disjoint. -/
private theorem frontier_not_outer (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ frontier (region s)) (ho : x ∈ outer s) : False := by
  rw [Disc.region_frontier line] at hx
  exact ho.2.ne' hx.2

/-- Positive charges t at sites not on one line whose ratio is the image of no point of the
frontier of the region: at most four parameters with positive weights have normalised charges
the ratio of t, and at most three parameters of the outer set. -/
private theorem regular_count (line : ¬Collinear ℝ (Set.range s)) {t : Fin 3 → ℝ}
    (pos : ∀ i, 0 < t i) (off : ∀ x ∈ frontier (region s), normal s x ≠ ratio t) :
    {x | x ∈ Disc.inside ∧ normal s x = ratio t}.encard ≤ 4 ∧
      {x | x ∈ outer s ∧ normal s x = ratio t}.encard ≤ 3 := by
  obtain ⟨v,hv,b,level⟩ := three_level s
  obtain ⟨A,hA⟩ : ∃ A : Set (ℝ × ℝ), A = {x | x ∈ Disc.inside ∧ normal s x = ratio t} :=
    ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B : Set (ℝ × ℝ), B = {x | x ∈ region s ∧ normal s x = ratio t} := ⟨_,rfl⟩
  obtain ⟨O,hO⟩ : ∃ O : Set (ℝ × ℝ), O = {x | x ∈ outer s ∧ normal s x = ratio t} := ⟨_,rfl⟩
  have reg : ∀ z ∈ equilibria t s, HasNondegenerateHessianAt (potential t s) z := by
    intro z hz
    rw [equilibria_eq line pos] at hz
    obtain ⟨x,⟨hx,e⟩,rfl⟩ := hz
    refine regular line pos hx e fun h => off x ?_ e
    rw [Disc.region_frontier line]
    exact ⟨hx,h⟩
  obtain ⟨fin,card⟩ := like_card hv level (by norm_num) (three_injective line) pos reg
  rw [equilibria_eq line pos,← hA] at fin card
  rw [minima_eq hv level line pos,← hB,ncard_image_of_injective _ (point_injective line),
    ncard_image_of_injective _ (point_injective line)] at card
  have finA : A.Finite := fin.of_finite_image (point_injective line).injOn
  have BA : B ⊆ A := by
    rw [hA,hB]
    exact fun x hx => ⟨(Disc.region_closure_inside line) (subset_closure hx.1),hx.2⟩
  have OA : O ⊆ A := by
    rw [hA,hO]
    exact fun x hx => ⟨hx.1.1,hx.2⟩
  have finB : B.Finite := finA.subset BA
  have finO : O.Finite := finA.subset OA
  have one : B.ncard ≤ 1 := by
    refine (ncard_le_one_iff finB).mpr fun {x y} hx hy => ?_
    rw [hB] at hx hy
    exact (sheet_iff line).mp (sheet line) hx.1 hy.1 (hx.2.trans hy.2.symm)
  have split : A = B ∪ O := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset BA OA)
    rw [hA] at hx
    rcases inside_cases line hx.1 with r | f | o
    · exact Or.inl (by rw [hB]; exact ⟨r,hx.2⟩)
    · exact absurd hx.2 (off x f)
    · exact Or.inr (by rw [hO]; exact ⟨o,hx.2⟩)
  have disj : Disjoint B O := by
    rw [hB,hO]
    exact disjoint_left.mpr fun x hx ho => region_outer line hx.1 ho.1
  have sum : A.ncard = B.ncard + O.ncard := by
    rw [split]
    exact ncard_union_eq disj finB finO
  rw [← hA,← hO,← finA.cast_ncard_eq,← finO.cast_ncard_eq]
  constructor
  · have : A.ncard ≤ 4 := by omega
    exact_mod_cast this
  · have : O.ncard ≤ 3 := by omega
    exact_mod_cast this

/-- For sites not on one line and a point x of the frontier of the region, at most two
parameters of the outer set have the normalised charges of x. -/
private theorem outer_le (line : ¬Collinear ℝ (Set.range s)) {x : ℝ × ℝ}
    (hx : x ∈ frontier (region s)) :
    {y | y ∈ outer s ∧ normal s y = normal s x}.encard ≤ 2 := by
  by_contra big
  rw [not_le] at big
  have three : (3 : ℕ∞) ≤ {y | y ∈ outer s ∧ normal s y = normal s x}.encard := by
    have h := Order.add_one_le_of_lt big
    norm_num at h
    exact h
  obtain ⟨T,TS,T3⟩ := exists_subset_encard_eq three
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := encard_eq_three.mp T3
  have ha := TS (show a ∈ ({a, b, c} : Set (ℝ × ℝ)) by simp)
  have hb := TS (show b ∈ ({a, b, c} : Set (ℝ × ℝ)) by simp)
  have hc := TS (show c ∈ ({a, b, c} : Set (ℝ × ℝ)) by simp)
  have xa : x ≠ a := fun h => frontier_not_outer line hx (h ▸ ha.1)
  have xb : x ≠ b := fun h => frontier_not_outer line hx (h ▸ hb.1)
  have xc : x ≠ c := fun h => frontier_not_outer line hx (h ▸ hc.1)
  have xin : x ∈ Disc.inside := (Disc.region_closure_inside line) (frontier_subset_closure hx)
  -- pairwise disjoint open sets about the four points
  obtain ⟨U,hU,pd⟩ := (toFinite ({x, a, b, c} : Set (ℝ × ℝ))).t2_separation
  have mx : x ∈ ({x, a, b, c} : Set (ℝ × ℝ)) := by simp
  have ma : a ∈ ({x, a, b, c} : Set (ℝ × ℝ)) := by simp
  have mb : b ∈ ({x, a, b, c} : Set (ℝ × ℝ)) := by simp
  have mc : c ∈ ({x, a, b, c} : Set (ℝ × ℝ)) := by simp
  -- near each of the three points every value close to that of x has a preimage
  have near : ∀ w : ℝ × ℝ, w ∈ outer s → normal s w = normal s x →
      ∃ V : Set (ℝ × ℝ), IsOpen V ∧ normal s x ∈ V ∧
        ∀ P ∈ V, ∃ y, y ∈ outer s ∧ y ∈ U w ∧ normal s y = P := by
    intro w hw e
    obtain ⟨φ,wφ,eq⟩ := normal_local_outer line hw
    have opn : IsOpen (φ.source ∩ outer s ∩ U w) :=
      (φ.open_source.inter (outer_open line)).inter (hU w).2
    refine ⟨φ '' (φ.source ∩ outer s ∩ U w),
      φ.isOpen_image_of_subset_source opn fun y hy => hy.1.1,
      ⟨w,⟨⟨wφ,hw⟩,(hU w).1⟩,by rw [eq,e]⟩,?_⟩
    rintro P ⟨y,⟨⟨-,yo⟩,yU⟩,rfl⟩
    exact ⟨y,yo,yU,by rw [eq]⟩
  obtain ⟨Va,oa,xVa,pa⟩ := near a ha.1 ha.2
  obtain ⟨Vb,ob,xVb,pb⟩ := near b hb.1 hb.2
  obtain ⟨Vc,oc,xVc,pc⟩ := near c hc.1 hc.2
  have oV : IsOpen (Va ∩ Vb ∩ Vc) := (oa.inter ob).inter oc
  have xV : normal s x ∈ Va ∩ Vb ∩ Vc := ⟨⟨xVa,xVb⟩,xVc⟩
  -- a point of the outer set close to x with image close to that of x
  have nb : U x ∩ normal s ⁻¹' (Va ∩ Vb ∩ Vc) ∈ 𝓝 x :=
    inter_mem ((hU x).2.mem_nhds (hU x).1)
      ((normal_continuousAt line xin).preimage_mem_nhds (oV.mem_nhds xV))
  obtain ⟨y₀,⟨y₀U,y₀V⟩,y₀o⟩ := mem_closure_iff_nhds.mp (frontier_outer line hx) _ nb
  obtain ⟨φ,yφ,eq⟩ := normal_local_outer line y₀o
  obtain ⟨W,hW⟩ : ∃ W : Set (ℝ × ℝ),
      W = φ.source ∩ φ ⁻¹' (Va ∩ Vb ∩ Vc) ∩ (outer s ∩ U x) := ⟨_,rfl⟩
  have oW : IsOpen W := by
    rw [hW]
    exact (φ.continuousOn.isOpen_inter_preimage φ.open_source oV).inter
      ((outer_open line).inter (hU x).2)
  have y₀W : y₀ ∈ W := by
    rw [hW]
    exact ⟨⟨yφ,by rw [mem_preimage,eq]; exact y₀V⟩,y₀o,y₀U⟩
  have Wsub : W ⊆ φ.source := by
    rw [hW]
    exact fun y hy => hy.1.1
  -- its image is open, so not inside the image of the frontier
  have oim : IsOpen (φ '' W) := φ.isOpen_image_of_subset_source oW Wsub
  have posv : 0 < volume (φ '' W) := oim.measure_pos volume ⟨φ y₀,y₀,y₀W,rfl⟩
  obtain ⟨Q,⟨y,yW,rfl⟩,Qn⟩ : ∃ Q ∈ φ '' W, Q ∉ normal s '' frontier (region s) := by
    by_contra h
    push Not at h
    exact posv.ne' (measure_mono_null h (caustic_null line))
  rw [hW] at yW
  have yo : y ∈ outer s := yW.2.1
  have yU : y ∈ U x := yW.2.2
  have yV : normal s y ∈ Va ∩ Vb ∩ Vc := by
    have h := yW.1.2
    rwa [mem_preimage,eq] at h
  rw [eq] at Qn
  -- the count over this value
  have cnt := (regular_count line (t := charge s y) (fun i => charge_pos_of_pos line yo.1 i)
    fun z hz e => Qn ⟨z,hz,e⟩).2
  obtain ⟨ya,yao,yaU,ea⟩ := pa _ yV.1.1
  obtain ⟨yb,ybo,ybU,eb⟩ := pb _ yV.1.2
  obtain ⟨yc,yco,ycU,ec⟩ := pc _ yV.2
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
      {z | z ∈ outer s ∧ normal s z = ratio (charge s y)} := by
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨yo,rfl⟩
    · exact ⟨yao,ea⟩
    · exact ⟨ybo,eb⟩
    · exact ⟨yco,ec⟩
  have le := (encard_le_encard sub).trans cnt
  rw [four] at le
  norm_num at le

/-- For sites not on one line, at most four parameters with positive weights have given
normalised charges. -/
theorem fibre_le (line : ¬Collinear ℝ (Set.range s)) (P : ℝ × ℝ) :
    {x | x ∈ Disc.inside ∧ normal s x = P}.encard ≤ 4 := by
  by_cases hD : ∃ x ∈ frontier (region s), normal s x = P
  · obtain ⟨x,hx,rfl⟩ := hD
    have sub : {y | y ∈ Disc.inside ∧ normal s y = normal s x} ⊆
        {z | z ∈ frontier (region s) ∧ normal s z = normal s x} ∪
          {y | y ∈ outer s ∧ normal s y = normal s x} := by
      rintro y ⟨hy,e⟩
      rcases inside_cases line hy with r | f | o
      · exact absurd e ((rim line).apart ((sheet_iff line).mp (sheet line)) r hx)
      · exact Or.inl ⟨f,e⟩
      · exact Or.inr ⟨o,e⟩
    refine (encard_le_encard sub).trans ((encard_union_le _ _).trans ?_)
    refine (add_le_add ((rim line).over (fun _ hn => turns line hn) (cusps line) (normal s x))
      (outer_le line hx)).trans ?_
    norm_num
  · by_cases ne : ∃ y, y ∈ Disc.inside ∧ normal s y = P
    · obtain ⟨y,hy,rfl⟩ := ne
      exact (regular_count line (t := charge s y) (fun i => charge_pos_of_pos line hy i)
        fun z hz e => hD ⟨z,hz,e⟩).1
    · have empty : {x | x ∈ Disc.inside ∧ normal s x = P} = ∅ :=
        eq_empty_of_forall_notMem fun y hy => ne ⟨y,hy⟩
      rw [empty,encard_empty]
      exact zero_le

end

end Max.Hypotheses.PolyMax.Offplane.Triangle

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Challenge Lone

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ}

/-- Three positive charges at distinct sites have at most four equilibria. -/
theorem three_positive_any (inj : Function.Injective p) (pos : ∀ i, 0 < q i) :
    (equilibria q p).encard ≤ 4 := by
  by_cases line : Collinear ℝ (Set.range p)
  · refine (like_row (by norm_num) inj pos line).trans ?_
    norm_num
  · rw [Triangle.equilibria_eq line pos]
    exact (Set.encard_image_le _ _).trans (Triangle.fibre_le line _)

/-- Three charges at distinct sites, all positive or all negative, have at most four
equilibria. -/
theorem three_same_any (inj : Function.Injective p)
    (same : (∀ i, 0 < q i) ∨ ∀ i, q i < 0) : (equilibria q p).encard ≤ 4 := by
  rcases same with pos | neg
  · exact three_positive_any inj pos
  · rw [← equilibria_neg]
    exact three_positive_any inj fun i => neg_pos.mpr (neg i)

end

end Max.Hypotheses.PolyMax.Offplane
