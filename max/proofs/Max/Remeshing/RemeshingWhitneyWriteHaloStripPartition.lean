import Max.Remeshing.RemeshingWriteHaloStripCarrier

/-! Distinct cells on either native strip mesh have disjoint open interiors in the
Cartesian plane. Integer column bands separate distant triangles. Within one band
the separating lines come from a fixed table checked on the actual triangle vertices. -/

namespace Max.RemeshingWhitneyWriteHaloStrip

open Set
open RemeshingWhitneyNoDwellGeometry (Point)
open WhitneyWriteHaloControlsGeometry (carrier chart chart_apply)

set_option autoImplicit false

private def Side (p : Fin 3 → PointQ) (a b d : ℚ) : Prop :=
  ∀ k, a*(p k).1 + b*(p k).2 ≤ d

private def Separates (p q : Fin 3 → PointQ) : Prop :=
  ∃ a b d : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧ Side p a b d ∧ Side q (-a) (-b) (-d)

private theorem side_carrier (p : Fin 3 → PointQ) (a b d : ℚ) (h : Side p a b d)
    {z : Point} (hz : z ∈ carrier p) : (a:ℝ)*z.1 + (b:ℝ)*z.2 ≤ (d:ℝ) := by
  rcases hz with ⟨⟨u,v⟩, ⟨hu,hv,hs⟩, rfl⟩
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  change u + v ≤ 1 at hs
  have hR (k : Fin 3) : (a:ℝ)*((p k).1:ℝ) + (b:ℝ)*((p k).2:ℝ) ≤ (d:ℝ) := by
    exact_mod_cast h k
  rw [chart_apply]
  change (a:ℝ)*(u*(((p 1).1:ℝ)-(p 0).1) + v*(((p 2).1:ℝ)-(p 0).1) + (p 0).1) +
    (b:ℝ)*(u*(((p 1).2:ℝ)-(p 0).2) + v*(((p 2).2:ℝ)-(p 0).2) + (p 0).2) ≤ d
  nlinarith only [mul_nonneg (show 0 ≤ 1-u-v by linarith) (sub_nonneg.mpr (hR 0)),
    mul_nonneg hu (sub_nonneg.mpr (hR 1)), mul_nonneg hv (sub_nonneg.mpr (hR 2))]

private theorem interior_disjoint_of_separates {p q : Fin 3 → PointQ} (s : Separates p q) :
    Disjoint (interior (carrier p)) (interior (carrier q)) := by
  obtain ⟨a,b,d,hn,hp,hq⟩ := s
  rw [Set.disjoint_left]
  rintro ⟨x,y⟩ hx hy
  have hmem : (x,y) ∈ interior (carrier p) ∩ interior (carrier q) := ⟨hx,hy⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) _ hmem
  have onLine (z : Point) (hz : z ∈ interior (carrier p) ∩ interior (carrier q)) :
      (a:ℝ)*z.1 + (b:ℝ)*z.2 = (d:ℝ) := by
    have low := side_carrier p _ _ _ hp (interior_subset hz.1)
    have high := side_carrier q _ _ _ hq (interior_subset hz.2)
    push_cast at high
    linarith
  have center := onLine _ hmem
  have halfPos : 0 < ε/2 := by positivity
  rcases hn with ha | hb
  · have step : (x+ε/2,y) ∈ Metric.ball (x,y) ε := by
      rw [Metric.mem_ball, dist_prod_same_right, Real.dist_eq, add_sub_cancel_left, abs_of_pos halfPos]
      linarith
    have zero : (a:ℝ)*(ε/2) = 0 := by
      have moved := onLine _ (hball step)
      dsimp at center moved
      linarith
    exact (mul_ne_zero (by exact_mod_cast ha) halfPos.ne') zero
  · have step : (x,y+ε/2) ∈ Metric.ball (x,y) ε := by
      rw [Metric.mem_ball, dist_prod_same_left, Real.dist_eq, add_sub_cancel_left, abs_of_pos halfPos]
      linarith
    have zero : (b:ℝ)*(ε/2) = 0 := by
      have moved := onLine _ (hball step)
      dsimp at center moved
      linarith
    exact (mul_ne_zero (by exact_mod_cast hb) halfPos.ne') zero

private inductive Band (n : ℕ)
  | left
  | column (i : Fin n)
  | right
  deriving DecidableEq

private def lower {n : ℕ} : Band n → ℤ
  | .left => -1
  | .column i => i.val
  | .right => n

private def origin {n : ℕ} : Band n → ℚ
  | .left => 0
  | .column i => i.val
  | .right => n

private def bandClass {n : ℕ} : Band n → Fin 3
  | .left => 0
  | .column _ => 1
  | .right => 2

private def shapeClass : Shape → Fin 3
  | .leftLower | .source | .leftUpper | .childTop | .childBottom => 0
  | .lowerOne | .lowerTwo | .upperOne | .upperTwo => 1
  | .rightLower | .rightMiddle | .rightUpper => 2

private def lowX (k : Fin 3) : ℚ := if k = 0 then -1 else 0

private theorem band_origin {n : ℕ} (b : Band n) :
    (lower b : ℚ) = origin b + lowX (bandClass b) := by
  cases b <;> norm_num [lower, origin, lowX, bandClass, Fin.ext_iff]

private theorem lower_injective {n : ℕ} : Function.Injective (lower (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [lower, Fin.ext_iff] <;> omega

private theorem shape_x (s : Shape) (k : Fin 3) :
    lowX (shapeClass s) ≤ (corners s k).1 ∧ (corners s k).1 ≤ lowX (shapeClass s) + 1 := by
  revert s k
  decide +kernel

private def ordinaryBand {n : ℕ} : Ordinary n → Band n
  | .left _ => .left
  | .column i _ _ => .column i
  | .right _ | .tip => .right

/-- A common address space lets the same geometric proof cover both levels. -/
private abbrev Tile (n : ℕ) := Cell n ⊕ Bool

private def tileBand {n : ℕ} : Tile n → Band n
  | .inl (some c) => ordinaryBand c
  | .inl none | .inr _ => .left

private def tileShape {n : ℕ} : Tile n → Shape
  | .inl c => coarseShape c
  | .inr t => if t then .childTop else .childBottom

private def tilePoints {n : ℕ} (c : Tile n) (j : Fin 3) : PointQ :=
  (origin (tileBand c), 0) + corners (tileShape c) j

private def fineTile {n : ℕ} : FineCell n → Tile n
  | .inl o => .inl (some o)
  | .inr t => .inr t

private def decode {n : ℕ} : Band n → Shape → Tile n
  | .left, .leftLower => .inl (some (.left false))
  | .left, .leftUpper => .inl (some (.left true))
  | .left, .childTop => .inr true
  | .left, .childBottom => .inr false
  | .column i, .lowerOne => .inl (some (.column i false true))
  | .column i, .lowerTwo => .inl (some (.column i false false))
  | .column i, .upperOne => .inl (some (.column i true true))
  | .column i, .upperTwo => .inl (some (.column i true false))
  | .right, .rightLower => .inl (some (.right false))
  | .right, .rightMiddle => .inl (some .tip)
  | .right, .rightUpper => .inl (some (.right true))
  | _, _ => .inl none

private theorem tile_address {n : ℕ} (t : Tile n) :
    decode (tileBand t) (tileShape t) = t ∧ shapeClass (tileShape t) = bandClass (tileBand t) := by
  rcases t with (⟨⟩ | o) | t
  · exact ⟨rfl,rfl⟩
  · cases o with
    | left top | right top => cases top <;> exact ⟨rfl,rfl⟩
    | column i top f => cases top <;> cases f <;> exact ⟨rfl,rfl⟩
    | tip => exact ⟨rfl,rfl⟩
  · cases t <;> exact ⟨rfl,rfl⟩

private theorem tile_x {n : ℕ} (t : Tile n) (k : Fin 3) :
    (lower (tileBand t) : ℚ) ≤ (tilePoints t k).1 ∧
      (tilePoints t k).1 ≤ (lower (tileBand t) : ℚ) + 1 := by
  have h := shape_x (tileShape t) k
  rw [(tile_address t).2] at h
  rw [band_origin]
  change _ ≤ origin _ + _ ∧ origin _ + _ ≤ _
  constructor <;> linarith only [h.1,h.2]

private theorem separated_bands {n : ℕ} (t u : Tile n) (h : lower (tileBand t) < lower (tileBand u)) :
    Separates (tilePoints t) (tilePoints u) := by
  have step : (lower (tileBand t):ℚ)+1 ≤ (lower (tileBand u):ℚ) := by
    exact_mod_cast (show lower (tileBand t)+1 ≤ lower (tileBand u) by omega)
  refine ⟨1,0, (lower (tileBand u):ℚ), Or.inl one_ne_zero, fun k => ?_, fun k => ?_⟩
  · simpa using (tile_x t k).2.trans step
  · simpa using (tile_x u k).1

private def sepLine : Fin 10 → ℚ × ℚ × ℚ :=
  ![(0,1,0), (0,-1,0), (-1,1,0), (1,-1,0), (-1,1,-1),
    (1,-1,1), (-1/2,1,0), (1/2,-1,0), (1/2,1,0), (-1/2,-1,0)]

private def child (s : Shape) : Bool := s == .childTop || s == .childBottom

private theorem template_lines (s t : Shape) (hs : shapeClass s = shapeClass t) (hne : s ≠ t)
    (hc : (child s = false ∧ child t = false) ∨ (s ≠ .source ∧ t ≠ .source)) :
    ∃ k : Fin 10,
      let (a,b,d) := sepLine k
      (a ≠ 0 ∨ b ≠ 0) ∧ (∀ j, a*(corners s j).1 + b*(corners s j).2 ≤ d) ∧
        (∀ j, -a*(corners t j).1 + -b*(corners t j).2 ≤ -d) := by
  revert s t
  decide +kernel

private theorem translate_separates (p q : Fin 3 → PointQ) (o : ℚ) (h : Separates p q) :
    Separates (fun j => (o,0) + p j) (fun j => (o,0) + q j) := by
  obtain ⟨a,b,d,hn,hp,hq⟩ := h
  refine ⟨a,b,d+a*o,hn,fun j => ?_, fun j => ?_⟩
  · change a*(o+(p j).1) + b*(0+(p j).2) ≤ d + a*o
    linarith only [hp j]
  · change -a*(o+(q j).1) + -b*(0+(q j).2) ≤ -(d+a*o)
    linarith only [hq j]

private theorem tiles_disjoint {n : ℕ} (u v : Tile n) (hne : u ≠ v)
    (hc : (child (tileShape u) = false ∧ child (tileShape v) = false) ∨
      (tileShape u ≠ .source ∧ tileShape v ≠ .source)) :
    Disjoint (interior (carrier (tilePoints u))) (interior (carrier (tilePoints v))) := by
  rcases lt_trichotomy (lower (tileBand u)) (lower (tileBand v)) with l|eq|r
  · exact interior_disjoint_of_separates (separated_bands _ _ l)
  · have hb := lower_injective eq
    have hs : tileShape u ≠ tileShape v := by
      intro same
      exact hne ((tile_address u).1.symm.trans (hb ▸ same ▸ (tile_address v).1))
    have sameClass : shapeClass (tileShape u) = shapeClass (tileShape v) := by
      rw [(tile_address u).2, (tile_address v).2, hb]
    obtain ⟨k,h⟩ := template_lines _ _ sameClass hs hc
    have sep : Separates (corners (tileShape u)) (corners (tileShape v)) :=
      ⟨(sepLine k).1,(sepLine k).2.1,(sepLine k).2.2,h⟩
    apply interior_disjoint_of_separates
    unfold tilePoints
    rw [hb]
    exact translate_separates _ _ _ sep
  · exact (interior_disjoint_of_separates (separated_bands _ _ r)).symm

private theorem ordinary_member {n : ℕ} (c : Ordinary n) : child (shape c) = false ∧ shape c ≠ .source := by
  cases c with
  | left b | right b => cases b <;> simp [shape, child]
  | column i b f => cases b <;> cases f <;> simp [shape, child]
  | tip => simp [shape, child]

private theorem ordinary_origin {n : ℕ} (c : Ordinary n) : origin (ordinaryBand c) = offset c := by cases c <;> rfl

private theorem coarse_points {n : ℕ} (c : Cell n) :
    (fun k => point (coarseVertices c k)) = tilePoints (.inl c) := by
  funext k
  rw [coarse_corners]
  cases c with
  | none => rfl
  | some o => simp [tilePoints, tileBand, tileShape, ordinary_origin]

private theorem fine_points {n : ℕ} (c : FineCell n) :
    (fun k => point (fineVertices c k)) = tilePoints (fineTile c) := by
  funext k
  rw [fine_corners]
  cases c with
  | inl o => simp [tilePoints, tileBand, tileShape, fineTile, ordinary_origin, coarseShape, fineShape]
  | inr t => cases t <;> rfl

theorem coarse_interiors_disjoint {n : ℕ} (c d : Cell n) (hne : c ≠ d) :
    Disjoint (interior (carrier (fun k => point (coarseVertices c k))))
      (interior (carrier (fun k => point (coarseVertices d k)))) := by
  rw [coarse_points, coarse_points]
  apply tiles_disjoint _ _ (fun h => hne (Sum.inl.inj h))
  have one (f : Cell n) : child (tileShape (.inl f)) = false := by
    cases f with
    | none => rfl
    | some o => exact (ordinary_member o).1
  exact Or.inl ⟨one c, one d⟩

theorem fine_interiors_disjoint {n : ℕ} (c d : FineCell n) (hne : c ≠ d) :
    Disjoint (interior (carrier (fun k => point (fineVertices c k))))
      (interior (carrier (fun k => point (fineVertices d k)))) := by
  rw [fine_points, fine_points]
  have inj : Function.Injective (fineTile (n := n)) := by
    rintro (o|t) (v|b) h <;> simp_all [fineTile]
  apply tiles_disjoint _ _ (fun h => hne (inj h))
  have one (f : FineCell n) : tileShape (fineTile f) ≠ .source := by
    cases f with
    | inl o => exact (ordinary_member o).2
    | inr t => cases t <;> simp [fineTile, tileShape]
  exact Or.inr ⟨one c, one d⟩

end Max.RemeshingWhitneyWriteHaloStrip

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.coarse_interiors_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.coarse_interiors_disjoint

/-- info: 'Max.RemeshingWhitneyWriteHaloStrip.fine_interiors_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyWriteHaloStrip.fine_interiors_disjoint
