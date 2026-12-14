import Max.Fracture.CollectiveFractureRetainGeometry
import Mathlib.Analysis.Convex.Deriv

/-! # Contact and bridge certificates for exact fracture retention

A certificate refers to the complete lifted source. Each affine bridge is below
that source over its entire closed interval and touches it at both ends. The
cover and convexity give the greatest convex minorant. Comparing affine tilts
also transfers both the lower bound and the minimizing witness of `RetainedAt`.
-/

namespace Max.CollectiveFracture.RetainHull

open Set RetainGeometry
open scoped Topology

set_option autoImplicit false

/-- Nonnegative curvatures and matching values and first derivatives at each cut. -/
def ConvexJoints : Quadratic → List (ℝ × Quadratic) → Prop
  | p, [] => 0 ≤ p.a
  | p, (t,q) :: rest =>
    0 ≤ p.a ∧ p.val t = q.val t ∧ p.slope t = q.slope t ∧ ConvexJoints q rest

private noncomputable def active (p : Quadratic) : List (ℝ × Quadratic) → ℝ → Quadratic
  | [], _ => p
  | (t,q) :: rest, x => if x < t then p else active q rest x

private theorem splice_eq_active (p : Quadratic) (cuts : List (ℝ × Quadratic)) (x : ℝ) :
    splice p cuts x = (active p cuts x).val x := by
  induction cuts generalizing p with
  | nil => rfl
  | cons cut rest ih =>
    rcases cut with ⟨t,q⟩
    by_cases hx : x < t <;> simp [splice,active,hx,ih]

private theorem active_before (p : Quadratic) (cs : List (ℝ × Quadratic)) (x : ℝ)
    (before : ∀ t ∈ cs.map Prod.fst, x < t) : active p cs x = p := by
  cases cs with
  | nil => rfl
  | cons cut cs =>
    rcases cut with ⟨t,q⟩
    simp [active,before t (by simp)]

private theorem slope_mono (p : Quadratic) (pos : 0 ≤ p.a) : Monotone p.slope := by
  intro x y xy
  dsimp [Quadratic.slope]
  nlinarith only [mul_nonneg pos (sub_nonneg.mpr xy)]

private theorem splice_slope (p : Quadratic) (cuts : List (ℝ × Quadratic))
    (sorted : (cuts.map Prod.fst).Pairwise (· < ·)) (joints : ConvexJoints p cuts) :
    (∀ x, HasDerivAt (splice p cuts) ((active p cuts x).slope x) x) ∧
      Monotone (fun x => (active p cuts x).slope x) := by
  induction cuts generalizing p with
  | nil => exact ⟨p.hasDerivAt_val,slope_mono p joints⟩
  | cons cut rest ih =>
    obtain ⟨t,q⟩ := cut
    change (t :: rest.map Prod.fst).Pairwise (· < ·) at sorted
    obtain ⟨before,tailSorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨pos,value,slope,tailJoints⟩ := joints
    obtain ⟨dh,mh⟩ := ih q tailSorted tailJoints
    have atCut := active_before q rest t before
    have equal : splice q rest t = p.val t := by rw [splice_eq_active,atCut,value]
    constructor
    · intro x
      rcases lt_trichotomy x t with lt | rfl | gt
      · rw [active,if_pos lt]
        apply (p.hasDerivAt_val x).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds lt] with y hy
        simp [splice,show y < t from hy]
      · rw [active,if_neg (lt_irrefl x),atCut]
        have atX : splice p ((x,q)::rest) x = p.val x := by simp [splice,equal]
        have ld : HasDerivWithinAt (splice p ((x,q)::rest)) (q.slope x) (Iic x) x := by
          rw [← slope]
          apply (p.hasDerivAt_val x).hasDerivWithinAt.congr _ atX
          intro y hy
          change y ≤ x at hy
          rcases lt_or_eq_of_le hy with hy | rfl
          · simp [splice,hy]
          · exact atX
        have rd : HasDerivWithinAt (splice p ((x,q)::rest)) (q.slope x) (Ici x) x := by
          have h := dh x
          rw [atCut] at h
          apply h.hasDerivWithinAt.congr
          · intro y hy
            change x ≤ y at hy
            simp [splice,not_lt.mpr hy]
          · simp [splice]
        simpa using ld.union rd
      · rw [active,if_neg gt.not_gt]
        apply (dh x).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds gt] with y hy
        simp [splice,not_lt.mpr (show t ≤ y from le_of_lt hy)]
    · intro x y xy
      by_cases yl : y < t
      · simp only [active,if_pos yl,if_pos (xy.trans_lt yl)]
        exact slope_mono p pos xy
      change (active p ((t,q)::rest) x).slope x ≤ (active p ((t,q)::rest) y).slope y
      simp only [active,if_neg yl]
      by_cases xl : x < t
      · rw [if_pos xl]
        calc
          _ ≤ p.slope t := slope_mono p pos xl.le
          _ = (active q rest t).slope t := by rw [atCut,slope]
          _ ≤ _ := mh (not_lt.mp yl)
      · rw [if_neg xl]
        exact mh xy

/-- A finite splice of convex quadratic and affine pieces is globally convex when
its local values and slopes agree at the ordered cuts. -/
theorem convex_splice (p : Quadratic) (cuts : List (ℝ × Quadratic))
    (sorted : (cuts.map Prod.fst).Pairwise (· < ·)) (joints : ConvexJoints p cuts) :
    ConvexOn ℝ univ (splice p cuts) := by
  obtain ⟨dh,mh⟩ := splice_slope p cuts sorted joints
  apply Monotone.convexOn_univ_of_deriv (fun x => (dh x).differentiableAt)
  intro x y xy
  rw [(dh x).deriv,(dh y).deriv]
  exact mh xy

/-- One nondegenerate affine bridge, including its complete source overlap. -/
structure Bridge (h g : ℝ → ℝ) where
  left : ℝ
  right : ℝ
  slope : ℝ
  intercept : ℝ
  ordered : left < right
  affine : ∀ y ∈ Icc left right, g y = slope * y + intercept
  left_contact : h left = slope * left + intercept
  right_contact : h right = slope * right + intercept
  below : ∀ y ∈ Icc left right, slope * y + intercept ≤ h y

/-- Every real point, including both tails, belongs to a source contact or a bridge interior. -/
structure Certificate (h g : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ univ g
  cover : ∀ y, g y = h y ∨ ∃ b : Bridge h g, y ∈ Ioo b.left b.right


/-- Contact cells occupy the ordered gaps between the listed bridges. `none` denotes
the left tail. At exhaustion the contact cell continues through the whole right tail. -/
def ContactGaps {h g : ℝ → ℝ} : Option ℝ → List (Bridge h g) → Prop
  | lo, [] => ∀ y, (∀ l ∈ lo, l ≤ y) → g y = h y
  | lo, b :: bs => (∀ l ∈ lo, l ≤ b.left) ∧
      (∀ y, (∀ l ∈ lo, l ≤ y) → y ≤ b.left → g y = h y) ∧
      ContactGaps (some b.right) bs

private theorem gaps_cover {h g : ℝ → ℝ} (bs : List (Bridge h g)) (lo : Option ℝ)
    (gaps : ContactGaps lo bs) (y : ℝ) (lower : ∀ l ∈ lo, l ≤ y) :
    g y = h y ∨ ∃ b ∈ bs, y ∈ Ioo b.left b.right := by
  induction bs generalizing lo with
  | nil => exact Or.inl (gaps y lower)
  | cons b bs ih =>
    obtain ⟨_,arc,tail⟩ := gaps
    by_cases first : y ≤ b.left
    · exact Or.inl (arc y lower first)
    by_cases last : y < b.right
    · exact Or.inr ⟨b,List.mem_cons_self,lt_of_not_ge first,last⟩
    rcases ih (some b.right) tail (by simpa using not_lt.mp last) with equal | ⟨d,hd,hy⟩
    · exact Or.inl equal
    · exact Or.inr ⟨d,List.mem_cons_of_mem _ hd,hy⟩

/-- A finite ordered list with contact on both tails supplies the whole-line certificate. -/
theorem Certificate.ofBridges {h g : ℝ → ℝ} (bs : List (Bridge h g))
    (cv : ConvexOn ℝ univ g) (gaps : ContactGaps none bs) : Certificate h g := by
  refine ⟨cv,fun y => ?_⟩
  rcases gaps_cover bs none gaps y (by simp) with equal | ⟨b,_,hy⟩
  · exact Or.inl equal
  · exact Or.inr ⟨b,hy⟩

/-- Ordered joint checks and the contact gaps of the same spliced candidate give a
complete certificate for that candidate. -/
theorem Certificate.ofSplice {h : ℝ → ℝ} (p : Quadratic) (cuts : List (ℝ × Quadratic))
    (sorted : (cuts.map Prod.fst).Pairwise (· < ·)) (joints : ConvexJoints p cuts)
    (bridges : List (Bridge h (splice p cuts))) (gaps : ContactGaps none bridges) :
    Certificate h (splice p cuts) :=
  Certificate.ofBridges bridges (convex_splice p cuts sorted joints) gaps

theorem Certificate.minorant {h g : ℝ → ℝ} (c : Certificate h g) : g ≤ h := by
  intro y
  rcases c.cover y with equal | ⟨b, hy⟩
  · exact equal.le
  · exact (b.affine y ⟨hy.1.le,hy.2.le⟩).le.trans (b.below y ⟨hy.1.le,hy.2.le⟩)

/-- The chord of two actual source contacts dominates every convex minorant. -/
theorem Certificate.greatest {h g : ℝ → ℝ} (c : Certificate h g) :
    IsGreatest {u : ℝ → ℝ | ConvexOn ℝ univ u ∧ u ≤ h} g := by
  refine ⟨⟨c.convex,c.minorant⟩, ?_⟩
  intro u hu y
  rcases c.cover y with equal | ⟨b, hy⟩
  · exact (hu.2 y).trans_eq equal.symm
  · let t := (y - b.left) / (b.right - b.left)
    have pos := sub_pos.mpr b.ordered
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1.le) pos.le
    have h1 : t ≤ 1 := (div_le_one pos).mpr (by linarith [hy.2])
    have py : (1 - t) * b.left + t * b.right = y := by
      dsimp [t]
      field_simp [pos.ne']
      ring
    have cv := hu.1.2 (mem_univ b.left) (mem_univ b.right) (sub_nonneg.mpr h1) ht (by ring)
    simp only [smul_eq_mul,py] at cv
    calc
      u y ≤ (1-t) * u b.left + t * u b.right := cv
      _ ≤ (1-t) * h b.left + t * h b.right := add_le_add
        (mul_le_mul_of_nonneg_left (hu.2 _) (sub_nonneg.mpr h1)) (mul_le_mul_of_nonneg_left (hu.2 _) ht)
      _ = g y := by
        rw [b.left_contact, b.right_contact, b.affine y ⟨hy.1.le,hy.2.le⟩]
        linear_combination b.slope * py

/-- Some actual source contact has at most the proposed hull value after any affine tilt. -/
theorem Certificate.contact_le_tilt {h g : ℝ → ℝ} (c : Certificate h g) (s y : ℝ) :
    ∃ z, g z = h z ∧ h z - s*z ≤ g y - s*y := by
  rcases c.cover y with equal | ⟨b,hy⟩
  · exact ⟨y,equal,by rw [equal]⟩
  · have al := b.affine b.left ⟨le_rfl,b.ordered.le⟩
    have ar := b.affine b.right ⟨b.ordered.le,le_rfl⟩
    rw [b.affine y ⟨hy.1.le,hy.2.le⟩]
    rcases le_total s b.slope with hs | hs
    · refine ⟨b.left, al.trans b.left_contact.symm, ?_⟩
      rw [b.left_contact]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hy.1.le)]
    · refine ⟨b.right, ar.trans b.right_contact.symm, ?_⟩
      rw [b.right_contact]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hy.2.le)]

/-- Adding the spring's child-coordinate quadratic exposes a linear parent tilt. -/
noncomputable def lift (f : ℝ → ℝ) (k y : ℝ) : ℝ := f y + k*y^2/2

noncomputable def unlift (g : ℝ → ℝ) (k y : ℝ) : ℝ := g y - k*y^2/2

private theorem objective_lift (f : ℝ → ℝ) (k x y : ℝ) :
    objective f k x y = k*x^2/2 + (lift f k y - (k*x)*y) := by unfold objective lift; ring

private theorem objective_unlift (g : ℝ → ℝ) (k x y : ℝ) :
    objective (unlift g k) k x y = k*x^2/2 + (g y - (k*x)*y) := by unfold objective unlift; ring

/-- Every parent has exactly the same attained retained values on the source and
its certified hull after removing the lifting quadratic. -/
theorem Certificate.retainedAt_iff {f g : ℝ → ℝ} {k : ℝ} (c : Certificate (lift f k) g)
    (x v : ℝ) : RetainedAt f k x v ↔ RetainedAt (unlift g k) k x v := by
  have lower (y : ℝ) : objective (unlift g k) k x y ≤ objective f k x y := by
    rw [objective_unlift, objective_lift]
    linarith [c.minorant y]
  have contact (y : ℝ) : ∃ z, objective f k x z ≤ objective (unlift g k) k x y := by
    obtain ⟨z,_,hz⟩ := c.contact_le_tilt (k*x) y
    exact ⟨z,by rw [objective_unlift,objective_lift]; linarith⟩
  constructor
  · rintro ⟨lb,y,hy⟩
    have all (t : ℝ) : v ≤ objective (unlift g k) k x t := by
      obtain ⟨z,hz⟩ := contact t
      exact (lb z).trans hz
    exact ⟨all,y,le_antisymm ((lower y).trans_eq hy) (all y)⟩
  · rintro ⟨lb,y,hy⟩
    have all (t : ℝ) : v ≤ objective f k x t := (lb t).trans (lower t)
    obtain ⟨z,hz⟩ := contact y
    exact ⟨all,z,le_antisymm (hz.trans_eq hy) (all z)⟩

/-- Extending an affine hull segment gives a global supporting line by convexity. -/
theorem Bridge.support {h g : ℝ → ℝ} (b : Bridge h g) (cv : ConvexOn ℝ univ g) (y : ℝ) :
    b.slope*y + b.intercept ≤ g y := by
  have l := b.affine b.left ⟨le_rfl,b.ordered.le⟩
  have r := b.affine b.right ⟨b.ordered.le,le_rfl⟩
  have slope : (g b.right - g b.left)/(b.right-b.left) = b.slope := by
    rw [r,l,div_eq_iff (sub_ne_zero.mpr b.ordered.ne')]
    ring
  by_cases lo : y < b.left
  · have key := cv.slope_mono_adjacent (mem_univ y) (mem_univ b.right) lo b.ordered
    rw [slope, div_le_iff₀ (sub_pos.mpr lo), l] at key
    linarith
  by_cases hi : b.right < y
  · have key := cv.slope_mono_adjacent (mem_univ b.left) (mem_univ y) b.ordered hi
    rw [slope, le_div_iff₀ (sub_pos.mpr hi), r] at key
    linarith
  exact (b.affine y ⟨not_lt.mp lo,not_lt.mp hi⟩).ge

/-- A checked affine lower bound meeting the lifted source yields an attained retained value. -/
theorem retainedAt_of_support {f : ℝ → ℝ} {k x t z : ℝ}
    (below : ∀ y, (k*x)*y + t ≤ lift f k y)
    (contact : lift f k z = (k*x)*z + t) : RetainedAt f k x (k*x^2/2 + t) := by
  refine ⟨fun y => ?_,z,?_⟩
  · rw [objective_lift]
    linarith [below y]
  · rw [objective_lift,contact]
    ring


/-- A hull contact whose derivative equals the registered query slope is a physical
minimizer, including a contact on either unbounded tail. -/
theorem Certificate.retained_at_tangent {f g : ℝ → ℝ} {k x z : ℝ}
    (c : Certificate (lift f k) g) (contact : g z = lift f k z)
    (derivative : HasDerivAt g (k*x) z) : RetainedAt f k x (objective f k x z) := by
  let t := g z - (k*x)*z
  have supports (y : ℝ) : (k*x)*y+t ≤ g y := by
    rcases lt_trichotomy y z with lt | rfl | gt
    · have sec := c.convex.slope_le_of_hasDerivAt (mem_univ y) (mem_univ z) lt derivative
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr lt)] at sec
      dsimp [t]
      linarith
    · dsimp [t]; linarith
    · have sec := c.convex.le_slope_of_hasDerivAt (mem_univ z) (mem_univ y) gt derivative
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr gt)] at sec
      dsimp [t]
      linarith
  rw [objective_lift,← contact]
  exact retainedAt_of_support (fun y => (supports y).trans (c.minorant y))
    (z := z) (by rw [← contact]; ring)

/-- At the bridge slope both named endpoints attain the same original spring minimum. -/
theorem Bridge.retained_tie {f g : ℝ → ℝ} {k x : ℝ} (c : Certificate (lift f k) g)
    (b : Bridge (lift f k) g) (query : k*x = b.slope) :
    RetainedAt f k x (k*x^2/2 + b.intercept) ∧
      objective f k x b.left = k*x^2/2 + b.intercept ∧
      objective f k x b.right = k*x^2/2 + b.intercept := by
  have all (y : ℝ) : (k*x)*y+b.intercept ≤ lift f k y :=
    query ▸ (b.support c.convex y).trans (c.minorant y)
  refine ⟨retainedAt_of_support all (query ▸ b.left_contact), ?_, ?_⟩
  · rw [objective_lift,b.left_contact,query]
    ring
  · rw [objective_lift,b.right_contact,query]
    ring

/-- The hull certificate agrees with the existing complete-branch retain semantics. -/
theorem envelope_retained (env : Envelope) (k : ℚ) (hk : 0 < k) (g : ℝ → ℝ)
    (c : Certificate (lift (fun y : ℝ => env.eval y) k) g) (x : ℝ) :
    RetainedAt (unlift g k) k x ((env.retain k hk).eval x) :=
  (c.retainedAt_iff x _).mp (env.retain_geometry k hk x)


/-- The minimizing point of the tilted quadratic on one closed source overlap. -/
noncomputable def clampedVertex (q : Quadratic) (s l r : ℝ) : ℝ :=
  max l (min r ((s-q.b)/(2*q.a)))

/-- On a bounded source overlap, testing one clamped stationary point is equivalent
to verifying a bridge against the entire strictly convex quadratic. -/
theorem bridge_clearance_iff (q : Quadratic) (s t l r : ℝ) (pos : 0 < q.a) (lr : l ≤ r) :
    (∀ y ∈ Icc l r, s*y+t ≤ q.val y) ↔
      s * clampedVertex q s l r + t ≤ q.val (clampedVertex q s l r) := by
  dsimp only [clampedVertex]
  let v := (s-q.b)/(2*q.a)
  let z := max l (min r v)
  change (∀ y ∈ Icc l r, s*y+t ≤ q.val y) ↔ s*z+t ≤ q.val z
  have hz : z ∈ Icc l r := ⟨le_max_left _ _,max_le lr (min_le_left _ _)⟩
  have hv : 2*q.a*v = s-q.b := by dsimp [v]; field_simp [pos.ne']
  have form (y : ℝ) : q.val y - (s*y+t) =
      q.a*(y-v)^2 + (q.val v - (s*v+t)) := by
    unfold Quadratic.val
    linear_combination (y-v)*hv
  refine ⟨fun all => all z hz, fun check y hy => ?_⟩
  have dist : (z-v)^2 ≤ (y-v)^2 := by
    rcases le_total v l with left | left
    · have eq : z = l := max_eq_left ((min_le_right _ _).trans left)
      rw [eq]
      exact pow_le_pow_left₀ (sub_nonneg.mpr left) (sub_le_sub_right hy.1 v) 2
    · rcases le_total r v with right | right
      · have eq : z = r := by simp [z,min_eq_left right,max_eq_right lr]
        rw [eq,← neg_sq (r-v),← neg_sq (y-v),neg_sub,neg_sub]
        exact pow_le_pow_left₀ (sub_nonneg.mpr right) (sub_le_sub_left hy.2 v) 2
      · have eq : z = v := by simp [z,min_eq_right right,max_eq_right left]
        simpa [eq] using sq_nonneg (y-v)
  linarith [form y,form z,mul_le_mul_of_nonneg_left dist pos.le]


/-- Each record names the next overlap endpoint and the quadratic of the verified
source on that interval. The cursor must finish at the prescribed bridge endpoint. -/
def OverlapChecks (h : ℝ → ℝ) (s t finish : ℝ) : ℝ → List (ℝ × Quadratic) → Prop
  | lo, [] => lo = finish
  | lo, (r,q) :: rest => lo ≤ r ∧ 0 < q.a ∧
      (∀ y ∈ Icc lo r, h y = q.val y) ∧
      s * clampedVertex q s lo r + t ≤ q.val (clampedVertex q s lo r) ∧
      OverlapChecks h s t finish r rest

/-- The common-tangent contact at the right endpoint closes the empty terminal
interval. Every earlier point is audited against its entire actual source cell. -/
theorem overlaps_below {h : ℝ → ℝ} {s t finish lo : ℝ} (rows : List (ℝ × Quadratic))
    (checks : OverlapChecks h s t finish lo rows) (endpoint : s*finish+t ≤ h finish)
    {y : ℝ} (hy : y ∈ Icc lo finish) : s*y+t ≤ h y := by
  induction rows generalizing lo with
  | nil =>
    have e : lo = finish := checks
    have eq : y = finish := le_antisymm hy.2 (e ▸ hy.1)
    exact eq ▸ endpoint
  | cons row rest ih =>
    rcases row with ⟨r,q⟩
    obtain ⟨lr,ha,source,clearance,tail⟩ := checks
    by_cases here : y ≤ r
    · rw [source y ⟨hy.1,here⟩]
      exact (bridge_clearance_iff q s t lo r ha lr).mpr clearance y ⟨hy.1,here⟩
    · exact ih tail ⟨(not_le.mp here).le,hy.2⟩

/-- The ordered source-overlap audit supplies the bridge's required global dominance
on its interval. The affine candidate and endpoint contacts bind the same bridge. -/
def Bridge.ofOverlaps {h g : ℝ → ℝ} (l r s t : ℝ) (ordered : l < r)
    (affine : ∀ y ∈ Icc l r, g y = s*y+t)
    (left : h l = s*l+t) (right : h r = s*r+t) (rows : List (ℝ × Quadratic))
    (checks : OverlapChecks h s t r l rows) : Bridge h g :=
  ⟨l,r,s,t,ordered,affine,left,right,fun _ hy => overlaps_below rows checks right.ge hy⟩

namespace Controls

/-- A convex minorant can touch both entire tails and still be too low on the
intervening interval when that interval is not an affine bridge. -/
theorem tail_contacts_insufficient :
    let g : ℝ → ℝ := abs
    let h : ℝ → ℝ := fun y => max 1 |y|
    ConvexOn ℝ univ g ∧ g ≤ h ∧ (∀ y, 1 ≤ |y| → g y = h y) ∧
      ¬ IsGreatest {u : ℝ → ℝ | ConvexOn ℝ univ u ∧ u ≤ h} g ∧
      RetainedAt (unlift g 1) 1 0 0 ∧ RetainedAt (unlift h 1) 1 0 1 := by
  dsimp only
  have ag : ConvexOn ℝ univ (abs : ℝ → ℝ) := by
    refine ⟨convex_univ,fun x _ y _ a b ha hb _ => ?_⟩
    change |a*x+b*y| ≤ a*|x|+b*|y|
    simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  have ah : ConvexOn ℝ univ (fun y : ℝ => max 1 |y|) := (convexOn_const 1 convex_univ).sup ag
  refine ⟨ag,fun y => le_max_right _ _,fun y hy => (max_eq_right hy).symm,?_,?_,?_⟩
  · intro best
    have h := best.2 (show (fun y : ℝ => max 1 |y|) ∈
      {u : ℝ → ℝ | ConvexOn ℝ univ u ∧ u ≤ fun y => max 1 |y|} from ⟨ah,le_rfl⟩) 0
    norm_num at h
  · exact ⟨fun y => by simp [objective_unlift],0,by norm_num [objective_unlift]⟩
  · exact ⟨fun y => by simp [objective_unlift],
      0,by norm_num [objective_unlift]⟩

private def outer : Envelope :=
  (Envelope.singleton (.quadratic 1 (-2) 0 (by decide +kernel))).union
    (Envelope.singleton (.quadratic 1 2 0 (by decide +kernel)))

private def threeWells : Envelope :=
  outer.union (Envelope.singleton (.quadratic 7 0 0 (by decide +kernel)))

private theorem well_form (y : ℝ) :
    lift (fun z : ℝ => threeWells.eval z) 1 y =
      min (min ((y+1)^2+1) ((y-1)^2+1)) (4*y^2) := by
  simp only [lift,threeWells,outer,Envelope.eval_union,Envelope.eval_singleton,Response.eval_quadratic]
  push_cast
  simp only [← min_add_add_right]
  congr 2 <;> ring

/-- The two visible lifted contact arcs have horizontal tangents at -1 and 1.
An omitted rational third well strictly lowers the original envelope at zero. -/
theorem skipped_well_changes_retain :
    (∀ y ≤ -(3/4 : ℝ), lift (fun z : ℝ => threeWells.eval z) 1 y = (y+1)^2+1) ∧
    (∀ y ≥ (3/4 : ℝ), lift (fun z : ℝ => threeWells.eval z) 1 y = (y-1)^2+1) ∧
    HasDerivAt (fun y : ℝ => (y+1)^2+1) 0 (-1) ∧
    HasDerivAt (fun y : ℝ => (y-1)^2+1) 0 1 ∧
    lift (fun z : ℝ => threeWells.eval z) 1 0 = 0 ∧
    (outer.retain 1 (by decide +kernel)).eval (0 : ℝ) = 1 ∧
    (threeWells.retain 1 (by decide +kernel)).eval (0 : ℝ) = 0 := by
  refine ⟨?_,?_,?_,?_,by norm_num [well_form],?_,?_⟩
  · intro y hy
    rw [well_form,min_eq_left (by nlinarith : (y+1)^2+1 ≤ (y-1)^2+1),
      min_eq_left (by nlinarith [sq_nonneg (y+1)] : (y+1)^2+1 ≤ 4*y^2)]
  · intro y hy
    rw [well_form,min_eq_right (by nlinarith : (y-1)^2+1 ≤ (y+1)^2+1),
      min_eq_left (by nlinarith [sq_nonneg (y-1)] : (y-1)^2+1 ≤ 4*y^2)]
  · simpa using ((((hasDerivAt_id (-1:ℝ)).add_const 1).pow 2).add_const 1)
  · simpa using ((((hasDerivAt_id (1:ℝ)).sub_const 1).pow 2).add_const 1)
  · rw [outer,Envelope.eval_retain_union]
    change min ((Response.quadratic 1 (-2) 0 (by decide +kernel)).retain 1 (by decide +kernel) |>.eval (0:ℝ))
      ((Response.quadratic 1 2 0 (by decide +kernel)).retain 1 (by decide +kernel) |>.eval (0:ℝ)) = 1
    norm_num [Response.retain]
  · rw [threeWells,Envelope.eval_retain_union,outer,Envelope.eval_retain_union]
    change min (min ((Response.quadratic 1 (-2) 0 (by decide +kernel)).retain 1 (by decide +kernel) |>.eval (0:ℝ))
      ((Response.quadratic 1 2 0 (by decide +kernel)).retain 1 (by decide +kernel) |>.eval (0:ℝ)))
      ((Response.quadratic 7 0 0 (by decide +kernel)).retain 1 (by decide +kernel) |>.eval (0:ℝ)) = 0
    norm_num [Response.retain]

/-- Equality on an entire prescribed bounded window misses a rational well beyond its
right boundary, with an exact unit error at its center for the same positive spring. -/
theorem bounded_window_misses_well (R : ℝ) :
    ∃ m : ℕ, R < (m:ℝ) ∧
      (∀ y ≤ R, min 1 ((y-(m:ℝ))^2) = 1) ∧
      RetainedAt (fun y : ℝ => min 1 ((y-(m:ℝ))^2)) 1 m 0 ∧
      RetainedAt (fun _ : ℝ => 1) 1 m 1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (R+1)
  refine ⟨m,by linarith,?_,?_,?_⟩
  · intro y hy
    apply min_eq_left
    have h : 1 ≤ (m:ℝ)-y := by linarith
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
    nlinarith only [sq]
  · refine ⟨fun y => ?_,m,by norm_num [objective]⟩
    unfold objective
    exact add_nonneg (le_min (by norm_num) (sq_nonneg _)) (by positivity)
  · exact ⟨fun y => by dsimp [objective]; nlinarith [sq_nonneg ((m:ℝ)-y)],
      m,by norm_num [objective]⟩

end Controls

end Max.CollectiveFracture.RetainHull

/-- info: 'Max.CollectiveFracture.RetainHull.convex_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.convex_splice

/-- info: 'Max.CollectiveFracture.RetainHull.Certificate.ofBridges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Certificate.ofBridges

/-- info: 'Max.CollectiveFracture.RetainHull.Certificate.greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Certificate.greatest

/-- info: 'Max.CollectiveFracture.RetainHull.Certificate.retainedAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Certificate.retainedAt_iff

/-- info: 'Max.CollectiveFracture.RetainHull.Certificate.retained_at_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Certificate.retained_at_tangent

/-- info: 'Max.CollectiveFracture.RetainHull.Bridge.retained_tie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Bridge.retained_tie

/-- info: 'Max.CollectiveFracture.RetainHull.envelope_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.envelope_retained

/-- info: 'Max.CollectiveFracture.RetainHull.bridge_clearance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.bridge_clearance_iff

/-- info: 'Max.CollectiveFracture.RetainHull.overlaps_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.overlaps_below

/-- info: 'Max.CollectiveFracture.RetainHull.Controls.tail_contacts_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Controls.tail_contacts_insufficient

/-- info: 'Max.CollectiveFracture.RetainHull.Controls.skipped_well_changes_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Controls.skipped_well_changes_retain

/-- info: 'Max.CollectiveFracture.RetainHull.Controls.bounded_window_misses_well' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Controls.bounded_window_misses_well

/-- info: 'Max.CollectiveFracture.RetainHull.Certificate.ofSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Certificate.ofSplice

/-- info: 'Max.CollectiveFracture.RetainHull.Bridge.ofOverlaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.RetainHull.Bridge.ofOverlaps
