import Navier.HangingFaceFluxSource.RT0Repair.Link

/-! Physical amount transfers on the periodic RT₀ patch and threshold observations of a
unit-time slab. A face word is an amount flux per unit edge length and unit time. -/

namespace Navier.HangingFaceFluxSource.RT0Episode

open NavierRt0RepairSource
open Navier.HangingFaceFlux
open Navier.HangingFaceFlux.RepairContract
open Navier.HangingFaceFlux.RepairContract.RectangularSweep
open RT0Repair (AdmitsWords netWord decodePatch decodeFaces decodeWord wordScale)

/-- Opposite exterior faces have equal positive-coordinate normals, segment by segment. -/
structure PeriodicData (d : leaf.Rt0PatchData) : Prop where
  lowerEast : d.lower_right_east.val = d.coarse_west.val
  upperEast : d.upper_right_east.val = d.coarse_west.val
  coarseVertical : d.coarse_north.val = d.coarse_south.val
  leftVertical : d.upper_left_north.val = d.lower_left_south.val
  rightVertical : d.upper_right_north.val = d.lower_right_south.val

/-- Each fine face has half the length of a coarse face. In amount words the edge
weights are respectively two and four. The six interior pairs and periodic exterior
pairs cancel, including both pieces of the coarse east face. -/
theorem periodic_amount_rates_sum {d : leaf.Rt0PatchData} {p : leaf.Rt0Patch}
    (h : AdmitsWords d p) (per : PeriodicData d) :
    -4 * netWord p.coarse + -2 * netWord p.lower_left + -2 * netWord p.lower_right +
      -2 * netWord p.upper_right + -2 * netWord p.upper_left = 0 := by
  obtain ⟨_, _, _, _, _, hw, hs, hn, he₀, he₁, hs₀, hs₁, hn₀, hn₁,
    hh₀, hh₁, hx₀, hx₁, hy₀, hy₁⟩ := h
  obtain ⟨px₀, px₁, py, py₀, py₁⟩ := per
  unfold netWord
  omega

/-- Inherited east-parent normals on the left interface and the six outer child
segments. Each side of the old parent had one constant RT₀ normal. -/
structure EastBoundary (east : leaf.Rt0Faces) (d : leaf.Rt0PatchData)
    (p : leaf.Rt0Patch) : Prop where
  west : p.coarse.east.val = east.west.val
  lowerEast : d.lower_right_east.val = east.east.val
  upperEast : d.upper_right_east.val = east.east.val
  leftSouth : d.lower_left_south.val = east.south.val
  rightSouth : d.lower_right_south.val = east.south.val
  leftNorth : d.upper_left_north.val = east.north.val
  rightNorth : d.upper_right_north.val = east.north.val

/-- The old east cell and the union of its four repaired children have exactly the
same integrated amount rate even when their individual source values differ. -/
theorem fine_rates_sum_parent {d : leaf.Rt0PatchData} {p : leaf.Rt0Patch}
    {east : leaf.Rt0Faces} (h : AdmitsWords d p) (boundary : EastBoundary east d p) :
    -2 * netWord p.lower_left + -2 * netWord p.lower_right +
      -2 * netWord p.upper_right + -2 * netWord p.upper_left = -4 * netWord east := by
  obtain ⟨_, _, _, _, _, _, _, _, he₀, he₁, hs₀, hs₁, hn₀, hn₁,
    hh₀, hh₁, hx₀, hx₁, hy₀, hy₁⟩ := h
  obtain ⟨hw, pe₀, pe₁, ps₀, ps₁, pn₀, pn₁⟩ := boundary
  unfold netWord
  omega

/-- All four child amounts have the same density as their parent. Their combined area
is one and the west cell and stock retain their original amounts. -/
theorem uniform_split_inventory (west east child stock : ℤ) (split : east = 4 * child) :
    west + child + child + child + child + stock = west + east + stock := by omega

/-- Transferring stock into the lower-left child preserves the entire inventory. -/
theorem release_inventory (west ll lr ur ul stock : ℤ) :
    west + (ll + stock) + lr + ur + ul + 0 = west + ll + lr + ur + ul + stock := by ring

noncomputable section

/-- The physical amount represented by a signed difference of stored amount words. -/
def decodedAmount (a : ℤ) : ℝ := (a : ℝ) / (4 * wordScale)

/-- Dividing the child amount by its area gives the old uniform density exactly. -/
theorem uniform_split_density {east child : ℤ} (split : east = 4 * child) (i j : Fin 2) :
    decodedAmount child / (RT0Schedule.fineSquare i j).side ^ 2 = decodedAmount east := by
  rw [split]
  norm_num [decodedAmount, RT0Schedule.fineSquare]
  ring

def fineFaces (p : leaf.Rt0Patch) (i j : Fin 2) : leaf.Rt0Faces :=
  if i = 0 then if j = 0 then p.lower_left else p.upper_left
  else if j = 0 then p.lower_right else p.upper_right

private theorem child_faces (p : leaf.Rt0Patch) (i j : Fin 2) :
    (decodePatch p).child i j = decodeFaces (fineFaces p i j) := by
  unfold RT0Schedule.Solution.child decodePatch fineFaces
  split <;> split <;> rfl

private theorem decoded_net (f : leaf.Rt0Faces) :
    (decodeFaces f).net = (netWord f : ℝ) / wordScale := by
  unfold OldOptimum.Faces.net decodeFaces decodeWord netWord
  push_cast
  ring

/-- The unit-time coarse update is minus cell area times the pointwise divergence of
the held physical amount flux. Its divergence is constant over the cell. -/
theorem coarse_amount_rate_physical (p : leaf.Rt0Patch) (z : ℂ) :
    decodedAmount (-4 * netWord p.coarse) =
      -TargetGap.unitSquare.side ^ 2 * planarDivergence (decodePatch p).coarseAt z := by
  rw [RT0Schedule.Solution.coarseAt, OldOptimum.Faces.onSquare_divergence]
  change decodedAmount _ = -TargetGap.unitSquare.side ^ 2 *
    ((decodeFaces p.coarse).net / TargetGap.unitSquare.side)
  rw [decoded_net]
  norm_num [decodedAmount, TargetGap.unitSquare]
  ring

/-- The same physical identity for each of the four half-width squares. -/
theorem fine_amount_rate_physical (p : leaf.Rt0Patch) (i j : Fin 2) (z : ℂ) :
    decodedAmount (-2 * netWord (fineFaces p i j)) =
      -(RT0Schedule.fineSquare i j).side ^ 2 *
        planarDivergence ((decodePatch p).childAt i j) z := by
  rw [RT0Schedule.Solution.childAt, OldOptimum.Faces.onSquare_divergence, child_faces, decoded_net]
  norm_num [decodedAmount, RT0Schedule.fineSquare]
  ring

/-- The east parent occupies the second unit square of the periodic domain. -/
def eastParent : FrozenTrace.Square := ⟨1, 0, 1, by norm_num⟩

/-- Exact integer encoding of the two restricted face values on one coordinate axis. -/
def AxisRestriction (a b l r : Aeneas.Std.I32) (i : Fin 2) : Prop :=
  if i = 0 then l = a ∧ 2 * r.val = a.val + b.val
  else 2 * l.val = a.val + b.val ∧ r = b

private theorem decoded_midpoint {a b m : Aeneas.Std.I32}
    (half : 2 * m.val = a.val + b.val) :
    decodeWord m = (decodeWord a + decodeWord b) / 2 := by
  have h : 2 * (m.val : ℝ) = (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast half
  simp only [decodeWord, RT0Repair.wordScale_eq]
  linarith only [h]

private theorem axis_restriction {a b l r : Aeneas.Std.I32} {i : Fin 2}
    (h : AxisRestriction a b l r i) (x : ℝ) :
    decodeWord l + (decodeWord r - decodeWord l) * ((x - TargetGap.lo i) / (1 / 2)) =
      decodeWord a + (decodeWord b - decodeWord a) * x := by
  fin_cases i
  · obtain ⟨left, midpoint⟩ := h
    rw [left, decoded_midpoint midpoint]
    norm_num [TargetGap.lo]
    ring
  · obtain ⟨midpoint, right⟩ := h
    rw [right, decoded_midpoint midpoint]
    norm_num [TargetGap.lo]
    ring

/-- Representable normal midpoints reproduce the old physical polynomial at every
point of the child. This checks the target of the repair before the candidate is installed. -/
theorem prolongation_physical (east : leaf.Rt0Faces) (target : leaf.Rt0Patch)
    (i j : Fin 2) (z : ℂ)
    (horizontal : AxisRestriction east.west east.east
      (fineFaces target i j).west (fineFaces target i j).east i)
    (vertical : AxisRestriction east.south east.north
      (fineFaces target i j).south (fineFaces target i j).north j) :
    (decodePatch target).childAt i j z = (decodeFaces east).onSquare eastParent z := by
  apply Complex.ext
  · have hx := axis_restriction horizontal (z.re - 1)
    simpa only [RT0Schedule.Solution.childAt, child_faces, OldOptimum.Faces.onSquare,
      OldOptimum.Faces.parent, PhysicalRT0.ParentRT0.eval, decodeFaces, RT0Schedule.fineSquare,
      eastParent, div_one, ← sub_sub] using hx
  · have hy := axis_restriction vertical z.im
    simpa only [RT0Schedule.Solution.childAt, child_faces, OldOptimum.Faces.onSquare,
      OldOptimum.Faces.parent, PhysicalRT0.ParentRT0.eval, decodeFaces, RT0Schedule.fineSquare,
      eastParent, sub_zero, div_one] using hy

/-- Affine amount on a unit tick while the cell flux is held fixed. -/
def tickAmount (before after t : ℝ) : ℝ := before + t * (after - before)

/-- A stored start amount and its exact integer rate determine the entire physical
affine slab upon decoding. -/
theorem tickAmount_update {before after delta : ℤ} (update : after = before + delta) (t : ℝ) :
    tickAmount (decodedAmount before) (decodedAmount after) t =
      decodedAmount before + t * decodedAmount delta := by
  rw [update]
  unfold tickAmount decodedAmount
  push_cast
  ring

/-- Starting and ending strictly below the lowest threshold rules out a crossing
anywhere on the tick, including its endpoints. -/
theorem band_absent {before after lo hi : ℝ} (start : before < lo) (stop : after < lo)
    {t q : ℝ} (time : t ∈ Set.Icc 0 1) (threshold : q ∈ Set.Icc lo hi) :
    tickAmount before after t < q := by
  have blend : tickAmount before after t = (1 - t) * before + t * after := by
    unfold tickAmount
    ring
  rw [blend]
  rcases time with ⟨ht₀, ht₁⟩
  apply lt_of_lt_of_le _ threshold.1
  calc
    (1 - t) * before + t * after ≤ (1 - t) * max before after + t * max before after :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₀)
    _ = max before after := by ring
    _ < lo := max_lt start stop

private theorem first_contact {before after q : ℝ} (start : before < q) (stop : q ≤ after) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, tickAmount before after t = q ∧
      ∀ u ∈ Set.Ico (0 : ℝ) t, tickAmount before after u < q := by
  have rise : 0 < after - before := by linarith
  let t := (q - before) / (after - before)
  have time : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr start) rise, (div_le_one rise).mpr (by linarith)⟩
  have contact : tickAmount before after t = q := by
    unfold tickAmount t
    rw [div_mul_cancel₀ _ rise.ne']
    ring
  refine ⟨t, time, contact, ?_⟩
  intro u hu
  rw [← contact]
  unfold tickAmount
  linarith only [mul_lt_mul_of_pos_right hu.2 rise]

/-- Every threshold in the band has a first contact after the source and by the
end tick. This includes an exact contact at the end tick. -/
theorem band_crosses {before after lo hi : ℝ} (start : before < lo) (stop : hi ≤ after)
    {q : ℝ} (threshold : q ∈ Set.Icc lo hi) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, tickAmount before after t = q ∧
      ∀ u ∈ Set.Ico (0 : ℝ) t, tickAmount before after u < q :=
  first_contact (start.trans_le threshold.1) (threshold.2.trans stop)

/-- On a straddling band the lowest threshold has a first contact but the highest
threshold stays strictly above the same path for the whole tick. -/
theorem band_ambiguous {before after lo hi : ℝ} (start : before < lo)
    (low : lo ≤ after) (high : after < hi) :
    (∃ t ∈ Set.Ioc (0 : ℝ) 1, tickAmount before after t = lo ∧
      ∀ u ∈ Set.Ico (0 : ℝ) t, tickAmount before after u < lo) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, tickAmount before after t < hi := by
  refine ⟨first_contact start low, ?_⟩
  intro t ht
  exact band_absent (start.trans_le low |>.trans high) high ht
    (show hi ∈ Set.Icc hi hi from ⟨le_rfl, le_rfl⟩)

end
end Navier.HangingFaceFluxSource.RT0Episode
