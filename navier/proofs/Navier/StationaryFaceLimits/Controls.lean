import Navier.StationaryFaceLimits.Dynamics
import Navier.StationaryFaceLimits.Limits

/-! Physical controls for a joint choice of face fluxes, a vanishing second-scale flux,
and the two discontinuities of the first-finish gate classifier. -/

namespace Navier.StationaryFaceLimits

open Set Filter
open scoped Topology

noncomputable section

def Side.choose (side : Side) (below above : ℝ) : ℝ :=
  match side with
  | .below => below
  | .above => above

@[simp] theorem Side.choose_below (below above : ℝ) : Side.below.choose below above = below := rfl
@[simp] theorem Side.choose_above (below above : ℝ) : Side.above.choose below above = above := rfl
@[simp] theorem Side.flip_below : Side.below.flip = .above := rfl
@[simp] theorem Side.flip_above : Side.above.flip = .below := rfl

def constantPanel (left right vm vp wm wp q : ℝ) : Panel where
  left := left
  right := right
  axial side := ⟨side.choose vm vp, 0⟩
  lateral side := ⟨side.choose wm wp, 0⟩
  flux := q
  normalSlope _ := 0

theorem constant_state (left right vm vp wm wp q : ℝ) (side : Side) (a : State) (h t : ℝ) :
    (Arc.mk (constantPanel left right vm vp wm wp q) side a h).stateAt t =
      (a.x + side.choose vm vp * t, a.y + side.choose wm wp * t, a.z + q * t) := by
  simp [Arc.stateAt, constantPanel, Panel.normal, FirstGateTransferSource.AffineFlow.evolve,
    FirstGateTransferSource.AffineFlow.rate]

theorem constant_stay {left right vm vp wm wp q y z h : ℝ} (side : Side)
    (time : 0 < h) (speed : 0 < side.choose vm vp) (entrySign : 0 < side.orient z)
    (exitSign : 0 ≤ side.orient (z + q * h)) (exit : left + side.choose vm vp * h = right) :
    (constantPanel left right vm vp wm wp q).Pass (left, y, z) h
      (right, y + side.choose wm wp * h, z + q * h) := by
  let a : Arc := ⟨constantPanel left right vm vp wm wp q, side, (left, y, z), h⟩
  have finish : a.finish = (right, y + side.choose wm wp * h, z + q * h) := by
    simp [a, Arc.finish, constant_state, exit]
  have off : z ≠ 0 := by
    rintro rfl
    cases side <;> simp at entrySign
  have valid : a.Valid := by
    refine ⟨time, le_rfl, ?_, ?_, entrySign.le, ?_, Or.inl off⟩
    · exact (congrArg State.x finish).le
    · simpa [a, constantPanel, FirstGateTransferSource.AffineFlow.rate] using speed
    · simpa only [finish] using exitSign
  rw [← finish]
  exact Panel.Pass.stay rfl off valid (congrArg State.x finish)

/-- A constant crossing gives both its elapsed physical times and the actual glued path. -/
theorem constant_cross {left right vm vp wm wp q y h k : ℝ} (side : Side)
    (firstTime : 0 < h) (lastTime : 0 < k)
    (firstSpeed : 0 < side.choose vm vp) (lastSpeed : 0 < side.flip.choose vm vp)
    (direction : 0 < side.flip.orient q)
    (exit : left + side.choose vm vp * h + side.flip.choose vm vp * k = right) :
    let p := constantPanel left right vm vp wm wp q
    let a : State := (left, y, -(q * h))
    let b : State := (right, y + side.choose wm wp * h + side.flip.choose wm wp * k, q * k)
    p.Pass a (h + k) b ∧ ∃ tr : Trajectory [p] a (h + k) b, ∀ t,
      tr.path t = if t ≤ h then
        (left + side.choose vm vp * t, y + side.choose wm wp * t, -(q * h) + q * t)
      else (left + side.choose vm vp * h + side.flip.choose vm vp * (t - h),
        y + side.choose wm wp * h + side.flip.choose wm wp * (t - h), q * (t - h)) := by
  dsimp only
  let p := constantPanel left right vm vp wm wp q
  let a : Arc := ⟨p, side, (left, y, -(q * h)), h⟩
  let b : Arc := ⟨p, side.flip, a.finish, k⟩
  have cross : a.finish = (left + side.choose vm vp * h, y + side.choose wm wp * h, 0) := by
    simp [a, p, Arc.finish, constant_state, State.z]
  have finish : b.finish =
      (right, y + side.choose wm wp * h + side.flip.choose wm wp * k, q * k) := by
    change (Arc.mk (constantPanel left right vm vp wm wp q) side.flip a.finish k).stateAt k = _
    rw [constant_state, cross]
    simp [State.x, State.y, State.z, exit]
  have startSign : 0 < side.orient (-(q * h)) := by
    have eq : side.orient (-(q * h)) = side.flip.orient q * h := by cases side <;> simp
    rw [eq]
    exact mul_pos direction firstTime
  have endSign : 0 < side.flip.orient (q * k) := by
    have eq : side.flip.orient (q * k) = side.flip.orient q * k := by cases side <;> simp
    rw [eq]
    exact mul_pos direction lastTime
  have offStart : (-(q * h)) ≠ 0 := fun hz => by rw [hz] at startSign; cases side <;> simp at startSign
  have offEnd : q * k ≠ 0 := fun hz => by rw [hz] at endSign; cases side <;> simp at endSign
  have validA : a.Valid := by
    refine ⟨firstTime, le_rfl, ?_, ?_, startSign.le, ?_, Or.inl offStart⟩
    · change a.finish.x ≤ right
      rw [cross]
      change left + side.choose vm vp * h ≤ right
      linarith [mul_pos lastSpeed lastTime]
    · simpa [a, p, constantPanel, FirstGateTransferSource.AffineFlow.rate] using firstSpeed
    · change 0 ≤ side.orient a.finish.z
      rw [cross]
      cases side <;> simp
  have validB : b.Valid := by
    refine ⟨lastTime, ?_, (congrArg State.x finish).le, ?_, ?_, ?_, Or.inr ?_⟩
    · change left ≤ a.finish.x
      rw [cross]
      change left ≤ left + side.choose vm vp * h
      linarith [mul_pos firstSpeed firstTime]
    · simpa [b, p, constantPanel, FirstGateTransferSource.AffineFlow.rate] using lastSpeed
    · change 0 ≤ side.flip.orient a.finish.z
      rw [cross]
      cases side <;> simp
    · simpa only [finish] using endSign.le
    · simpa only [finish] using offEnd
  rw [← finish]
  let path := joinPath h a.stateAt b.stateAt
  have passage : p.Passage a.start (h + k) b.finish path {h} :=
    .cross rfl offStart validA (congrArg State.z cross) direction validB (congrArg State.x finish)
  refine ⟨⟨path, {h}, passage⟩, ⟨⟨path, {h}, .single passage⟩, fun t => ?_⟩⟩
  change joinPath h a.stateAt b.stateAt t = _
  by_cases ht : t ≤ h <;>
    simp [joinPath, Set.piecewise, ht, a, b, p, constant_state, cross, State.x, State.y, State.z]

theorem Travel.pair {p q : Panel} {a b c : State} {h k : ℝ}
    (first : p.Pass a h b) (last : q.Pass b k c) :
    Travel [p, q] a (h + k) c := Travel.cons first (Travel.single last)

/-- Each of the two constant lateral rates is valid on the whole panel. -/
example (lateralRate : ℝ) :
    Nonempty (Trajectory [constantPanel 0 1 1 1 lateralRate lateralRate 0]
      (0, 0, 1) 1 (1, lateralRate, 1)) := by
  have pass := constant_stay (left := 0) (right := 1) (vm := 1) (vp := 1)
    (wm := lateralRate) (wp := lateralRate) (q := 0) (y := 0) (z := 1) (h := 1)
    .above (by norm_num) (by simp) (by simp) (by simp) (by simp)
  simpa using pass.realized

/-- A same-side switch from lateral rate zero to one at time `1/2` cannot
splice two panels covering the same axial interval. -/
theorem overlapping_panel_splice_impossible :
    ¬ ∃ tr : Trajectory [constantPanel 0 1 1 1 0 0 0, constantPanel 0 1 1 1 1 1 0]
        (0, 0, 1) 1 (1, 1 / 2, 1),
      ∀ t ∈ Icc (0 : ℝ) 1, tr.path t = (t, max (t - 1 / 2) 0, 1) := by
  rintro ⟨tr, _⟩
  have seam := tr.travel.two_panel_seam
  norm_num [constantPanel] at seam

def gatePanel (ε : ℝ) : Panel := constantPanel 0 1 1 1 0 1 ε

def gateTrace (θ x : ℝ) : ℝ := max (x - θ) 0

theorem gate_crossing {ε θ : ℝ} (scale : 0 < ε) (θ0 : 0 < θ) (θ1 : θ < 1) :
    (gatePanel ε).Pass (0, 0, -(ε * θ)) 1 (1, 1 - θ, ε * (1 - θ)) ∧
    ∃ tr : Trajectory [gatePanel ε] (0, 0, -(ε * θ)) 1 (1, 1 - θ, ε * (1 - θ)),
      ∀ t, tr.path t = (t, gateTrace θ t, ε * (t - θ)) := by
  obtain ⟨pass, tr, path⟩ := constant_cross (left := 0) (right := 1)
    (vm := 1) (vp := 1) (wm := 0) (wp := 1) (q := ε) (y := 0) (h := θ) (k := 1 - θ)
    .below θ0 (by linarith) (by norm_num) (by norm_num) (by simpa using scale)
    (by simp)
  have total : θ + (1 - θ) = 1 := by ring
  have formula (t : ℝ) : tr.path t = (t, gateTrace θ t, ε * (t - θ)) := by
    specialize path t
    simp only [Side.choose_below, Side.flip_below, Side.choose_above, zero_mul, one_mul,
      add_zero, zero_add] at path
    rw [path, gateTrace]
    by_cases ht : t ≤ θ
    · rw [if_pos ht, max_eq_right (sub_nonpos.mpr ht)]
      congr 2
      ring
    · rw [if_neg ht, max_eq_left (sub_nonneg.mpr (le_of_not_ge ht))]
      congr 1
      ring
  refine ⟨by simpa [gatePanel, total] using pass, tr.reindex rfl total ?_, ?_⟩
  · simp
  · simpa only [Trajectory.reindex_path] using formula

theorem gate_pair {ε τ : ℝ} (scale : 0 < ε) (early : ε < τ) (late : ε < 1 - τ) :
    Reaches [gatePanel ε] (0, 0, -ε * τ + ε ^ 2) 1 1 (1 - τ) 1 .hit ∧
    Reaches [gatePanel ε] (0, 0, -ε * τ - ε ^ 2) 1 1 (1 - τ) 1 .low ∧
    (∀ x : ℝ, |gateTrace (τ - ε) x - gateTrace τ x| ≤ ε) ∧
    (∀ x : ℝ, |gateTrace (τ + ε) x - gateTrace τ x| ≤ ε) := by
  have lower := (gate_crossing scale (θ := τ - ε) (by linarith) (by linarith)).1
  have upper := (gate_crossing scale (θ := τ + ε) (by linarith) (by linarith)).1
  have startLower : -(ε * (τ - ε)) = -ε * τ + ε ^ 2 := by ring
  have startUpper : -(ε * (τ + ε)) = -ε * τ - ε ^ 2 := by ring
  rw [startLower] at lower
  rw [startUpper] at upper
  have observation : (0 : ℝ) < 1 ∧ 1 - τ ≤ 1 := ⟨by norm_num, by linarith⟩
  refine ⟨⟨by simp, observation, 1, _, Travel.single lower, rfl, classify_hit le_rfl ?_ ?_⟩,
    ⟨by simp, observation, 1, _, Travel.single upper, rfl, classify_low le_rfl ?_⟩, ?_, ?_⟩
  · change 1 - τ ≤ 1 - (τ - ε)
    linarith
  · change 1 - (τ - ε) ≤ 1
    linarith
  · change 1 - (τ + ε) < 1 - τ
    linarith
  · intro x
    have h := abs_max_sub_max_le_abs (x - (τ - ε)) (x - τ) 0
    rwa [show x - (τ - ε) - (x - τ) = ε by ring, abs_of_pos scale] at h
  · intro x
    have h := abs_max_sub_max_le_abs (x - (τ + ε)) (x - τ) 0
    rwa [show x - (τ + ε) - (x - τ) = -ε by ring, abs_neg, abs_of_pos scale] at h

def timingPanel (ε : ℝ) : Panel := constantPanel 0 1 1 2 0 0 ε

def timingTrace (θ x : ℝ) : ℝ := x - gateTrace θ x / 2

theorem time_crossing {ε θ : ℝ} (scale : 0 < ε) (θ0 : 0 < θ) (θ1 : θ < 1) :
    (timingPanel ε).Pass (0, 0, -(ε * θ)) ((1 + θ) / 2) (1, 0, ε * ((1 - θ) / 2)) ∧
    ∃ tr : Trajectory [timingPanel ε] (0, 0, -(ε * θ)) ((1 + θ) / 2)
      (1, 0, ε * ((1 - θ) / 2)), ∀ x,
        (tr.path (timingTrace θ x)).x = x ∧ (tr.path (timingTrace θ x)).y = 0 := by
  obtain ⟨pass, tr, path⟩ := constant_cross (left := 0) (right := 1)
    (vm := 1) (vp := 2) (wm := 0) (wp := 0) (q := ε) (y := 0) (h := θ) (k := (1 - θ) / 2)
    .below θ0 (by linarith) (by norm_num) (by norm_num) (by simpa using scale)
    (by simp; ring)
  have total : θ + (1 - θ) / 2 = (1 + θ) / 2 := by ring
  have formula (x : ℝ) : (tr.path (timingTrace θ x)).x = x ∧
      (tr.path (timingTrace θ x)).y = 0 := by
    specialize path (timingTrace θ x)
    simp only [Side.choose_below, Side.flip_below, Side.choose_above, zero_mul, one_mul,
      add_zero, zero_add] at path
    rw [path]
    unfold timingTrace gateTrace
    by_cases hx : x ≤ θ
    · simp [hx, State.x, State.y]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hx)), if_neg (by linarith : ¬x - (x - θ) / 2 ≤ θ)]
      constructor
      · change θ + 2 * (x - (x - θ) / 2 - θ) = x
        ring
      · rfl
  refine ⟨by simpa [timingPanel, total] using pass, tr.reindex rfl total ?_, ?_⟩
  · simp
  · simpa only [Trajectory.reindex_path] using formula

theorem timing_pair {ε τ : ℝ} (scale : 0 < ε) (early : ε < τ) (late : ε < 1 - τ) :
    Reaches [timingPanel ε] (0, 0, -ε * τ + ε ^ 2) 1 ((1 + τ) / 2) (-1) 1 .hit ∧
    Reaches [timingPanel ε] (0, 0, -ε * τ - ε ^ 2) 1 ((1 + τ) / 2) (-1) 1 .deadline ∧
    (∀ x : ℝ, |timingTrace (τ - ε) x - timingTrace τ x| ≤ ε / 2) ∧
    (∀ x : ℝ, |timingTrace (τ + ε) x - timingTrace τ x| ≤ ε / 2) := by
  have lower := (time_crossing scale (θ := τ - ε) (by linarith) (by linarith)).1
  have upper := (time_crossing scale (θ := τ + ε) (by linarith) (by linarith)).1
  rw [show -(ε * (τ - ε)) = -ε * τ + ε ^ 2 by ring] at lower
  rw [show -(ε * (τ + ε)) = -ε * τ - ε ^ 2 by ring] at upper
  have observation : 0 < (1 + τ) / 2 ∧ (-1 : ℝ) ≤ 1 := ⟨by linarith, by norm_num⟩
  refine ⟨⟨by simp, observation, _, _, Travel.single lower, rfl,
    classify_hit ?_ (by norm_num) (by norm_num)⟩,
    ⟨by simp, observation, _, _, Travel.single upper, rfl, classify_deadline ?_⟩, ?_, ?_⟩
  · linarith
  · linarith
  · intro x
    have h := (gate_pair scale early late).2.2.1 x
    unfold timingTrace
    rw [show x - gateTrace (τ - ε) x / 2 - (x - gateTrace τ x / 2) =
        -(gateTrace (τ - ε) x - gateTrace τ x) / 2 by ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  · intro x
    have h := (gate_pair scale early late).2.2.2 x
    unfold timingTrace
    rw [show x - gateTrace (τ + ε) x / 2 - (x - gateTrace τ x / 2) =
        -(gateTrace (τ + ε) x - gateTrace τ x) / 2 by ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right h (by norm_num)

def correlatedPanels (q₁ q₂ : ℝ) : List Panel :=
  [constantPanel 0 1 1 1 0 1 q₁, constantPanel 1 2 1 1 0 1 q₂]

def correlatedLaunch (ε : ℝ) : State := (0, 0, -(ε * (1 / 2)))

private theorem correlation_first_up {ε : ℝ} (scale : 0 < ε) :
    (constantPanel 0 1 1 1 0 1 ε).Pass (correlatedLaunch ε) 1 (1, 1 / 2, ε * (1 / 2)) := by
  have h := (constant_cross (left := 0) (right := 1) (vm := 1) (vp := 1) (wm := 0) (wp := 1)
    (q := ε) (y := 0) (h := 1 / 2) (k := 1 / 2) .below (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa using scale) (by norm_num)).1
  norm_num [correlatedLaunch] at h ⊢
  exact h

theorem correlated_positive {ε : ℝ} (scale : 0 < ε) :
    Travel (correlatedPanels ε (-ε)) (correlatedLaunch ε) 2 (2, 1, -ε * (1 / 2)) := by
  have h := (constant_cross (left := 1) (right := 2) (vm := 1) (vp := 1) (wm := 0) (wp := 1)
    (q := -ε) (y := 1 / 2) (h := 1 / 2) (k := 1 / 2) .above (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa using scale) (by norm_num)).1
  have launch : -(-ε * (1 / 2)) = ε * (1 / 2) := by ring
  rw [launch] at h
  norm_num at h
  have travel := Travel.pair (correlation_first_up scale) h
  norm_num at travel
  simpa [correlatedPanels, neg_mul] using travel

theorem correlated_negative {ε : ℝ} (scale : 0 < ε) :
    Travel (correlatedPanels (-ε) ε) (correlatedLaunch ε) 2 (2, 0, -(ε * (1 / 2))) := by
  have first := constant_stay (left := 0) (right := 1) (vm := 1) (vp := 1) (wm := 0) (wp := 1)
    (q := -ε) (y := 0) (z := -(ε * (1 / 2))) (h := 1) .below (by norm_num) (by norm_num)
    (by simp; positivity) (by simp; linarith) (by norm_num)
  have last := constant_stay (left := 1) (right := 2) (vm := 1) (vp := 1) (wm := 0) (wp := 1)
    (q := ε) (y := 0) (z := -(ε * (1 / 2)) + -ε * 1) (h := 1) .below (by norm_num)
    (by norm_num) (by simp; linarith) (by simp; linarith) (by norm_num)
  have same : -(ε * (1 / 2)) + -ε * 1 + ε * 1 = -(ε * (1 / 2)) := by ring
  simp only [Side.choose_below, zero_mul, add_zero] at first last
  rw [same] at last
  have travel := Travel.pair first last
  norm_num at travel
  exact travel

/-- The same sign choice supplies both fluxes. Both admitted inputs yield low at the clock tie. -/
theorem correlated_low {ε s : ℝ} (scale : 0 < ε) (sign : s = 1 ∨ s = -1) :
    Reaches (correlatedPanels (ε * s) (-(ε * s))) (correlatedLaunch ε) 2 2 (5 / 4) (7 / 4)
      .low := by
  rcases sign with rfl | rfl
  · simp only [mul_one]
    exact ⟨by simp [correlatedPanels], by norm_num, 2, _, correlated_positive scale, rfl,
      classify_low le_rfl (by norm_num)⟩
  · simp only [mul_neg, mul_one, neg_neg]
    exact ⟨by simp [correlatedPanels], by norm_num, 2, _, correlated_negative scale, rfl,
      classify_low le_rfl (by norm_num)⟩

/-- The two positive marginal fluxes give a reachable hit in a different field. -/
theorem correlated_marginals_hit {ε : ℝ} (scale : 0 < ε) :
    ε ≠ -ε ∧ Reaches (correlatedPanels ε ε) (correlatedLaunch ε) 2 2 (5 / 4) (7 / 4) .hit := by
  have last := constant_stay (left := 1) (right := 2) (vm := 1) (vp := 1) (wm := 0) (wp := 1)
    (q := ε) (y := 1 / 2) (z := ε * (1 / 2)) (h := 1) .above (by norm_num) (by norm_num)
    (by simp; positivity) (by simp; positivity) (by norm_num)
  have travel : Travel (correlatedPanels ε ε) (correlatedLaunch ε) 2 (2, 3 / 2, ε * (1 / 2) + ε) := by
    convert Travel.pair (correlation_first_up scale) last using 1 <;> norm_num [correlatedPanels]
  exact ⟨by linarith, by simp [correlatedPanels], by norm_num, 2, _, travel, rfl,
    classify_hit le_rfl (by norm_num) (by norm_num)⟩

def secondScalePanels (ε : ℝ) : List Panel :=
  [constantPanel 0 1 1 1 0 0 ε, constantPanel 1 2 1 1 0 1 (ε ^ 2)]

def secondScaleLaunch (ε r : ℝ) : State := (0, 0, -ε - r * ε ^ 2)

theorem second_scale_passes {ε r : ℝ} (scale : 0 < ε) (r0 : 0 < r) (r1 : r < 1) :
    (constantPanel 0 1 1 1 0 0 ε).Pass (secondScaleLaunch ε r) 1 (1, 0, -r * ε ^ 2) ∧
    (constantPanel 1 2 1 1 0 1 (ε ^ 2)).Pass (1, 0, -r * ε ^ 2) 1
      (2, 1 - r, ε ^ 2 * (1 - r)) ∧
    ∃ tr : Trajectory [constantPanel 1 2 1 1 0 1 (ε ^ 2)] (1, 0, -r * ε ^ 2) 1
      (2, 1 - r, ε ^ 2 * (1 - r)), tr.path r = (1 + r, 0, 0) := by
  have first := constant_stay (left := 0) (right := 1) (vm := 1) (vp := 1) (wm := 0) (wp := 0)
    (q := ε) (y := 0) (z := -ε - r * ε ^ 2) (h := 1) .below (by norm_num) (by norm_num)
    (by simp; positivity) (by simp; positivity) (by norm_num)
  have firstExit : -ε - r * ε ^ 2 + ε = -r * ε ^ 2 := by ring
  obtain ⟨last, tr, htr⟩ := constant_cross (left := 1) (right := 2) (vm := 1) (vp := 1)
    (wm := 0) (wp := 1) (q := ε ^ 2) (y := 0) (h := r) (k := 1 - r) .below r0 (by linarith)
    (by norm_num) (by norm_num) (by simp; positivity) (by simp; ring)
  have secondLaunch : -(ε ^ 2 * r) = -r * ε ^ 2 := by ring
  have total : r + (1 - r) = 1 := by ring
  have contact : tr.path r = (1 + r, 0, 0) := by simp [htr]
  refine ⟨by simpa [secondScaleLaunch, firstExit] using first,
    by simpa [secondLaunch, total] using last,
    tr.reindex (by simp [secondLaunch]) total (by simp), ?_⟩
  simpa only [Trajectory.reindex_path] using contact

theorem second_scale_travel {ε r : ℝ} (scale : 0 < ε) (r0 : 0 < r) (r1 : r < 1) :
    Travel (secondScalePanels ε) (secondScaleLaunch ε r) 2 (2, 1 - r, ε ^ 2 * (1 - r)) := by
  have passes := second_scale_passes scale r0 r1
  have travel := Travel.pair passes.1 passes.2.1
  norm_num at travel
  exact travel

/-- The scaled entry and second flux vanish together. Dividing both by the same additional
scale preserves the exact delay of the second-panel contact. -/
theorem second_scale_pair {ε : ℝ} (scale : 0 < ε) :
    Reaches (secondScalePanels ε) (secondScaleLaunch ε (1 / 4)) 2 2 (1 / 2) (7 / 8) .hit ∧
    Reaches (secondScalePanels ε) (secondScaleLaunch ε (3 / 4)) 2 2 (1 / 2) (7 / 8) .low ∧
    (∀ r : ℝ, -((-r * ε ^ 2) / ε) / (ε ^ 2 / ε) = r) := by
  have h := second_scale_travel scale (r := 1 / 4) (by norm_num) (by norm_num)
  have l := second_scale_travel scale (r := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨⟨by simp [secondScalePanels], by norm_num, 2, _, h, rfl,
    classify_hit le_rfl (by norm_num) (by norm_num)⟩,
    ⟨by simp [secondScalePanels], by norm_num, 2, _, l, rfl, classify_low le_rfl (by norm_num)⟩,
    fun r => ?_⟩
  field_simp [scale.ne']

theorem second_scale_normalized_limit (r : ℝ) :
    Tendsto (fun ε : ℝ => ((secondScaleLaunch ε r).z / ε, ε / ε, ε ^ 2 / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (-1, 1, 0)) := by
  have continuous : Continuous (fun ε : ℝ => (-1 - r * ε, (1 : ℝ), ε)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).prodMk
      (continuous_const.prodMk continuous_id)
  have limit : Tendsto (fun ε : ℝ => (-1 - r * ε, (1 : ℝ), ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (-1, 1, 0)) := by
    simpa using (continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine limit.congr' (eventually_mem_nhdsWithin.mono fun ε positive => ?_)
  have h : 0 < ε := positive
  change (-1 - r * ε, (1 : ℝ), ε) = ((-ε - r * ε ^ 2) / ε, ε / ε, ε ^ 2 / ε)
  field_simp [h.ne']

end

end Navier.StationaryFaceLimits
