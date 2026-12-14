import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.PotentialLower

/-! # Monotone box and contact geometry of a slab with forward rates

A state polygon is a finite family of half-planes `n j · x ≤ c j`. Forward rates keep each
coordinate between its endpoint values, so a horizontal or vertical supporting inequality that
holds at both endpoints is redundant (`Admissible.mem_polygon_iff`, exact in `deletion_iff`).

At an interior time where a supporting line is active the velocity is tangent to it. For a
nonzero forward velocity two nonparallel active lines are impossible, a normal with both
components of one strict sign is never active, and an active normal with components of
opposite signs has both rates positive, with the lower bound `χ |v|`, `χ` the smaller
coordinate of the unit tangent. At a polygon point where a non-axis face is active and every
active normal is tangent to one nonzero vector, the normal cone is the ray of that face's normal
(`normalCone_single`, `smul_mem_normalCone`), provided the non-axis faces have a common strict
point.
-/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

open PotentialLower (Coord dot AC rate)

noncomputable section

/-- Euclidean length. -/
def len (x : Coord) : ℝ := Real.sqrt (dot x x)

/-- The polygon `{x | ∀ j, n j · x ≤ c j}`. -/
def polygon {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) : Set Coord :=
  {x | ∀ j, dot (n j) x ≤ c j}

/-- A horizontal or vertical normal; the zero normal counts. -/
def Axis (u : Coord) : Prop := u.1 = 0 ∨ u.2 = 0

/-- The polygon with every axis-parallel inequality deleted. -/
def reduced {p : ℕ} (n : Fin p → Coord) (c : Fin p → ℝ) : Set Coord :=
  {x | ∀ j, ¬ Axis (n j) → dot (n j) x ≤ c j}

/-- The normal cone `{ξ | ∀ y ∈ K, ξ · (y - x) ≤ 0}`. -/
def normalCone (K : Set Coord) (x : Coord) : Set Coord := {ξ | ∀ y ∈ K, dot ξ (y - x) ≤ 0}

/-- Slab paths: absolutely continuous coordinates, forward rates almost everywhere, fixed ends. -/
structure Admissible (h : ℝ) (A B : Coord) (r : ℝ → Coord) : Prop where
  ac : AC r 0 h
  start : r 0 = A
  finish : r h = B
  forward : ∀ᵐ t, t ∈ Icc 0 h → 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2

theorem dot_self_nonneg (x : Coord) : 0 ≤ dot x x :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem len_nonneg (x : Coord) : 0 ≤ len x := Real.sqrt_nonneg _

theorem len_sq (x : Coord) : len x ^ 2 = dot x x := Real.sq_sqrt (dot_self_nonneg x)

theorem len_pos {x : Coord} (hx : x ≠ 0) : 0 < len x := by
  refine Real.sqrt_pos.2 ?_
  rcases x with ⟨a, b⟩
  have : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (by simp [hc.1, hc.2])
  dsimp [dot]
  rcases this with h | h
  · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg b]
  · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg a]

theorem abs_dot_le (x y : Coord) : |dot x y| ≤ len x * len y := by
  unfold len
  rw [← Real.sqrt_mul (dot_self_nonneg x), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  dsimp [dot]
  nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]

theorem abs_fst_le_len (x : Coord) : |x.1| ≤ len x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by dsimp [dot]; nlinarith [sq_nonneg x.2])

theorem abs_snd_le_len (x : Coord) : |x.2| ≤ len x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by dsimp [dot]; nlinarith [sq_nonneg x.1])

theorem dot_add_right (u x y : Coord) : dot u (x + y) = dot u x + dot u y := by
  dsimp [dot]; ring

theorem dot_sub_right (u x y : Coord) : dot u (x - y) = dot u x - dot u y := by
  dsimp [dot]; ring

theorem dot_smul_right (u x : Coord) (a : ℝ) : dot u (a • x) = a * dot u x := by
  dsimp [dot]; ring

theorem dot_smul_left (u x : Coord) (a : ℝ) : dot (a • u) x = a * dot u x := by
  dsimp [dot]; ring

theorem dot_comm (x y : Coord) : dot x y = dot y x := by
  dsimp [dot]; ring

/-- A length is controlled by its pairings: if `e · w ≤ |e| C` for every `e`, then `|w| ≤ C`. -/
theorem len_le_of_dot {w : Coord} {C : ℝ} (hC : 0 ≤ C) (h : ∀ e, dot e w ≤ len e * C) :
    len w ≤ C := by
  rcases eq_or_lt_of_le (len_nonneg w) with h0 | hpos
  · rw [← h0]; exact hC
  · have hw := h w
    rw [← len_sq] at hw
    nlinarith

theorem len_add_le (x y : Coord) : len (x + y) ≤ len x + len y := by
  refine len_le_of_dot (add_nonneg (len_nonneg _) (len_nonneg _)) fun e => ?_
  rw [dot_add_right, mul_add]
  exact add_le_add (le_trans (le_abs_self _) (abs_dot_le e x))
    (le_trans (le_abs_self _) (abs_dot_le e y))

theorem len_smul (a : ℝ) (x : Coord) : len (a • x) = |a| * len x := by
  unfold len
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg a),
    Real.sqrt_mul_self_eq_abs]

theorem len_neg (x : Coord) : len (-x) = len x := by
  unfold len; congr 1; dsimp [dot]; ring

theorem len_sub_le (x y : Coord) : len (x - y) ≤ len x + len y := by
  rw [sub_eq_add_neg, ← len_neg y]; exact len_add_le x (-y)

theorem len_sub_comm (x y : Coord) : len (x - y) = len (y - x) := by
  rw [← neg_sub, len_neg]

theorem dist_le_len (x y : Coord) : dist x y ≤ len (x - y) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (abs_fst_le_len (x - y)) (abs_snd_le_len (x - y))

/-! ## Monotone box (L2) -/

/-- An absolutely continuous function with nonnegative derivative almost everywhere stays
between its endpoint values. -/
theorem coordinate_box {g : ℝ → ℝ} {h : ℝ} (hg : AbsolutelyContinuousOnInterval g 0 h)
    (hd : ∀ᵐ t, t ∈ Icc 0 h → 0 ≤ deriv g t) {t : ℝ} (ht : t ∈ Icc 0 h) :
    g 0 ≤ g t ∧ g t ≤ g h := by
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ h → uIcc a b ⊆ uIcc 0 h := by
    intro a b ha hab hb
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc ha hb
  have nonneg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ h → g a ≤ g b := by
    intro a b ha hab hb
    have hint := (hg.mono (hsub ha hab hb)).integral_deriv_eq_sub
    have : 0 ≤ ∫ s in a..b, deriv g s := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hd] with s hs hs'
      exact hs ⟨ha.trans hs'.1, hs'.2.trans hb⟩
    linarith
  exact ⟨nonneg le_rfl ht.1 ht.2, nonneg ht.1 ht.2 le_rfl⟩

/-- Forward rates keep an admissible path in the box spanned by its endpoints. -/
theorem Admissible.box {h : ℝ} {A B : Coord} {r : ℝ → Coord} (hr : Admissible h A B r)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    A.1 ≤ (r t).1 ∧ (r t).1 ≤ B.1 ∧ A.2 ≤ (r t).2 ∧ (r t).2 ≤ B.2 := by
  have h1 := coordinate_box hr.ac.first
    (hr.forward.mono fun s hs hs' => (hs hs').1) ht
  have h2 := coordinate_box hr.ac.second
    (hr.forward.mono fun s hs hs' => (hs hs').2) ht
  rw [hr.start, hr.finish] at h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- An axis inequality holding at two corners of a box holds on the box. -/
theorem axis_le_of_box {u A B x : Coord} {c : ℝ} (hu : Axis u)
    (hx : A.1 ≤ x.1 ∧ x.1 ≤ B.1 ∧ A.2 ≤ x.2 ∧ x.2 ≤ B.2) (hA : dot u A ≤ c)
    (hB : dot u B ≤ c) : dot u x ≤ c := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  dsimp [dot] at hA hB ⊢
  rcases hu with hu | hu
  · rw [hu] at hA hB ⊢
    rcases le_total 0 u.2 with hs | hs
    · nlinarith [mul_le_mul_of_nonneg_left h4 hs]
    · nlinarith [mul_le_mul_of_nonpos_left h3 hs]
  · rw [hu] at hA hB ⊢
    rcases le_total 0 u.1 with hs | hs
    · nlinarith [mul_le_mul_of_nonneg_left h2 hs]
    · nlinarith [mul_le_mul_of_nonpos_left h1 hs]

/-- Deleting the axis inequalities that hold at both endpoints does not change which admissible
paths stay in the polygon. -/
theorem Admissible.mem_polygon_iff {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ}
    {A B : Coord} {r : ℝ → Coord} (hr : Admissible h A B r)
    (hA : ∀ j, Axis (n j) → dot (n j) A ≤ c j) (hB : ∀ j, Axis (n j) → dot (n j) B ≤ c j)
    {t : ℝ} (ht : t ∈ Icc 0 h) : r t ∈ polygon n c ↔ r t ∈ reduced n c := by
  refine ⟨fun hK j _ => hK j, fun hQ j => ?_⟩
  by_cases hj : Axis (n j)
  · exact axis_le_of_box hj (hr.box ht) (hA j hj) (hB j hj)
  · exact hQ j hj

/-- The segment from `A` to `B` run on `[0, h]`. -/
def segment (h : ℝ) (A B : Coord) (t : ℝ) : Coord := A + (t / h) • (B - A)

theorem segment_admissible {h : ℝ} (hh : 0 < h) {A B : Coord} (hAB : A.1 ≤ B.1 ∧ A.2 ≤ B.2) :
    Admissible h A B (segment h A B) := by
  have affine : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun t => a + t / h * (b - a)) 0 h :=
    fun a b => (contDiff_const.add ((contDiff_id.div_const h).mul contDiff_const)).contDiffOn
      |>.absolutelyContinuousOnInterval
  have deriv_affine : ∀ a b t : ℝ, deriv (fun t => a + t / h * (b - a)) t = (b - a) / h := by
    intro a b t
    have : HasDerivAt (fun t => a + t / h * (b - a)) (1 / h * (b - a)) t :=
      (((hasDerivAt_id t).div_const h).mul_const (b - a)).const_add a
    rw [this.deriv]; ring
  refine ⟨⟨affine A.1 B.1, affine A.2 B.2⟩, by simp [segment], ?_, ?_⟩
  · simp [segment, hh.ne']
  · refine Eventually.of_forall fun t _ => ?_
    simp only [rate, segment, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    rw [deriv_affine, deriv_affine]
    exact ⟨div_nonneg (by linarith) hh.le, div_nonneg (by linarith) hh.le⟩

/-- Exactness of the deletion: for ordered endpoints in the reduced polygon, deletion preserves
membership along every admissible path if and only if each axis inequality holds at both
endpoints. -/
theorem deletion_iff {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {h : ℝ} (hh : 0 < h)
    {A B : Coord} (hAB : A.1 ≤ B.1 ∧ A.2 ≤ B.2) (hAQ : A ∈ reduced n c)
    (hBQ : B ∈ reduced n c) :
    (∀ r, Admissible h A B r → ∀ t ∈ Icc 0 h, (r t ∈ polygon n c ↔ r t ∈ reduced n c)) ↔
      ∀ j, Axis (n j) → dot (n j) A ≤ c j ∧ dot (n j) B ≤ c j := by
  constructor
  · intro H j _
    have hs := segment_admissible hh hAB
    have h0 := (H _ hs 0 ⟨le_rfl, hh.le⟩).2
    have h1 := (H _ hs h ⟨hh.le, le_rfl⟩).2
    rw [hs.start] at h0
    rw [hs.finish] at h1
    exact ⟨h0 hAQ j, h1 hBQ j⟩
  · intro H r hr t ht
    exact hr.mem_polygon_iff (fun j hj => (H j hj).1) (fun j hj => (H j hj).2) ht

/-- The unit square as four axis inequalities. -/
def squareNormals : Fin 4 → Coord := ![(-1, 0), (1, 0), (0, -1), (0, 1)]

def squareLevels : Fin 4 → ℝ := ![0, 1, 0, 1]

theorem polygon_square :
    polygon squareNormals squareLevels = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨a, b⟩
  simp only [polygon, mem_setOf_eq]
  simp [Fin.forall_fin_succ, squareNormals, squareLevels, dot]
  tauto

theorem reduced_square : reduced squareNormals squareLevels = univ := by
  refine eq_univ_of_forall fun x j hj => absurd ?_ hj
  fin_cases j <;> simp [Axis, squareNormals]

/-- Unit square from the origin to `(1, 1)`: the reduced polygon is the whole plane, and every
admissible path stays in the square. There is no state constraint at all. -/
theorem square_free {h : ℝ} {r : ℝ → Coord} (hr : Admissible h (0, 0) (1, 1) r) :
    reduced squareNormals squareLevels = univ ∧
      ∀ t ∈ Icc 0 h, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨reduced_square, fun t ht => ?_⟩
  rw [← polygon_square, hr.mem_polygon_iff _ _ ht, reduced_square]
  · trivial
  · intro j _; fin_cases j <;> simp [squareNormals, squareLevels, dot]
  · intro j _; fin_cases j <;> simp [squareNormals, squareLevels, dot]

/-! ## Contact geometry (L3) -/

theorem hasDerivAt_dot {r : ℝ → Coord} {v : Coord} {t : ℝ} (hr : HasDerivAt r v t) (u : Coord) :
    HasDerivAt (fun s => dot u (r s)) (dot u v) t := by
  have h1 : HasDerivAt (fun s => (r s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hr
  have h2 : HasDerivAt (fun s => (r s).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hr
  exact (h1.const_mul u.1).add (h2.const_mul u.2)

/-- An active supporting line at an interior time: the scalar `n · r` has a local maximum. -/
theorem isLocalMax_of_contact {r : ℝ → Coord} {u : Coord} {c h t : ℝ} (ht : t ∈ Ioo 0 h)
    (hK : ∀ s ∈ Icc 0 h, dot u (r s) ≤ c) (hc : dot u (r t) = c) :
    IsLocalMax (fun s => dot u (r s)) t := by
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [hc]; exact hK s hs

/-- Fermat: at an interior local maximum of `n · r` the velocity is tangent. -/
theorem tangent_of_isLocalMax {r : ℝ → Coord} {u v : Coord} {t : ℝ} (hr : HasDerivAt r v t)
    (hmax : IsLocalMax (fun s => dot u (r s)) t) : dot u v = 0 :=
  hmax.hasDerivAt_eq_zero (hasDerivAt_dot hr u)

/-- Two nonparallel lines tangent to one vector force it to vanish. -/
theorem eq_zero_of_two_tangent {u w v : Coord} (h1 : dot u v = 0) (h2 : dot w v = 0)
    (hdet : u.1 * w.2 ≠ u.2 * w.1) : v = 0 := by
  dsimp [dot] at h1 h2
  have hd : u.1 * w.2 - u.2 * w.1 ≠ 0 := sub_ne_zero.2 hdet
  have e1 : (u.1 * w.2 - u.2 * w.1) * v.1 = 0 := by linear_combination w.2 * h1 - u.2 * h2
  have e2 : (u.1 * w.2 - u.2 * w.1) * v.2 = 0 := by linear_combination u.1 * h2 - w.1 * h1
  ext
  · exact (mul_eq_zero.1 e1).resolve_left hd
  · exact (mul_eq_zero.1 e2).resolve_left hd

/-- Two vectors tangent to one nonzero vector are parallel. -/
theorem det_eq_zero_of_tangent {u w v : Coord} (h1 : dot u v = 0) (h2 : dot w v = 0)
    (hv : v ≠ 0) : u.1 * w.2 = u.2 * w.1 := by
  by_contra hdet
  exact hv (eq_zero_of_two_tangent h1 h2 hdet)

/-- No interior vertex: two nonparallel active normals at an interior time force zero velocity. -/
theorem no_vertex {r : ℝ → Coord} {v u w : Coord} {c d h t : ℝ} (ht : t ∈ Ioo 0 h)
    (hr : HasDerivAt r v t) (hu : ∀ s ∈ Icc 0 h, dot u (r s) ≤ c) (huc : dot u (r t) = c)
    (hw : ∀ s ∈ Icc 0 h, dot w (r s) ≤ d) (hwd : dot w (r t) = d)
    (hdet : u.1 * w.2 ≠ u.2 * w.1) : v = 0 :=
  eq_zero_of_two_tangent (tangent_of_isLocalMax hr (isLocalMax_of_contact ht hu huc))
    (tangent_of_isLocalMax hr (isLocalMax_of_contact ht hw hwd)) hdet

/-- A normal with both components of one strict sign is not tangent to a nonzero forward
vector. -/
theorem not_tangent_of_same_sign {u v : Coord} (hu : 0 < u.1 * u.2) (hv : 0 ≤ v.1 ∧ 0 ≤ v.2)
    (hv0 : v ≠ 0) : dot u v ≠ 0 := by
  intro hdot
  apply hv0
  dsimp [dot] at hdot
  have h1 : u.1 ≠ 0 := by rintro h; simp [h] at hu
  have h2 : u.2 ≠ 0 := by rintro h; simp [h] at hu
  have t1 : u.1 * v.1 = 0 ∧ u.2 * v.2 = 0 := by
    rcases lt_or_gt_of_ne h1 with g1 | g1
    · have g2 : u.2 < 0 := by nlinarith
      have a1 := mul_nonpos_of_nonpos_of_nonneg g1.le hv.1
      have a2 := mul_nonpos_of_nonpos_of_nonneg g2.le hv.2
      constructor <;> linarith
    · have g2 : 0 < u.2 := by nlinarith
      have a1 := mul_nonneg g1.le hv.1
      have a2 := mul_nonneg g2.le hv.2
      constructor <;> linarith
  refine Prod.ext ?_ ?_
  · exact (mul_eq_zero.1 t1.1).resolve_left h1
  · exact (mul_eq_zero.1 t1.2).resolve_left h2

/-- The claim fails for axis normals: `(1, 0)` is tangent to the forward vector `(0, 1)`. -/
theorem axis_tangent : Axis (1, 0) ∧ dot (1, 0) (0, 1) = 0 ∧ ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
  refine ⟨Or.inr rfl, by simp [dot], ?_⟩
  intro h
  have := congrArg Prod.snd h
  simp at this

/-- The smaller coordinate of the unit tangent of a normal. -/
def chi (u : Coord) : ℝ := min |u.1| |u.2| / len u

/-- A forward vector tangent to a normal with components of opposite signs: the rates are the
coordinates of the unit tangent scaled by the length. -/
theorem rate_eq_of_mixed {u v : Coord} (hv : 0 ≤ v.1 ∧ 0 ≤ v.2) (hdot : dot u v = 0) :
    v.1 * len u = |u.2| * len v ∧ v.2 * len u = |u.1| * len v := by
  dsimp [dot] at hdot
  have key1 : (v.1 * len u) ^ 2 = (|u.2| * len v) ^ 2 := by
    rw [mul_pow, mul_pow, len_sq, len_sq, sq_abs]
    dsimp [dot]
    have : (u.1 * v.1) ^ 2 = (u.2 * v.2) ^ 2 := by
      rw [show u.1 * v.1 = -(u.2 * v.2) by linarith]; ring
    nlinarith [this]
  have key2 : (v.2 * len u) ^ 2 = (|u.1| * len v) ^ 2 := by
    rw [mul_pow, mul_pow, len_sq, len_sq, sq_abs]
    dsimp [dot]
    have : (u.1 * v.1) ^ 2 = (u.2 * v.2) ^ 2 := by
      rw [show u.1 * v.1 = -(u.2 * v.2) by linarith]; ring
    nlinarith [this]
  exact ⟨(pow_left_inj₀ (mul_nonneg hv.1 (len_nonneg _))
      (mul_nonneg (abs_nonneg _) (len_nonneg _)) two_ne_zero).1 key1,
    (pow_left_inj₀ (mul_nonneg hv.2 (len_nonneg _))
      (mul_nonneg (abs_nonneg _) (len_nonneg _)) two_ne_zero).1 key2⟩

/-- At a contact with a normal of mixed signs a nonzero forward velocity has both rates at
least `χ |v|`, which is positive. -/
theorem rate_lower_of_mixed {u v : Coord} (hu : u.1 * u.2 < 0) (hv : 0 ≤ v.1 ∧ 0 ≤ v.2)
    (hv0 : v ≠ 0) (hdot : dot u v = 0) :
    0 < chi u * len v ∧ chi u * len v ≤ v.1 ∧ chi u * len v ≤ v.2 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hlu := len_pos hu0
  have hlv := len_pos hv0
  have ha1 : 0 < |u.1| := abs_pos.2 (by rintro h; simp [h] at hu)
  have ha2 : 0 < |u.2| := abs_pos.2 (by rintro h; simp [h] at hu)
  obtain ⟨e1, e2⟩ := rate_eq_of_mixed hv hdot
  have hchi : chi u * len v * len u = min |u.1| |u.2| * len v := by
    rw [chi]; field_simp
  refine ⟨mul_pos (div_pos (lt_min ha1 ha2) hlu) hlv, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hlu
    rw [hchi, e1]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hlv.le
  · refine le_of_mul_le_mul_right ?_ hlu
    rw [hchi, e2]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hlv.le

/-- A non-axis normal tangent to a nonzero forward vector has mixed signs, and both rates are
positive. -/
theorem rates_pos_of_contact {u v : Coord} (hu : ¬ Axis u) (hv : 0 ≤ v.1 ∧ 0 ≤ v.2)
    (hv0 : v ≠ 0) (hdot : dot u v = 0) : u.1 * u.2 < 0 ∧ 0 < v.1 ∧ 0 < v.2 := by
  have h1 : u.1 ≠ 0 := fun h => hu (Or.inl h)
  have h2 : u.2 ≠ 0 := fun h => hu (Or.inr h)
  rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with hm | hm
  · obtain ⟨hpos, l1, l2⟩ := rate_lower_of_mixed hm hv hv0 hdot
    exact ⟨hm, hpos.trans_le l1, hpos.trans_le l2⟩
  · exact absurd hdot (not_tangent_of_same_sign hm hv hv0)

/-! ## The normal cone at a contact with one active direction -/

/-- `|b|² a = (a · b) b` for parallel `a`, `b`. -/
theorem smul_eq_of_det {a b : Coord} (hdet : a.1 * b.2 = a.2 * b.1) :
    dot b b • a = dot a b • b := by
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dot]
  · linear_combination b.2 * hdet
  · linear_combination -b.1 * hdet

/-- Two parallel non-axis faces active at one point, with a common strict point of the
non-axis faces, have normals pointing the same way. -/
theorem dot_pos_of_parallel {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {x₀ x : Coord}
    (hx₀ : ∀ j, ¬ Axis (n j) → dot (n j) x₀ < c j) {j k : Fin p} (hj : ¬ Axis (n j))
    (hk : ¬ Axis (n k)) (hjx : dot (n j) x = c j) (hkx : dot (n k) x = c k)
    (hdet : (n j).1 * (n k).2 = (n j).2 * (n k).1) : 0 < dot (n j) (n k) := by
  have hw := congrArg (fun z => dot z (x₀ - x)) (smul_eq_of_det hdet)
  simp only [dot_smul_left] at hw
  have hjw : dot (n j) (x₀ - x) < 0 := by
    rw [dot_sub_right, hjx]; linarith [hx₀ j hj]
  have hkw : dot (n k) (x₀ - x) < 0 := by
    rw [dot_sub_right, hkx]; linarith [hx₀ k hk]
  have hk0 : n k ≠ 0 := by rintro h; exact hk (Or.inl (by rw [h]; rfl))
  have hkk : 0 < dot (n k) (n k) := by rw [← len_sq]; exact pow_pos (len_pos hk0) 2
  nlinarith

/-- Small steps from a polygon point along directions that do not increase any active
constraint stay in the polygon. -/
theorem eventually_mem_polygon {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {x w : Coord}
    (hx : x ∈ polygon n c) (hw : ∀ k, dot (n k) x = c k → dot (n k) w ≤ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ ε → x + ε • w ∈ polygon n c := by
  have : ∀ k, ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ ε → dot (n k) (x + ε • w) ≤ c k := by
    intro k
    rcases eq_or_lt_of_le (hx k) with hk | hk
    · refine Eventually.of_forall fun ε hε => ?_
      rw [dot_add_right, dot_smul_right, hk]
      nlinarith [hw k hk]
    · have hcont : Continuous fun ε : ℝ => dot (n k) (x + ε • w) := by
        simp only [dot_add_right, dot_smul_right]; fun_prop
      have : ∀ᶠ ε in 𝓝 (0 : ℝ), dot (n k) (x + ε • w) < c k :=
        hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hk)
      exact this.mono fun ε hε _ => hε.le
  filter_upwards [eventually_all.2 this] with ε hε h0 k using hε k h0

theorem exists_pos_of_eventually {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ ε → P ε) :
    ∃ ε > 0, P ε := by
  obtain ⟨ε, hε, hpos⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, hpos, hε (le_of_lt hpos)⟩

/-- At a polygon point where every active normal is tangent to a nonzero `τ` and a non-axis
face `j₀` is active, every element of the normal cone is a nonnegative multiple of `n j₀`,
provided the non-axis faces have a common strict point (the converse is
`smul_mem_normalCone`). -/
theorem normalCone_single {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ}
    (hslater : ∃ x₀, ∀ j, ¬ Axis (n j) → dot (n j) x₀ < c j) {x τ : Coord}
    (hx : x ∈ polygon n c) (hτ : τ ≠ 0) {j₀ : Fin p} (hj₀ : ¬ Axis (n j₀))
    (hact : dot (n j₀) x = c j₀) (htan : ∀ k, dot (n k) x = c k → dot (n k) τ = 0)
    {ξ : Coord} (hξ : ξ ∈ normalCone (polygon n c) x) : ∃ μ : ℝ, 0 ≤ μ ∧ ξ = μ • n j₀ := by
  obtain ⟨x₀, hx₀⟩ := hslater
  set b := n j₀ with hb
  have hb0 : b ≠ 0 := by rintro h; exact hj₀ (Or.inl (by rw [h]; rfl))
  have hbb : 0 < dot b b := by rw [← len_sq]; exact pow_pos (len_pos hb0) 2
  have hbτ : dot b τ = 0 := htan j₀ hact
  -- Along the face in both directions.
  have along : ∀ σ : ℝ, dot ξ (σ • τ) ≤ 0 := by
    intro σ
    obtain ⟨ε, hε, hmem⟩ := exists_pos_of_eventually
      (eventually_mem_polygon (w := σ • τ) hx fun k hk => by
        rw [dot_smul_right, htan k hk, mul_zero])
    have := hξ _ hmem
    rw [add_sub_cancel_left, dot_smul_right] at this
    exact nonpos_of_mul_nonpos_right this hε
  have hξτ : dot ξ τ = 0 := by
    have h1 := along 1
    have h2 := along (-1)
    rw [dot_smul_right] at h1 h2
    linarith
  -- Inward along the normal.
  have inward : ∀ k, dot (n k) x = c k → dot (n k) (-b) ≤ 0 := by
    intro k hk
    have hdet : (n k).1 * b.2 = (n k).2 * b.1 := det_eq_zero_of_tangent (htan k hk) hbτ hτ
    by_cases hkax : Axis (n k)
    · have hk0 : n k = 0 := by
        rcases hkax with h | h
        · have : (n k).2 * b.1 = 0 := by rw [← hdet, h, zero_mul]
          have hb1 : b.1 ≠ 0 := fun h' => hj₀ (Or.inl h')
          ext
          · exact h
          · exact (mul_eq_zero.1 this).resolve_right hb1
        · have : (n k).1 * b.2 = 0 := by rw [hdet, h, zero_mul]
          have hb2 : b.2 ≠ 0 := fun h' => hj₀ (Or.inr h')
          ext
          · exact (mul_eq_zero.1 this).resolve_right hb2
          · exact h
      rw [hk0]; simp [dot]
    · have : 0 < dot (n k) b := dot_pos_of_parallel hx₀ hkax hj₀ hk hact hdet
      have e : dot (n k) (-b) = -dot (n k) b := by dsimp [dot]; ring
      linarith
  obtain ⟨ε, hε, hmem⟩ := exists_pos_of_eventually (eventually_mem_polygon hx inward)
  have hin := hξ _ hmem
  rw [add_sub_cancel_left, dot_smul_right] at hin
  have hξb : 0 ≤ dot ξ b := by
    have e : dot ξ (-b) = -dot ξ b := by dsimp [dot]; ring
    nlinarith
  refine ⟨dot ξ b / dot b b, div_nonneg hξb hbb.le, ?_⟩
  have hdet : ξ.1 * b.2 = ξ.2 * b.1 := det_eq_zero_of_tangent hξτ hbτ hτ
  have := smul_eq_of_det hdet
  rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hbb.ne', one_smul]

/-- Nonnegative multiples of an active normal lie in the normal cone. -/
theorem smul_mem_normalCone {p : ℕ} {n : Fin p → Coord} {c : Fin p → ℝ} {x : Coord} {j : Fin p}
    (hact : dot (n j) x = c j) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ • n j ∈ normalCone (polygon n c) x := by
  intro y hy
  rw [dot_smul_left, dot_sub_right, hact]
  exact mul_nonpos_of_nonneg_of_nonpos hμ (by linarith [hy j])

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate
