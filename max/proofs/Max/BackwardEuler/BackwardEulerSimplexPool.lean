import Max.BackwardEuler.BackwardEulerMomentRadius
import Max.BackwardEuler.BackwardEulerSimplexApex
import Max.BackwardEuler.BackwardEulerSimplexAvoidance
import Max.BackwardEuler.BackwardEulerSimplexPoolReduction
import Max.BackwardEuler.BackwardEulerSimplexRounding
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Near-endpoint apex selection from a thick moment pool -/

namespace Max.LossRelative

open Set Metric
open scoped InnerProductSpace Pointwise

set_option autoImplicit false
noncomputable section

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A ball in the moment hull gives room for a near-one endpoint grid. -/
theorem endpoint_window_of_moment_ball {m D : ℕ} {degree : Fin m → ℕ}
    (i : Fin m) (highest : degree i = D) (hD : 0 < D) {b α : ℝ} (hb : 0 ≤ b)
    (hbOne : b ≤ 1) (hα : 0 < α) {a : E m}
    (ball : closedBall a α ⊆ eulerPowerMomentHull b degree) :
    b ≤ 1 - α / (2 * (D : ℝ)) ∧ α ≤ 1 := by
  let e : E m := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have plus : a + α • e ∈ closedBall a α := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, Real.norm_eq_abs,
      abs_of_pos hα, mul_one]
  have minus : a - α • e ∈ closedBall a α := by
    rw [mem_closedBall, dist_eq_norm, show a - α • e - a = -(α • e) by abel, norm_neg, norm_smul, he,
      Real.norm_eq_abs, abs_of_pos hα, mul_one]
  let proj : E m →ₗ[ℝ] ℝ := EuclideanSpace.projₗ i
  have hupper : eulerPowerMomentHull b degree ⊆ { y | proj y ≤ 1 } := by
    apply convexHull_min _ (convex_halfSpace_le proj.isLinear 1)
    rintro _ ⟨x, hx, rfl⟩
    change x ^ degree i ≤ 1
    exact pow_le_one₀ (hb.trans hx.1) hx.2
  have hlower : eulerPowerMomentHull b degree ⊆ { y | b ^ D ≤ proj y } := by
    apply convexHull_min _ (convex_halfSpace_ge proj.isLinear (b ^ D))
    rintro _ ⟨x, hx, rfl⟩
    change b ^ D ≤ x ^ degree i
    rw [highest]
    exact pow_le_pow_left₀ hb hx.1 _
  have upper : a i + α ≤ 1 := by
    simpa [proj, e, PiLp.smul_apply] using hupper (ball plus)
  have lower : b ^ D ≤ a i - α := by
    simpa [proj, e, PiLp.smul_apply] using hlower (ball minus)
  have width : 2 * α ≤ 1 - b ^ D := by linarith only [upper, lower]
  have powDiff := abs_pow_sub_pow_le (1 : ℝ) b D
  rw [one_pow, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hb hbOne)),
    abs_of_nonneg (sub_nonneg.mpr hbOne), abs_one, abs_of_nonneg hb, max_eq_left hbOne,
    one_pow, mul_one] at powDiff
  have positive : 0 < (2 * (D : ℝ)) := by exact mul_pos (by norm_num) (Nat.cast_pos.mpr hD)
  constructor
  · rw [le_sub_comm, div_le_iff₀ positive]
    nlinarith only [width, powDiff, mul_nonneg (sub_nonneg.mpr hbOne) (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  · linarith only [width, pow_nonneg hb D]

private theorem span_has_unit_normal {m : ℕ} {s : Finset (E m)} (small : s.card < m) :
    ∃ u : E m, ‖u‖ = 1 ∧ u ∈ (Submodule.span ℝ (s : Set (E m)))ᗮ := by
  let V := Submodule.span ℝ (s : Set (E m))
  have proper : V ≠ ⊤ := by
    intro top
    have dim : Module.finrank ℝ V = m := by rw [top, finrank_top, finrank_euclideanSpace_fin]
    have bound : Module.finrank ℝ V ≤ s.card := finrank_span_finset_le_card s
    rw [dim] at bound
    exact (not_le_of_gt small) bound
  obtain ⟨u, hu, hu0⟩ := Vᗮ.ne_bot_iff.mp (fun h => proper (Submodule.orthogonal_eq_bot_iff.mp h))
  use ‖u‖⁻¹ • u
  have pos := norm_pos_iff.mpr hu0
  exact ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
    inv_mul_cancel₀ pos.ne'], Vᗮ.smul_mem _ hu⟩

private theorem clearance_from_normal {m : ℕ} {V : Submodule ℝ (E m)} {z u : E m}
    (unit : ‖u‖ = 1) (orth : u ∈ Vᗮ) :
    |⟪u, z⟫_ℝ| ≤ infDist z (V : Set (E m)) := by
  refine (le_infDist ⟨0, V.zero_mem⟩).mpr fun y hy => ?_
  have line : ⟪u, z - y⟫_ℝ = ⟪u, z⟫_ℝ := by
    rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hy orth, sub_zero]
  simpa only [dist_eq_norm, line, unit, one_mul] using abs_real_inner_le_norm u (z - y)

private theorem col_dist_le {m : ℕ} (degree : Fin m → ℕ) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    ‖simplexMomentColumn degree x - simplexMomentColumn degree y‖ ≤ Real.sqrt m := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      change (x ^ degree i - y ^ degree i) ^ 2 ≤ 1
      have hx0 := pow_nonneg hx.1 (degree i)
      have hy0 := pow_nonneg hy.1 (degree i)
      have hx1 : x ^ degree i ≤ 1 := pow_le_one₀ hx.1 hx.2
      have hy1 : y ^ degree i ≤ 1 := pow_le_one₀ hy.1 hy.2
      have close : |x ^ degree i - y ^ degree i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs]
      simpa only [one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) close 2
    _ = _ := by simp

/-- A thick finite pool admits a full simplex with one fresh node. The count
of translated ridge spans controls only the apex grid and clearance. -/
theorem exists_conditioned_simplex_of_moment_pool {m D H : ℕ} (hm : 2 ≤ m)
    (hD : 0 < D) (hH : 0 < H) (degree : Fin m → ℕ) (positive : ∀ i, 0 < degree i)
    (ascending : StrictMono degree) (bounded : ∀ i, degree i ≤ D)
    {b α τ : ℝ} (hb : 0 ≤ b) (hα : 0 < α) (hτ : 0 < τ) (width : b ≤ 1 - τ)
    (endpoint : τ ≤ 1 / (2 * (D : ℝ))) (a : E m) (pool : Finset ℝ)
    (support : ∀ x ∈ pool, x ∈ Icc b 1) (count : pool.card.choose (m - 1) ≤ H)
    (ball : closedBall a α ⊆ convexHull ℝ (simplexMomentColumn degree '' (pool : Set ℝ))) :
    let h := τ / ((m * H : ℕ) : ℝ)
    let radius := min α (α * endpointGridClearance m h / Real.sqrt m)
    ∃ (x : ℝ) (nodes : Finset ℝ), x ∉ pool ∧ x ∈ nodes ∧ nodes.erase x ⊆ pool ∧
      nodes.card = m + 1 ∧ (∀ y ∈ nodes, y ∈ Icc b 1) ∧
      closedBall a radius ⊆ convexHull ℝ (simplexMomentColumn degree '' (nodes : Set ℝ)) := by
  classical
  dsimp only
  let center := AffineEquiv.constVAdd ℝ (E m) (-a)
  let p := center ∘ simplexMomentColumn degree
  let points := pool.image p
  let ridges := points.powersetCard (m - 1)
  have asDiff (y : E m) : center y = y - a := by
    change -a + y = y - a
    abel
  have centerHull (s : Finset ℝ) :
      center '' convexHull ℝ (simplexMomentColumn degree '' (s : Set ℝ)) =
        convexHull ℝ (p '' (s : Set ℝ)) := by
    change center.toAffineMap '' convexHull ℝ _ = _
    rw [center.toAffineMap.image_convexHull, ← image_comp]
    rfl
  have centered : Metric.ball (0 : E m) α ⊆ convexHull ℝ (points : Set (E m)) := by
    rw [Finset.coe_image, ← centerHull]
    intro y hy
    refine ⟨a + y, ball ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_comm a y, add_sub_cancel_right]
      exact (mem_ball_zero_iff.mp hy).le
    · rw [asDiff, add_comm a y, add_sub_cancel_right]
  let h := τ / ((m * H : ℕ) : ℝ)
  let δ := endpointGridClearance m h
  have hpos : 0 < h := div_pos hτ (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hH))
  have size : ridges.card ≤ H := by
    rw [Finset.card_powersetCard]
    exact (Nat.choose_le_choose _ Finset.card_image_le).trans count
  have normalExists (s : Finset (E m)) (hs : s ∈ ridges) :
      ∃ u : E m, ‖u‖ = 1 ∧ u ∈ (Submodule.span ℝ (s : Set (E m)))ᗮ := by
    apply span_has_unit_normal
    rw [(Finset.mem_powersetCard.mp hs).2]
    omega
  choose pickNormal pickNorm pickOrth using normalExists
  let normal (s : Finset (E m)) := if hs : s ∈ ridges then pickNormal s hs else 0
  have unit (s : Finset (E m)) (hs : s ∈ ridges) : ‖normal s‖ = 1 := by
    simpa only [normal, dif_pos hs] using pickNorm s hs
  have orth (s : Finset (E m)) (hs : s ∈ ridges) :
      normal s ∈ (Submodule.span ℝ (s : Set (E m)))ᗮ := by
    simpa only [normal, dif_pos hs] using pickOrth s hs
  obtain ⟨x, hx, _, clear⟩ := exists_endpointGrid_point_of_unit_normals_in_window
    (show 0 < m by omega) hD hH positive ascending bounded hτ endpoint ridges size a normal unit
  have xWindow : x ∈ Icc b 1 := ⟨width.trans hx.1, hx.2⟩
  have clearance (s : Finset (E m)) (ss : s ⊆ points) (sc : s.card = m - 1) :
      δ < infDist (p x) (Submodule.span ℝ (s : Set (E m))) := by
    have hs : s ∈ ridges := Finset.mem_powersetCard.mpr ⟨ss, sc⟩
    have bound : δ < |⟪normal s, p x⟫_ℝ| := by
      simpa only [p, Function.comp_apply, asDiff, simplexMomentColumn] using clear s hs
    exact bound.trans_le (clearance_from_normal (unit s hs) (orth s hs))
  have away (v : E m) (hv : v ∈ points) : dist (p x) v ≤ Real.sqrt m := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rw [dist_eq_norm]
    simp only [p, Function.comp_apply, asDiff, sub_sub_sub_cancel_right]
    exact col_dist_le degree ⟨hb.trans xWindow.1, xWindow.2⟩
      ⟨hb.trans (support y hy).1, (support y hy).2⟩
  obtain ⟨base, subpool, baseCard, _, simplex⟩ :=
    Max.BackwardEulerSimplexApex.exists_conditioned_simplex (by rwa [finrank_euclideanSpace_fin])
      hα (endpointGridClearance_pos hpos) centered away (fun s hs hc _ =>
        clearance s hs (by simpa only [finrank_euclideanSpace_fin] using hc))
  have fresh : x ∉ pool := by
    intro hxPool
    have xp : p x ∈ points := Finset.mem_image_of_mem _ hxPool
    have dim : m ≤ points.card := by
      have cards := Finset.card_le_card subpool
      rwa [baseCard, finrank_euclideanSpace_fin] at cards
    obtain ⟨s, ss, sc⟩ := Finset.exists_subset_card_eq
      (s := points.erase (p x)) (n := m - 2) (by
        rw [Finset.card_erase_of_mem xp]
        omega)
    have sd : (insert (p x) s).card = m - 1 := by
      rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (ss h)).1 rfl), sc]
      omega
    have sub : insert (p x) s ⊆ points := Finset.insert_subset xp (ss.trans (Finset.erase_subset _ _))
    have h := clearance _ sub sd
    rw [infDist_zero_of_mem (Submodule.subset_span (Finset.mem_insert_self _ _))] at h
    exact (not_lt_of_ge (endpointGridClearance_pos hpos).le) h
  have preimage (v : (base : Set (E m))) : ∃ y ∈ pool, p y = (v : E m) :=
    Finset.mem_image.mp (subpool v.property)
  choose node nodeMem nodeValue using preimage
  let embed : (base : Set (E m)) ↪ ℝ := ⟨node, fun v w eq => Subtype.ext (by
    rw [← nodeValue v, ← nodeValue w, eq])⟩
  let baseNodes := Finset.univ.map embed
  have baseSupport : baseNodes ⊆ pool := by
    intro y hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy
    exact nodeMem v
  have imageBase : p '' (baseNodes : Set ℝ) = (base : Set (E m)) := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hy
      exact (nodeValue w).symm ▸ w.property
    · intro hv
      exact ⟨node ⟨v, hv⟩, Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩, nodeValue ⟨v, hv⟩⟩
  let nodes := insert x baseNodes
  have notBase : x ∉ baseNodes := fun hxBase => fresh (baseSupport hxBase)
  have newImage : p '' (nodes : Set ℝ) = insert (p x) (base : Set (E m)) := by
    rw [Finset.coe_insert, image_insert_eq, imageBase]
  refine ⟨x, nodes, fresh, Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.erase_insert notBase]
    exact baseSupport
  · rw [Finset.card_insert_of_notMem notBase, Finset.card_map, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, baseCard,
      finrank_euclideanSpace_fin]
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact xWindow
    · exact support y (baseSupport hy)
  · intro y hy
    have near : center y ∈ closedBall (0 : E m) (min α (α * δ / Real.sqrt m)) := by
      rw [mem_closedBall_zero_iff, asDiff]
      exact (mem_closedBall.mp hy : dist y a ≤ _)
    have h := simplex near
    rw [← newImage, ← centerHull] at h
    obtain ⟨w, hw, eq⟩ := h
    exact (center.injective eq) ▸ hw

private def poolLimit (m : ℕ) : ℕ := 2 * m * (m + 1)

private theorem poolHyperplaneCount_pos (m : ℕ) : 0 < (poolLimit m).choose (m - 1) := by
  apply Nat.choose_pos
  unfold poolLimit
  have count : m ≤ 2 * m * (m + 1) := by
    calc
      m = 1 * m * 1 := by simp
      _ ≤ 2 * m * (m + 1) := by gcongr <;> omega
  exact (Nat.sub_le ..).trans count

private def gridSpacing (m D : ℕ) (ρ : ℝ) : ℝ :=
  ρ / (2 * (D : ℝ)) / ((m * (poolLimit m).choose (m - 1) : ℕ) : ℝ)

/-- The explicit radius retained after rounding the real sparse simplex. -/
def eulerSimplexRadius (m D : ℕ) (ρ : ℝ) : ℝ :=
  ρ * endpointGridClearance m (gridSpacing m D ρ) / (2 * (m : ℝ))

theorem eulerSimplexRadius_pos {m D : ℕ} (hm : 0 < m) (hD : 0 < D) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < eulerSimplexRadius m D ρ := by
  have spacing : 0 < gridSpacing m D ρ := by
    unfold gridSpacing
    exact div_pos (div_pos hρ (by positivity)) (Nat.cast_pos.mpr (Nat.mul_pos hm (poolHyperplaneCount_pos m)))
  exact div_pos (mul_pos hρ (endpointGridClearance_pos spacing)) (by positivity)

/-- A common grid fine enough to spend at most half the constructed radius. -/
def eulerSimplexGridExponent (m D : ℕ) (ρ : ℝ) : ℕ :=
  ⌈Real.logb 2 ((m : ℝ) * (D : ℝ) / eulerSimplexRadius m D ρ)⌉₊

private theorem eulerSimplexGridExponent_suffices {m D : ℕ} (hm : 0 < m) (hD : 0 < D)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (m : ℝ) * (D : ℝ) / 2 ^ eulerSimplexGridExponent m D ρ ≤ eulerSimplexRadius m D ρ := by
  have radius := eulerSimplexRadius_pos hm hD hρ
  have ratioPos : 0 < (m : ℝ) * (D : ℝ) / eulerSimplexRadius m D ρ := by positivity
  have le := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) ratioPos).mp
    (Nat.le_ceil (Real.logb 2 ((m : ℝ) * (D : ℝ) / eulerSimplexRadius m D ρ)))
  rw [Real.rpow_natCast] at le
  apply (div_le_iff₀ (show 0 < (2 : ℝ) ^ eulerSimplexGridExponent m D ρ by positivity)).mpr
  rw [mul_comm (eulerSimplexRadius m D ρ)]
  exact (div_le_iff₀ radius).mp le

private theorem exists_dyadic_simplex_of_small_moment_pool {m D q : ℕ} (hm : 2 ≤ m)
    (hD : 0 < D) (degree : Fin m → ℕ) (positive : ∀ i, 0 < degree i)
    (ascending : StrictMono degree) (bounded : ∀ i, degree i ≤ D) (last : ∃ i, degree i = D)
    {b ρ : ℝ} (hb : 0 ≤ b) (hbOne : b ≤ 1) (hρ : 0 < ρ) (a : E m)
    (fullBall : closedBall a ρ ⊆ eulerPowerMomentHull b degree) (pool : Finset ℝ)
    (support : ∀ x ∈ pool, x ∈ Icc b 1) (count : pool.card ≤ poolLimit m)
    (poolBall : closedBall a (ρ / Real.sqrt m) ⊆
      convexHull ℝ (simplexMomentColumn degree '' (pool : Set ℝ)))
    (budget : (m : ℝ) * (D : ℝ) / 2 ^ q ≤ eulerSimplexRadius m D ρ) :
    ∃ k : Fin (m + 1) → ℕ, StrictMono k ∧ (∀ j, k j ≤ 2 ^ q) ∧
      (∀ j, (k j : ℝ) / 2 ^ q ∈ Icc b 1) ∧
      closedBall a (eulerSimplexRadius m D ρ) ⊆
        convexHull ℝ (range fun j => simplexMomentColumn degree ((k j : ℝ) / 2 ^ q)) := by
  let H := (poolLimit m).choose (m - 1)
  let τ := ρ / (2 * (D : ℝ))
  let h := gridSpacing m D ρ
  let δ := endpointGridClearance m h
  let α := ρ / Real.sqrt m
  let η := eulerSimplexRadius m D ρ
  have hmPos : 0 < m := by omega
  have hH : 0 < H := poolHyperplaneCount_pos m
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hmReal : 0 < (m : ℝ) := Nat.cast_pos.mpr hmPos
  have rootPos : 0 < Real.sqrt m := Real.sqrt_pos.2 hmReal
  have rootOne : 1 ≤ Real.sqrt (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hmPos
    exact (by simpa using Real.sqrt_le_sqrt this)
  obtain ⟨i, hi⟩ := last
  obtain ⟨width, ρLe⟩ := endpoint_window_of_moment_ball i hi hD hb hbOne hρ fullBall
  have hden : 0 < (2 * (D : ℝ)) := by positivity
  have hτ : 0 < τ := div_pos hρ hden
  have endpoint : τ ≤ 1 / (2 * (D : ℝ)) := div_le_div_of_nonneg_right ρLe hden.le
  have hQ : 0 < ((m * H : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hmPos hH)
  have hpos : 0 < h := div_pos hτ hQ
  have hOne : h ≤ 1 := by
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hQ1 : (1 : ℝ) ≤ (m * H : ℕ) := by exact_mod_cast (Nat.mul_pos hmPos hH)
    have τOne : τ ≤ 1 := (div_le_one₀ hden).mpr (le_trans ρLe (by linarith only [hd]))
    exact (div_le_one₀ hQ).mpr (τOne.trans hQ1)
  have δpos : 0 < δ := endpointGridClearance_pos hpos
  have δle : δ ≤ 1 := endpointGridClearance_le_one hpos.le hOne
  have hα : 0 < α := div_pos hρ rootPos
  have hη : 0 < η := eulerSimplexRadius_pos hmPos hD hρ
  obtain ⟨_, nodes, _, _, _, card, nodeSupport, realBall⟩ :=
    exists_conditioned_simplex_of_moment_pool hm hD hH degree positive ascending bounded hb hα hτ width
      endpoint a pool support (Nat.choose_le_choose _ count) poolBall
  have side : α * δ / Real.sqrt m ≤ α := by
    exact (div_le_iff₀ rootPos).mpr (mul_le_mul_of_nonneg_left (δle.trans rootOne) hα.le)
  have radius : min α (α * δ / Real.sqrt m) = 2 * η := by
    rw [min_eq_right side]
    change ρ / Real.sqrt m * δ / Real.sqrt m = 2 * (ρ * δ / (2 * (m : ℝ)))
    rw [div_mul_eq_mul_div, div_div, Real.mul_self_sqrt hmReal.le]
    ring
  have seed : closedBall a (2 * η) ⊆
      convexHull ℝ (range (simplexMomentColumn degree ∘ nodes.orderEmbOfFin card)) := by
    rw [range_comp, Finset.range_orderEmbOfFin, ← radius]
    exact realBall
  exact exists_dyadic_simplex_of_moment_ball hmPos degree bounded hb hη a (nodes.orderEmbOfFin card)
    (nodes.orderEmbOfFin card).monotone (fun j => nodeSupport _ (nodes.orderEmbOfFin_mem card j))
    seed budget

/-- A certified raw ball suffices for a dyadic sparse-moment simplex at the
explicit radius and grid exponent. The target need not be an Euler target. -/
theorem exists_dyadic_simplex_of_moment_hull {m D : ℕ} (hm : 2 ≤ m)
    (hD : 0 < D) (degree : Fin m → ℕ) (positive : ∀ i, 0 < degree i)
    (ascending : StrictMono degree) (bounded : ∀ i, degree i ≤ D) (last : ∃ i, degree i = D)
    {b ρ : ℝ} (hb : 0 ≤ b) (hbOne : b ≤ 1) (hρ : 0 < ρ) (a : E m)
    (fullBall : closedBall a ρ ⊆ eulerPowerMomentHull b degree) :
    let q := eulerSimplexGridExponent m D ρ
    ∃ k : Fin (m + 1) → ℕ, StrictMono k ∧ (∀ j, k j ≤ 2 ^ q) ∧
      (∀ j, (k j : ℝ) / 2 ^ q ∈ Icc b 1) ∧
      closedBall a (eulerSimplexRadius m D ρ) ⊆
        convexHull ℝ (range fun j => simplexMomentColumn degree ((k j : ℝ) / 2 ^ q)) := by
  have hmPos : 0 < m := by omega
  obtain ⟨pool, support, count, poolBall⟩ :=
    exists_finite_parameter_pool_of_closedBall_subset_convexHull hmPos hρ
      (simplexMomentColumn degree) fullBall
  exact exists_dyadic_simplex_of_small_moment_pool hm hD degree positive ascending bounded last
    hb hbOne hρ a fullBall pool (fun x hx => support hx) count poolBall
    (eulerSimplexGridExponent_suffices hmPos hD hρ)

/-- A strictly improved cutoff supplies the input radius for the explicit
dyadic simplex of Euler power moments. -/
theorem exists_dyadic_euler_simplex_of_slack {m D : ℕ} (hm : 2 ≤ m)
    (hD : 0 < D) (degree : Fin m → ℕ) (positive : ∀ i, 0 < degree i)
    (ascending : StrictMono degree) (bounded : ∀ i, degree i ≤ D) (last : ∃ i, degree i = D)
    {γ b c Δ : ℝ} (hγ : 0 < γ) (hb : 0 ≤ b) (hΔ : 0 < Δ) (hc : c ≤ 1) (slack : b + Δ ≤ c)
    (improved : eulerPowerMomentVector γ degree ∈ eulerPowerMomentHull c degree) :
    let h := min (min Δ γ) (D : ℝ)⁻¹ / (2 * (m : ℝ))
    let ρ := (h / 4) ^ (2 * m) / (8 * γ * (m : ℝ) ^ 3 * (D : ℝ))
    let q := eulerSimplexGridExponent m D ρ
    ∃ k : Fin (m + 1) → ℕ, StrictMono k ∧ (∀ j, k j ≤ 2 ^ q) ∧
      (∀ j, (k j : ℝ) / 2 ^ q ∈ Icc b 1) ∧
      closedBall (eulerPowerMomentVector γ degree) (eulerSimplexRadius m D ρ) ⊆
        convexHull ℝ (range fun j => simplexMomentColumn degree ((k j : ℝ) / 2 ^ q)) := by
  dsimp only
  have hmPos : 0 < m := by omega
  have scale : 0 < min (min Δ γ) (D : ℝ)⁻¹ :=
    lt_min (lt_min hΔ hγ) (inv_pos.mpr (Nat.cast_pos.mpr hD))
  have ρpos : 0 < (min (min Δ γ) (D : ℝ)⁻¹ / (2 * (m : ℝ)) / 4) ^ (2 * m) /
      (8 * γ * (m : ℝ) ^ 3 * (D : ℝ)) := by positivity
  exact exists_dyadic_simplex_of_moment_hull hm hD degree positive ascending bounded last hb
    (by linarith only [hΔ, hc, slack]) ρpos _ (closedBall_subset_eulerPowerMomentHull_of_slack
      hγ hb hΔ hc slack hmPos degree positive bounded ascending.injective improved)

/-- info: 'Max.LossRelative.exists_dyadic_euler_simplex_of_slack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_dyadic_euler_simplex_of_slack

end
end Max.LossRelative
