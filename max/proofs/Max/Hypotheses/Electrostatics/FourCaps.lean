import Max.Hypotheses.Electrostatics.LevelBarrier
import Max.Hypotheses.Electrostatics.FourCapsGeometry

/-! # Four components from three positive sources

Each source meridian crosses the low latitude between the north pole and
a high satellite. The same interval of values therefore occurs in all four
regions. Continuous margins separate the regions even in the closed
superlevel set. This argument gives a lower bound on connected components
without any regular-value hypothesis or classification of critical points.
-/

namespace Max.Hypotheses.Electrostatics.FourCaps

set_option autoImplicit false
noncomputable section

def meridian (i : Fin 3) (z : ℝ) : Point :=
  Real.sqrt (1 - z ^ 2) • direction i + z • north

theorem meridian_height (i : Fin 3) (z : ℝ) : height (meridian i z) = z := by
  rw [height, meridian, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_comm (direction i), orthogonal, north_sq]
  ring

theorem meridian_projection (i j : Fin 3) (z : ℝ) :
    projection (meridian i z) j = Real.sqrt (1 - z ^ 2) * (if j = i then 1 else -1 / 2) := by
  rw [projection, meridian, inner_add_right, inner_smul_right, inner_smul_right,
    orthogonal, direction_inner, mul_zero, add_zero]

theorem meridian_sphere (i : Fin 3) {z : ℝ} (hz : z ∈ Set.Icc (63 / 65 : ℝ) 1) :
    meridian i z ∈ Metric.sphere 0 1 := by
  have h : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    ← real_inner_self_eq_norm_sq]
  unfold meridian
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change _ * projection (meridian i z) i + z * height (meridian i z) = _
  rw [meridian_projection, meridian_height, if_pos rfl, mul_one, ← sq, Real.sq_sqrt h]
  ring

theorem north_value : value north = 24 := by
  have e : Real.sqrt (1 / 4) = 1 / 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [value_eq north 0]
  simp only [height, projection, north_sq, orthogonal, kernel]
  norm_num [e]

theorem satellite_value (i : Fin 3) : 24 < value (meridian i (63 / 65)) := by
  have h₁ : i + 1 ≠ i := by fin_cases i <;> decide
  have h₂ : i + 2 ≠ i := by fin_cases i <;> decide
  have e : Real.sqrt (1 - (63 / 65) ^ 2) = 16 / 65 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have l : 13 < kernel (47 / 260) := lt_kernel (by norm_num) (by norm_num)
  have h : 11 / 2 < kernel (83 / 260) := lt_kernel (by norm_num) (by norm_num)
  rw [value_eq _ i]
  simp only [meridian_height, meridian_projection, if_neg h₁, if_neg h₂, e]
  norm_num
  linarith

/-- Every intermediate height of the profile, up to and including 24,
is attained in every one of the four open regions. -/
theorem attained {t : ℝ} (ht : t ∈ Set.Icc level 24) (a : Option (Fin 3)) :
    ∃ p ∈ Metric.sphere (0 : Point) 1, value p = t ∧ 0 < margin a p := by
  have cont (i : Fin 3) : ContinuousOn (value ∘ meridian i) (Set.Icc (63 / 65) 1) :=
    value_continuous.comp (by unfold meridian; fun_prop) (fun _ h => meridian_sphere i h)
  have low (i : Fin 3) : value (meridian i latitude) < t :=
    (low_latitude (meridian_sphere i (by norm_num [latitude])) (meridian_height i _)).trans_le ht.1
  cases a with
  | none =>
    have high : t ≤ value (meridian 0 1) := by
      simpa [meridian, north_value] using ht.2
    have le : latitude ≤ 1 := by norm_num [latitude]
    have sub : Set.Icc latitude 1 ⊆ Set.Icc (63 / 65 : ℝ) 1 :=
      Set.Icc_subset_Icc (by norm_num [latitude]) le_rfl
    obtain ⟨z, hz, eq⟩ := intermediate_value_Icc le ((cont 0).mono sub)
      (show t ∈ Set.Icc _ _ from ⟨(low 0).le, high⟩)
    refine ⟨_, meridian_sphere 0 (sub hz), eq, ?_⟩
    rw [margin, meridian_height, sub_pos]
    exact hz.1.lt_of_ne fun e => (low 0).ne (e.symm ▸ eq)
  | some i =>
    have high : t ≤ value (meridian i (63 / 65)) := ht.2.trans (satellite_value i).le
    have le : 63 / 65 ≤ latitude := by norm_num [latitude]
    have sub : Set.Icc (63 / 65) latitude ⊆ Set.Icc (63 / 65 : ℝ) 1 :=
      Set.Icc_subset_Icc le_rfl (by norm_num [latitude])
    obtain ⟨z, hz, eq⟩ := intermediate_value_Icc' le ((cont i).mono sub)
      (show t ∈ Set.Icc _ _ from ⟨(low i).le, high⟩)
    refine ⟨_, meridian_sphere i (sub hz), eq, sector_iff.mpr ⟨?_, ?_⟩⟩
    · rw [meridian_height]
      exact hz.2.lt_of_ne fun e => (low i).ne (e ▸ eq)
    intro j ne
    have pos : 0 < Real.sqrt (1 - z ^ 2) := by
      apply Real.sqrt_pos.mpr
      have lt : z < 1 := hz.2.trans_lt (by norm_num [latitude])
      nlinarith [hz.1]
    rw [meridian_projection, meridian_projection, if_neg ne, if_pos rfl]
    linarith

export LevelBarrier (separated_components)

/-- An arbitrary collection of levels above the barriers, meeting the
common interval, still has at least four connected components on the sphere. -/
theorem four_components {S : Set ℝ} (above : S ⊆ Set.Ici level)
    (hit : (S ∩ Set.Icc level 24).Nonempty) :
    Nonempty (Fin 4 ↪ ConnectedComponents {p : Point // p ∈ Metric.sphere 0 1 ∧ value p ∈ S}) := by
  obtain ⟨t, ht, ht'⟩ := hit
  obtain ⟨e⟩ := LevelBarrier.components (domain := Metric.sphere (0 : Point) 1)
    (P := fun p => value p ∈ S) margin (fun i => (margin_continuous i).continuousOn)
    (fun i => by
      obtain ⟨p, hp, eq, pos⟩ := attained ht' i
      exact ⟨p, hp, eq.symm ▸ ht, pos⟩)
    (fun h h' => disjoint h h')
    (fun i _ hp hs h => (low_boundary hp i h).not_ge (above hs))
  exact ⟨(finSuccEquiv 3).toEmbedding.trans e⟩

theorem four_level_components :
    Nonempty (Fin 4 ↪ ConnectedComponents {p : Point // p ∈ Metric.sphere 0 1 ∧ value p = level}) :=
  four_components (S := {level}) (by simp) ⟨level, rfl, le_rfl, by norm_num [level]⟩

theorem four_superlevel_components :
    Nonempty (Fin 4 ↪ ConnectedComponents {p : Point // p ∈ Metric.sphere 0 1 ∧ level < value p}) :=
  four_components (S := Set.Ioi level) Set.Ioi_subset_Ici_self
    ⟨24, by norm_num [level], by norm_num [level], le_rfl⟩

/-- Compactness in each closed region produces four distinct local maxima
on the sphere. Each has value at least 24. -/
theorem four_local_maxima :
    Nonempty (Fin 4 ↪ {p : Point // p ∈ Metric.sphere 0 1 ∧
      24 ≤ value p ∧ IsLocalMaxOn value (Metric.sphere 0 1) p}) := by
  have lt : level < 24 := by norm_num [level]
  have find (i : Option (Fin 3)) :
      ∃ p ∈ Metric.sphere (0 : Point) 1, 24 ≤ value p ∧
        IsLocalMaxOn value (Metric.sphere 0 1) p ∧ 0 < margin i p := by
    obtain ⟨q, hq, eq, pos⟩ := attained ⟨lt.le, le_rfl⟩ i
    have compact := (isCompact_sphere (0 : Point) 1).inter_right
      (isClosed_le (continuous_const (y := 0)) (margin_continuous i))
    obtain ⟨p, hp, hmax⟩ := compact.exists_isMaxOn ⟨q, hq, pos.le⟩
      (value_continuous.mono Set.inter_subset_left)
    have high : 24 ≤ value p := eq.symm.le.trans (hmax (show q ∈ _ from ⟨hq, pos.le⟩))
    have interior : 0 < margin i p := lt_of_le_of_ne hp.2 fun h =>
      (low_boundary hp.1 i h.symm).not_ge (lt.le.trans high)
    refine ⟨p, hp.1, high, ?_, interior⟩
    have openRegion := (isOpen_lt continuous_const (margin_continuous i)).mem_nhds interior
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds openRegion] with x hx h
    exact hmax ⟨hx, le_of_lt h⟩
  choose p hp high loc pos using find
  refine ⟨(finSuccEquiv 3).toEmbedding.trans ⟨fun i => ⟨p i, hp i, high i, loc i⟩, ?_⟩⟩
  intro i j eq
  have e : p i = p j := congrArg Subtype.val eq
  exact disjoint (pos i) (e.symm ▸ pos j)

end
end Max.Hypotheses.Electrostatics.FourCaps
