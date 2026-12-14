import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ShiftedTail
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Fixed-core comparison. Transporting a fixed core by the complement of a finite
native projector gives a weak energy floor from the native projection error on the original
core and a lower norm bound for the transport. The diagonal floor transfer then controls the
gap between the full space and its orthogonal tail. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

open Filter Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The image of the fixed core under `I - P_Zk`. -/
abbrev transportedCore (Zk C : Submodule ℝ E) [Zk.HasOrthogonalProjection] : Submodule ℝ E :=
  C.map Zkᗮ.starProjection.toLinearMap

/-- The part of the full comparison space orthogonal to the transported core. -/
abbrev fixedCoreTail (Zk C U : Submodule ℝ E) [Zk.HasOrthogonalProjection] : Submodule ℝ E :=
  (transportedCore Zk C)ᗮ ⊓ U

/-- On a transported vector the limiting native projection is the difference of the nested
native projections on the original vector. -/
theorem native_projection_transported (Zk Z : Submodule ℝ E) [Zk.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] (hZ : Zk ≤ Z) (v : E) :
    Z.starProjection (Zkᗮ.starProjection v) = Z.starProjection v - Zk.starProjection v := by
  rw [Zk.starProjection_orthogonal_val, map_sub,
    Z.starProjection_eq_self_iff.mpr (hZ (Zk.starProjection_apply_mem v))]

/-- A native projection error `ε` on the fixed core and a lower transport bound `a > 0`
give a missed weak energy fraction at most `(ε/a)^2` on the transported core. -/
theorem missed_energy_le_of_fixed_core (Zk Z C : Submodule ℝ E)
    [Zk.HasOrthogonalProjection] [Z.HasOrthogonalProjection] (hZ : Zk ≤ Z)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (htransport : ∀ v ∈ C, a * ‖v‖ ≤ ‖Zkᗮ.starProjection v‖)
    (herror : ∀ v ∈ C, ‖Z.starProjection v - Zk.starProjection v‖ ≤ ε * ‖v‖)
    {x : E} (hx : x ∈ transportedCore Zk C) :
    ‖x‖ ^ 2 - ‖Zᗮ.starProjection x‖ ^ 2 ≤ (ε / a) ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
  change ‖Zkᗮ.starProjection v‖ ^ 2 - ‖Zᗮ.starProjection (Zkᗮ.starProjection v)‖ ^ 2 ≤
    (ε / a) ^ 2 * ‖Zkᗮ.starProjection v‖ ^ 2
  have hscale := mul_le_mul_of_nonneg_left (htransport v hv) (div_nonneg hε ha.le)
  rw [← mul_assoc, div_mul_cancel₀ _ ha.ne'] at hscale
  have hnorm : ‖Z.starProjection (Zkᗮ.starProjection v)‖ ≤ (ε / a) * ‖Zkᗮ.starProjection v‖ := by
    rw [native_projection_transported Zk Z hZ]
    exact (herror v hv).trans hscale
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hsquare
  linarith [Z.norm_sq_eq_add_norm_sq_starProjection (Zkᗮ.starProjection v)]

/-- The greatest projection energy floor at most one. In a nonzero space it is the
infimum of the Rayleigh quotients, which are all at most one. The zero space has floor one. -/
def projectionEnergyFloor (X V : Submodule ℝ E) [X.HasOrthogonalProjection] : ℝ :=
  sInf (insert 1 ((fun x : E => ‖X.starProjection x‖ ^ 2 / ‖x‖ ^ 2) '' {x | x ∈ V ∧ x ≠ 0}))

/-- On a nonzero comparison space the floor is the infimum over its nonzero vectors. -/
theorem projectionEnergyFloor_eq_sInf (X V : Submodule ℝ E) [X.HasOrthogonalProjection]
    (hV : V ≠ ⊥) : projectionEnergyFloor X V =
      sInf ((fun x : E => ‖X.starProjection x‖ ^ 2 / ‖x‖ ^ 2) '' {x | x ∈ V ∧ x ≠ 0}) := by
  let quotients := (fun x : E => ‖X.starProjection x‖ ^ 2 / ‖x‖ ^ 2) '' {x | x ∈ V ∧ x ≠ 0}
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hquot : ‖X.starProjection v‖ ^ 2 / ‖v‖ ^ 2 ∈ quotients := ⟨v, ⟨hv, hv0⟩, rfl⟩
  have hbelow : BddBelow quotients := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  change sInf (insert 1 quotients) = sInf quotients
  rw [csInf_insert hbelow ⟨_, hquot⟩]
  exact inf_eq_right.mpr ((csInf_le hbelow hquot).trans
    ((div_le_one₀ (by positivity)).mpr (norm_sq_projection_le X v)))

theorem le_projectionEnergyFloor_iff (X V : Submodule ℝ E) [X.HasOrthogonalProjection]
    {b : ℝ} : b ≤ projectionEnergyFloor X V ↔
      b ≤ 1 ∧ ∀ x ∈ V, b * ‖x‖ ^ 2 ≤ ‖X.starProjection x‖ ^ 2 := by
  unfold projectionEnergyFloor
  rw [le_csInf_iff]
  · simp only [Set.forall_mem_insert, Set.forall_mem_image, Set.mem_setOf_eq]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · exact (le_div_iff₀ (by positivity)).mp (h ⟨hx, hx0⟩)
    · exact fun h x hx => (le_div_iff₀ (by have := hx.2; positivity)).mpr (h x hx.1)
  · refine ⟨0, ?_⟩
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl | ⟨x, _, rfl⟩
    · exact zero_le_one
    · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact ⟨1, Set.mem_insert _ _⟩

/-- The best tail floor exceeds the best floor on the orthogonal span by at most the
transported core's missed weak energy fraction. -/
theorem fixed_core_span_gap_le (Zk Z C H : Submodule ℝ E)
    [Zk.HasOrthogonalProjection] [Z.HasOrthogonalProjection] (hZ : Zk ≤ Z)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (htransport : ∀ v ∈ C, a * ‖v‖ ≤ ‖Zkᗮ.starProjection v‖)
    (herror : ∀ v ∈ C, ‖Z.starProjection v - Zk.starProjection v‖ ≤ ε * ‖v‖)
    (horth : ∀ x ∈ transportedCore Zk C, ∀ y ∈ H, inner ℝ x y = 0) :
    let gap := projectionEnergyFloor Zᗮ H - projectionEnergyFloor Zᗮ (transportedCore Zk C ⊔ H)
    0 ≤ gap ∧ gap ≤ (ε / a) ^ 2 := by
  dsimp only
  have htail := (le_projectionEnergyFloor_iff Zᗮ H).mp le_rfl
  have hspan := (le_projectionEnergyFloor_iff Zᗮ (transportedCore Zk C ⊔ H)).mp le_rfl
  refine ⟨sub_nonneg.mpr ?_, sub_le_comm.mp ?_⟩
  · exact (le_projectionEnergyFloor_iff Zᗮ H).mpr
      ⟨hspan.1, floor_tail_of_sup Zᗮ (transportedCore Zk C) H hspan.2⟩
  · refine (le_projectionEnergyFloor_iff Zᗮ (transportedCore Zk C ⊔ H)).mpr ⟨?_, ?_⟩
    · linarith [htail.1, sq_nonneg (ε / a)]
    · refine floor_sup_of_core_defect Zᗮ (transportedCore Zk C) H horth
        (sq_nonneg (ε / a)) htail.1 (fun x hx => ?_) htail.2
      have hmissed := missed_energy_le_of_fixed_core Zk Z C hZ ha hε htransport herror hx
      linarith

/-- The quantitative tail/full comparison when the transported core lies in the full space. -/
theorem fixed_core_tail_gap_le (Zk Z C U : Submodule ℝ E)
    [Zk.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
    [(transportedCore Zk C).HasOrthogonalProjection] (hZ : Zk ≤ Z)
    (hcore : transportedCore Zk C ≤ U) {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (htransport : ∀ v ∈ C, a * ‖v‖ ≤ ‖Zkᗮ.starProjection v‖)
    (herror : ∀ v ∈ C, ‖Z.starProjection v - Zk.starProjection v‖ ≤ ε * ‖v‖) :
    let gap := projectionEnergyFloor Zᗮ (fixedCoreTail Zk C U) - projectionEnergyFloor Zᗮ U
    0 ≤ gap ∧ gap ≤ (ε / a) ^ 2 := by
  have horth (x : E) (hx : x ∈ transportedCore Zk C) (y : E) (hy : y ∈ fixedCoreTail Zk C U) :
      inner ℝ x y = 0 := (Submodule.mem_orthogonal _ _).mp hy.1 x hx
  have h := fixed_core_span_gap_le Zk Z C (fixedCoreTail Zk C U) hZ ha hε htransport herror horth
  simpa only [fixedCoreTail, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hcore] using h

/-- A vanishing restricted native projection error makes the tail/full gap tend to zero
under one positive lower transport bound for the whole sequence. -/
theorem fixed_core_tail_gap_tendsto_zero (Z C : Submodule ℝ E) (Zk U : ℕ → Submodule ℝ E)
    [Z.HasOrthogonalProjection] [∀ k, (Zk k).HasOrthogonalProjection]
    [∀ k, (transportedCore (Zk k) C).HasOrthogonalProjection]
    (hZ : ∀ k, Zk k ≤ Z) (hcore : ∀ k, transportedCore (Zk k) C ≤ U k)
    {a : ℝ} (ha : 0 < a) {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (htransport : ∀ k, ∀ v ∈ C, a * ‖v‖ ≤ ‖(Zk k)ᗮ.starProjection v‖)
    (herror : ∀ k, ∀ v ∈ C, ‖Z.starProjection v - (Zk k).starProjection v‖ ≤ ε k * ‖v‖) :
    Tendsto (fun k => projectionEnergyFloor Zᗮ (fixedCoreTail (Zk k) C (U k)) -
      projectionEnergyFloor Zᗮ (U k)) atTop (𝓝 0) := by
  have hgap k := fixed_core_tail_gap_le (Zk k) Z C (U k) (hZ k) (hcore k) ha (hε k)
    (htransport k) (herror k)
  have hzero : Tendsto (fun k => (ε k / a) ^ 2) atTop (𝓝 0) := by
    simpa using (hε0.div_const a).pow 2
  exact tendsto_const_nhds.squeeze hzero (fun k => (hgap k).1) (fun k => (hgap k).2)

/-- A finite orthonormal basis turns strong convergence of the nested native projections into
a uniform error on the fixed finite-dimensional core. -/
theorem exists_restricted_native_error_tendsto_zero [CompleteSpace E] (Z C : Submodule ℝ E)
    [Z.HasOrthogonalProjection] [FiniteDimensional ℝ C] (Zk : ℕ → Submodule ℝ E)
    [∀ k, (Zk k).HasOrthogonalProjection] (hmono : Monotone Zk)
    (hdense : (⨆ k, Zk k).topologicalClosure = Z) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ k, ∀ v ∈ C, ‖Z.starProjection v - (Zk k).starProjection v‖ ≤ ε k * ‖v‖ := by
  subst Z
  let Z := (⨆ k, Zk k).topologicalClosure
  let difference (k : ℕ) : C →L[ℝ] E := (Z.starProjection - (Zk k).starProjection).comp C.subtypeL
  let b := stdOrthonormalBasis ℝ C
  let ε (k : ℕ) := ∑ i, ‖difference k (b i)‖
  refine ⟨ε, fun k => Finset.sum_nonneg fun i _ => norm_nonneg _, ?_, ?_⟩
  · have hdiff (i : Fin (Module.finrank ℝ C)) :
        Tendsto (fun k => ‖difference k (b i)‖) atTop (𝓝 0) := by
      have hp := Submodule.starProjection_tendsto_closure_iSup Zk hmono (b i : E)
      have hc : Tendsto (fun _ : ℕ => Z.starProjection (b i : E)) atTop
          (𝓝 (Z.starProjection (b i : E))) := tendsto_const_nhds
      simpa [difference, Z] using (hc.sub hp).norm
    simpa [ε] using tendsto_finsetSum Finset.univ (fun i _ => hdiff i)
  · intro k v hv
    let w : C := ⟨v, hv⟩
    change ‖difference k w‖ ≤ ε k * ‖w‖
    calc
      ‖difference k w‖ = ‖∑ i, inner ℝ (b i) w • difference k (b i)‖ := by
        nth_rw 1 [← b.sum_repr' w]
        simp only [map_sum, map_smul]
      _ ≤ ∑ i, ‖inner ℝ (b i) w • difference k (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖difference k (b i)‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by
          simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (𝕜 := ℝ) (b i) w)
          (norm_nonneg _)
      _ = ε k * ‖w‖ := (Finset.sum_mul _ _ _).symm

/-- Monotone native spaces dense in `Z` give a vanishing tail/full gap on a fixed
finite-dimensional core with a uniform positive lower transport bound. -/
theorem fixed_core_tail_gap_tendsto_zero_of_native_density [CompleteSpace E]
    (Z C : Submodule ℝ E) [Z.HasOrthogonalProjection] [FiniteDimensional ℝ C]
    (Zk U : ℕ → Submodule ℝ E) [∀ k, (Zk k).HasOrthogonalProjection]
    (hmono : Monotone Zk) (hdense : (⨆ k, Zk k).topologicalClosure = Z)
    (hcore : ∀ k, transportedCore (Zk k) C ≤ U k) {a : ℝ} (ha : 0 < a)
    (htransport : ∀ k, ∀ v ∈ C, a * ‖v‖ ≤ ‖(Zk k)ᗮ.starProjection v‖) :
    Tendsto (fun k => projectionEnergyFloor Zᗮ (fixedCoreTail (Zk k) C (U k)) -
      projectionEnergyFloor Zᗮ (U k)) atTop (𝓝 0) := by
  have hZ (k : ℕ) : Zk k ≤ Z := hdense ▸ (le_iSup Zk k).trans (iSup Zk).le_topologicalClosure
  obtain ⟨ε, hε, hε0, herror⟩ := exists_restricted_native_error_tendsto_zero Z C Zk hmono hdense
  exact fixed_core_tail_gap_tendsto_zero Z C Zk U hZ hcore ha hε hε0 htransport herror

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
