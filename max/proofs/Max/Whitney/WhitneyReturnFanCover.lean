import Max.Whitney.WhitneyReturnFanTransfer

/-! # Finite vertex covers for physical square-fan returns -/

namespace Max.WhitneyReturnFanCover

open LinearMap (BilinForm)
open PlanarL2 (Plane)
open RemeshingProjectionCycle (Projection wordMap wordMap_cons wordMap_single loss word_loss)
open RemeshingSignedReturn (defect_apply lossForm_apply)
open WhitneyFanGeometry (activeField box read)
open WhitneyFiniteReturnCover (endpointSlack endpointSlack_psd_iff)
open WhitneyFiniteReturnPhysical (fanProjection)
open WhitneyReturnFanSpectrum (refinedVertices toLin_pow_mem_refinedHull)
open WhitneyReturnFanTransfer (Coord label state transfer transfer_self transfer_on_fields
  excursion_eq state_range state_apply state_gram)
open WhitneyReturnRuns
open WhitneyFiniteReturnControls (G0 f)
open scoped InnerProductSpace Matrix

set_option autoImplicit false
noncomputable section

/-- The final center projection follows all the recorded interior visits. -/
def physicalReturn (interior : List Visit) : List (Projection (Plane box)) :=
  (interior ++ [Visit.center]).map (fun v => fanProjection (label v))

theorem replay_on_fields (start : Visit) (interior : List Visit) (x : Coord start) :
    wordMap (physicalReturn interior) (state start x) =
      state .center (replay transfer.toTransfer start interior x) := by
  induction interior generalizing start with
  | nil =>
    simpa only [physicalReturn, List.nil_append, List.map_cons, List.map_nil, wordMap_single,
      replay, LinearTransfer.toTransfer] using transfer_on_fields .center start x
  | cons next tail ih =>
    change wordMap (fanProjection (label next) :: physicalReturn tail) (state start x) = _
    rw [wordMap_cons, transfer_on_fields next start x]
    exact ih next (transfer next start x)

/-- The physical projection word of a typed run, including both types of bridge. -/
def runWord {p : Peripheral} (runs : Runs p) : List (Projection (Plane box)) :=
  physicalReturn (.outer p :: runs.visits)

theorem run_on_fields {p : Peripheral} (runs : Runs p) (x : Coord .center) :
    wordMap (runWord runs) (state .center x) = state .center (runs.linearReturn transfer x) := by
  rw [runWord, replay_on_fields, Runs.linearReturn_apply, Runs.apply_eq_replay]
  rfl

/-- One finite spectral cover for each peripheral, with either coarse or refined anchors. -/
def vertices (N : Peripheral → ℕ) (p : Peripheral) : Set (Module.End ℝ (Coord (.outer p))) :=
  Set.range fun i => Matrix.toLinAlgEquiv' (refinedVertices p (N p) i)

theorem vertices_finite (N : Peripheral → ℕ) (p : Peripheral) : (vertices N p).Finite :=
  Set.finite_range _

theorem physical_run_mem_vertexHull {p : Peripheral} (runs : Runs p) (N : Peripheral → ℕ) :
    runs.linearReturn transfer ∈ convexHull ℝ (runs.vertexReturns transfer (vertices N)) := by
  apply runs.linearReturn_mem_vertexHull
  intro q n
  rw [excursion_eq]
  exact toLin_pow_mem_refinedHull q (N q) n

def centerMetric : BilinForm ℝ (Coord .center) :=
  LinearMap.BilinForm.comp (innerₗ (Plane box)) (state .center) (state .center)

def centerRead : Coord .center →ₗ[ℝ] ℝ := (innerₗ (Plane box) read).comp (state .center)

theorem centerMetric_apply (x y : Coord .center) :
    centerMetric x y = x ⬝ᵥ ((Rat.castHom ℝ).mapMatrix G0 *ᵥ y) := by
  change ⟪state .center x, state .center y⟫_ℝ = _
  rw [state_gram, WhitneyFiniteReturnPhysical.benchmark_tables.1]
  rfl

theorem centerRead_apply (x : Coord .center) :
    centerRead x = (fun k => (f k : ℝ)) ⬝ᵥ x := by
  change ⟪read, state .center x⟫_ℝ = _
  rw [state_apply]
  simp only [inner_sum, real_inner_smul_right, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have read_entry : ⟪read, activeField (label .center) i⟫_ℝ = (f i : ℝ) := by
    rw [WhitneyFiniteReturnPhysical.benchmark_tables.2.2.2.2.2]
    exact WhitneyFanGeometry.tables.read i
  rw [read_entry, mul_comm]

theorem centerMetric_psd : centerMetric.IsPosSemidef := by
  constructor
  · exact ⟨fun x y => real_inner_comm (state .center y) (state .center x)⟩
  · exact ⟨fun x => real_inner_self_nonneg (x := state .center x)⟩

/-- Vertex checks for depth-zero skeletons suffice for every physical depth
assignment. The input may be any field in the active center space. -/
theorem physical_gain_of_vertex_checks (N : Peripheral → ℕ) {c : ℝ} (hc : 0 ≤ c)
    (check : ∀ (p : Peripheral) (runs : Runs p) (W),
      W ∈ runs.zeroDepths.vertexReturns transfer (vertices N) →
        (endpointSlack centerMetric centerRead c LinearMap.id W).IsPosSemidef)
    (interior : List Visit) {y : Plane box}
    (hy : y ∈ Submodule.span ℝ (Set.range (activeField (label .center)))) :
    ⟪read, wordMap (physicalReturn interior) y - y⟫_ℝ ^ 2 ≤
      c * (2 * loss (physicalReturn interior) y) := by
  rw [← state_range .center] at hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  have certified (p : Peripheral) (runs : Runs p) :
      (endpointSlack centerMetric centerRead c LinearMap.id
        (runs.linearReturn transfer)).IsPosSemidef := by
    refine WhitneyFiniteReturnCover.convexHull_psd centerMetric_psd hc
      (physical_run_mem_vertexHull runs N) ?_
    intro W hW
    exact check p runs W (by simpa only [Runs.vertexReturns_zeroDepths] using hW)
  obtain ⟨finish, replay_eq, psd⟩ := replay_psd_of_runs transfer transfer_self certified interior
  have endpoint : state .center (finish x) = wordMap (physicalReturn interior) (state .center x) :=
    (congrArg (state .center) (congrFun replay_eq x)).trans (replay_on_fields .center interior x).symm
  have bound := (endpointSlack_psd_iff centerMetric_psd.isSymm finish).mp psd x
  simpa only [defect_apply, lossForm_apply, LinearMap.id_apply, centerRead, centerMetric,
    LinearMap.comp_apply, LinearMap.BilinForm.comp_apply, innerₗ_apply_apply, endpoint,
    inner_sub_right, word_loss, real_inner_self_eq_norm_sq] using bound

end

end Max.WhitneyReturnFanCover
