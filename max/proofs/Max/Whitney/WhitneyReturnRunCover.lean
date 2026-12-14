import Max.Whitney.WhitneyFiniteReturnCover
import Max.Whitney.WhitneyReturnRuns
import Max.Whitney.WhitneyReturnSpectralTail
import Mathlib.Data.Finite.Prod

/-! # Vertex covers for typed Whitney run products

The transfer types enforce the source and target of each composition. For a
fixed sequence of bridges, each run chooses a vertex independently from the
cover for its peripheral space.
-/

namespace Max.WhitneyReturnRuns

open Set
open LinearMap (BilinForm)
open WhitneyFiniteReturnCover (endpointSlack convexHull_psd)

set_option autoImplicit false
noncomputable section

private theorem map_mem_convexHull_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) {S : Set E} {x : E}
    (hx : x ∈ convexHull ℝ S) : L x ∈ convexHull ℝ (L '' S) := by
  rw [← L.image_convexHull]
  exact mem_image_of_mem L hx

private theorem bilinear_mem_convexHull_image2 {E F H : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup H] [Module ℝ H]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] H) {S : Set E} {T : Set F} {x : E} {y : F}
    (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T) :
    B x y ∈ convexHull ℝ (image2 (fun u v => B u v) S T) := by
  apply convexHull_min _ (convex_convexHull ℝ _) (map_mem_convexHull_image (B.flip y) hx)
  rintro _ ⟨u, hu, rfl⟩
  apply convexHull_mono _ (map_mem_convexHull_image (B u) hy)
  rintro _ ⟨v, hv, rfl⟩
  exact mem_image2_of_mem hu hv

variable {V : Visit → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℝ (V v)]

/-- Linear transfers indexed by target and then source, as in `Transfer`. -/
abbrev LinearTransfer (V : Visit → Type*) [∀ v, AddCommGroup (V v)] [∀ v, Module ℝ (V v)] :=
  (target source : Visit) → V source →ₗ[ℝ] V target

def LinearTransfer.toTransfer (transfer : LinearTransfer V) : Transfer V :=
  fun target source => transfer target source

/-- The peripheral round trip `A_p0 A_0p` used for each repeat. -/
def LinearTransfer.excursion (transfer : LinearTransfer V) (p : Peripheral) :
    Module.End ℝ (V (.outer p)) :=
  (transfer (.outer p) .center).comp (transfer .center (.outer p))

/-- Either permitted bridge from `p` to the other peripheral. -/
def LinearTransfer.bridge (transfer : LinearTransfer V) (p : Peripheral) :
    Bridge → (V (.outer p) →ₗ[ℝ] V (.outer p.other))
  | .direct => transfer (.outer p.other) (.outer p)
  | .throughCenter => (transfer (.outer p.other) .center).comp (transfer .center (.outer p))

/-- Linear map from the first peripheral visit through the final center visit. -/
def Runs.linearTail (transfer : LinearTransfer V) {p : Peripheral} :
    Runs p → (V (.outer p) →ₗ[ℝ] V .center)
  | .last n => (transfer .center (.outer p)).comp (transfer.excursion p ^ n)
  | .next n bridge rest =>
      (rest.linearTail transfer).comp ((transfer.bridge p bridge).comp (transfer.excursion p ^ n))

/-- Complete center return with the initial transfer included. -/
def Runs.linearReturn {p : Peripheral} (runs : Runs p) (transfer : LinearTransfer V) :
    Module.End ℝ (V .center) :=
  (runs.linearTail transfer).comp (transfer (.outer p) .center)

theorem Runs.linearTail_apply {p : Peripheral} (runs : Runs p) (transfer : LinearTransfer V)
    (x : V (.outer p)) : runs.linearTail transfer x = runs.apply transfer.toTransfer x := by
  induction runs with
  | last n =>
      rw [Runs.linearTail, LinearMap.comp_apply, Module.End.pow_apply]
      rfl
  | @next p n bridge rest ih =>
      rw [Runs.linearTail, LinearMap.comp_apply, LinearMap.comp_apply, Module.End.pow_apply,
        ih, Runs.apply]
      cases bridge <;> rfl

theorem Runs.linearReturn_apply {p : Peripheral} (runs : Runs p) (transfer : LinearTransfer V)
    (x : V .center) :
    runs.linearReturn transfer x = runs.apply transfer.toTransfer (transfer (.outer p) .center x) :=
  runs.linearTail_apply transfer _

theorem Runs.linearReturn_apply_eq_replay {p : Peripheral} (runs : Runs p)
    (transfer : LinearTransfer V) (x : V .center) :
    runs.linearReturn transfer x = replay transfer.toTransfer .center (.outer p :: runs.visits) x := by
  rw [Runs.linearReturn_apply, Runs.apply_eq_replay, replay]
  rfl

/-- The first visit contributes one additional center excursion in a one-run word. -/
theorem Runs.linearReturn_last {p : Peripheral} (transfer : LinearTransfer V) (n : ℕ) :
    (Runs.last (p := p) n).linearReturn transfer =
      ((transfer .center (.outer p)).comp (transfer (.outer p) .center) :
        Module.End ℝ (V .center)) ^ (n + 1) := by
  let into := transfer (.outer p) .center
  let out := transfer .center (.outer p)
  change (out.comp ((into.comp out : Module.End ℝ (V (.outer p))) ^ n)).comp into =
    (out.comp into : Module.End ℝ (V .center)) ^ (n + 1)
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
      rw [pow_succ (into.comp out : Module.End ℝ (V (.outer p))) n,
        pow_succ (out.comp into : Module.End ℝ (V .center)) (n + 1), ← ih]
      simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- A representative of the bridge skeleton with every repeat depth set to zero. -/
def Runs.zeroDepths {p : Peripheral} : Runs p → Runs p
  | .last _ => .last 0
  | .next _ bridge rest => .next 0 bridge rest.zeroDepths

@[simp] theorem Runs.switches_zeroDepths {p : Peripheral} (runs : Runs p) :
    runs.zeroDepths.switches = runs.switches := by
  induction runs <;> simp [Runs.zeroDepths, Runs.switches, *]

/-- Each occurrence of a peripheral run chooses its own vertex, with bridges fixed. -/
def Runs.vertexTails (transfer : LinearTransfer V)
    (S : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))) {p : Peripheral} :
    Runs p → Set (V (.outer p) →ₗ[ℝ] V .center)
  | .last _ => (transfer .center (.outer p)).comp '' S p
  | .next _ bridge rest => image2 LinearMap.comp (rest.vertexTails transfer S)
      ((transfer.bridge p bridge).comp '' S p)

/-- Complete vertex products for the run skeleton, including the initial transfer. -/
def Runs.vertexReturns {p : Peripheral} (runs : Runs p) (transfer : LinearTransfer V)
    (S : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))) :
    Set (Module.End ℝ (V .center)) :=
  (fun W => W.comp (transfer (.outer p) .center)) '' runs.vertexTails transfer S

private theorem Runs.vertexTails_zeroDepths {p : Peripheral} (runs : Runs p)
    (transfer : LinearTransfer V) (S : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))) :
    runs.zeroDepths.vertexTails transfer S = runs.vertexTails transfer S := by
  induction runs with
  | last _ => rfl
  | next _ _ _ ih => simp only [Runs.zeroDepths, Runs.vertexTails, ih]

/-- The same vertex checks apply to every assignment of depths on this skeleton. -/
@[simp] theorem Runs.vertexReturns_zeroDepths {p : Peripheral} (runs : Runs p)
    (transfer : LinearTransfer V) (S : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))) :
    runs.zeroDepths.vertexReturns transfer S = runs.vertexReturns transfer S := by
  simp only [Runs.vertexReturns, Runs.vertexTails_zeroDepths]

theorem Runs.vertexReturns_finite {p : Peripheral} (runs : Runs p) (transfer : LinearTransfer V)
    {S : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))} (finite : ∀ p, (S p).Finite) :
    (runs.vertexReturns transfer S).Finite := by
  apply Finite.image
  induction runs with
  | last _ => exact (finite _).image _
  | next _ _ _ ih => exact ih.image2 _ ((finite _).image _)

private theorem Runs.linearTail_mem_vertexHull {p : Peripheral} (runs : Runs p)
    (transfer : LinearTransfer V) {S : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))}
    (covered : ∀ p n, transfer.excursion p ^ n ∈ convexHull ℝ (S p)) :
    runs.linearTail transfer ∈ convexHull ℝ (runs.vertexTails transfer S) := by
  induction runs with
  | @last p n =>
      exact map_mem_convexHull_image (LinearMap.llcomp ℝ _ _ _ (transfer .center (.outer p)))
        (covered p n)
  | @next p n bridge rest ih =>
      exact bilinear_mem_convexHull_image2 (LinearMap.llcomp ℝ _ _ _) ih
        (map_mem_convexHull_image (LinearMap.llcomp ℝ _ _ _ (transfer.bridge p bridge))
          (covered p n))

/-- Every physical choice of depths belongs to the hull for its bridge skeleton. -/
theorem Runs.linearReturn_mem_vertexHull {p : Peripheral} (runs : Runs p)
    (transfer : LinearTransfer V) {S : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))}
    (covered : ∀ p n, transfer.excursion p ^ n ∈ convexHull ℝ (S p)) :
    runs.linearReturn transfer ∈ convexHull ℝ (runs.vertexReturns transfer S) :=
  map_mem_convexHull_image (LinearMap.lcomp ℝ _ (transfer (.outer p) .center))
    (runs.linearTail_mem_vertexHull transfer covered)

/-- Checking each vertex product suffices for every depth assignment of the skeleton. -/
theorem Runs.linearReturn_psd {p : Peripheral} (runs : Runs p) (transfer : LinearTransfer V)
    {S : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))}
    {G : BilinForm ℝ (V .center)} {f : V .center →ₗ[ℝ] ℝ} {c : ℝ}
    (hG : G.IsPosSemidef) (hc : 0 ≤ c)
    (covered : ∀ p n, transfer.excursion p ^ n ∈ convexHull ℝ (S p))
    (check : ∀ W ∈ runs.vertexReturns transfer S, (endpointSlack G f c LinearMap.id W).IsPosSemidef) :
    (endpointSlack G f c LinearMap.id (runs.linearReturn transfer)).IsPosSemidef :=
  convexHull_psd hG hc (runs.linearReturn_mem_vertexHull transfer covered) check

/-- A raw visit list inherits the comparison from the typed run certificates. -/
theorem replay_psd_of_runs (transfer : LinearTransfer V) (self : ∀ v, transfer v v = LinearMap.id)
    {G : BilinForm ℝ (V .center)} {f : V .center →ₗ[ℝ] ℝ} {c : ℝ}
    (certified : ∀ (p : Peripheral) (runs : Runs p),
      (endpointSlack G f c LinearMap.id (runs.linearReturn transfer)).IsPosSemidef)
    (interior : List Visit) : ∃ W : Module.End ℝ (V .center),
    (W : V .center → V .center) = replay transfer.toTransfer .center interior ∧
      (endpointSlack G f c LinearMap.id W).IsPosSemidef := by
  have hself (v : Visit) (x : V v) : transfer.toTransfer v v x = x := by
    change transfer v v x = x
    rw [self]
    rfl
  rcases (replay_iff_runs transfer.toTransfer hself _).mp ⟨interior, rfl⟩ with
    hid | ⟨p, runs, hruns⟩
  · refine ⟨LinearMap.id, hid.symm, ?_⟩
    have hz : endpointSlack G f c LinearMap.id LinearMap.id = 0 := by
      ext x y
      simp [endpointSlack, RemeshingSignedReturn.slack]
    rw [hz]
    exact LinearMap.BilinForm.isPosSemidef_zero
  · refine ⟨runs.linearReturn transfer, funext fun x => ?_, certified p runs⟩
    exact (runs.linearReturn_apply transfer x).trans (congrFun hruns x).symm

open WhitneyReturnSpectralTail (refinedVertices pow_mem_refinedHull)

/-- The ordered spectral covers give one concrete all-depth certificate per peripheral. -/
theorem Runs.linearReturn_psd_of_spectral {p : Peripheral} (runs : Runs p)
    (transfer : LinearTransfer V) (Q E_a E_b E_c : (q : Peripheral) → Module.End ℝ (V (.outer q)))
    {a b c : Peripheral → ℝ} (N : Peripheral → ℕ)
    (spectral : ∀ q, transfer.excursion q =
      WhitneyReturnSpectralTail.excursion (Q q) (E_a q) (E_b q) (E_c q) (a q) (b q) (c q))
    (projectors : ∀ q, OrthogonalIdempotents ![Q q, E_a q, E_b q, E_c q])
    (ordered : ∀ q, 0 < a q ∧ a q < b q ∧ b q < c q ∧ c q < 1)
    (anchor : ∀ q, N q ≠ 0 ∨ Q q + E_a q + E_b q + E_c q = 1)
    {G : BilinForm ℝ (V .center)} {f : V .center →ₗ[ℝ] ℝ} {k : ℝ}
    (hG : G.IsPosSemidef) (hk : 0 ≤ k)
    (check : ∀ W ∈ runs.vertexReturns transfer
      (fun q => range (refinedVertices (Q q) (E_a q) (E_b q) (E_c q) (a q) (b q) (c q) (N q))),
      (endpointSlack G f k LinearMap.id W).IsPosSemidef) :
    (endpointSlack G f k LinearMap.id (runs.linearReturn transfer)).IsPosSemidef := by
  refine runs.linearReturn_psd transfer hG hk ?_ check
  intro q n
  rw [spectral]
  obtain ⟨ha, hab, hbc, hc⟩ := ordered q
  exact pow_mem_refinedHull (projectors q) ha hab hbc hc (N q) n (anchor q)

end

end Max.WhitneyReturnRuns
