import Max.Whitney.WhitneyReturnRunCover
import Max.Whitney.WhitneyTerminalStorage

/-! # Typed continuation bounds for Whitney returns

The forms are indexed by the number and label of runs already completed.
Local gates cover both bridge types and every incoming run vertex. The
terminal comparison is taken before averaging complete vertex products.
-/

namespace Max.WhitneyReturnRuns

open LinearMap (BilinForm)
open WhitneyFiniteReturnCover (endpointSlack endpointSlack_diag)
open WhitneyTerminalStorage (terminal terminal_diag)

set_option autoImplicit false
noncomputable section

variable {V : Visit → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℝ (V v)]

/-- The zero-based position of a completed run determines its peripheral label. -/
def continuationLabel (start : Peripheral) : ℕ → Peripheral
  | 0 => start
  | j + 1 => (continuationLabel start j).other

/-- A manifest has a fixed inlet, a bounded number of storage layers, and
explicit permission to close at a given run count. -/
structure Continuation (transfer : LinearTransfer V)
    (verts : (p : Peripheral) → Set (Module.End ℝ (V (.outer p))))
    (G : BilinForm ℝ (V .center)) (f : V .center →ₗ[ℝ] ℝ) (c reserve : ℝ)
    (start : Peripheral) (layers : ℕ) (accepts : ℕ → Prop) where
  storage : (p : Peripheral) → ℕ → BilinForm ℝ (V (.outer p) × ℝ)
  entry : ∀ u ∈ verts start, ∀ x,
    let s := (u (transfer (.outer start) .center x), f x)
    storage start 0 s s ≤ (c - reserve) * G x x
  advance : ∀ p j, p = continuationLabel start j → j + 1 < layers →
    ∀ bridge, ∀ u ∈ verts p.other, ∀ y e,
    let s := (u (transfer.bridge p bridge y), e)
    storage p.other (j + 1) s s ≤ storage p j (y, e) (y, e)
  close : ∀ p j, p = continuationLabel start j → j < layers → accepts (j + 2) →
    ∀ bridge, ∀ u ∈ verts p.other, ∀ y e,
    let s := (transfer .center (.outer p.other) (u (transfer.bridge p bridge y)), e)
    terminal G f c s s ≤ storage p j (y, e) (y, e)

variable {transfer : LinearTransfer V}
  {verts : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))}
  {G : BilinForm ℝ (V .center)} {f : V .center →ₗ[ℝ] ℝ} {c reserve : ℝ}
  {start : Peripheral} {layers : ℕ} {accepts : ℕ → Prop}

private theorem Continuation.vertexTail
    (cert : Continuation transfer verts G f c reserve start layers accepts)
    {p : Peripheral} (runs : Runs p) (W : V (.outer p) →ₗ[ℝ] V .center)
    (hw : W ∈ runs.vertexTails transfer verts)
    (j : ℕ) (label : p = continuationLabel start j) (switch : 0 < runs.switches)
    (fits : j + runs.switches ≤ layers) (stop : accepts (j + runs.switches + 1)) :
    ∃ u ∈ verts p, ∃ Q : V (.outer p) →ₗ[ℝ] V .center, W = Q.comp u ∧
      ∀ y e, terminal G f c (Q y, e) (Q y, e) ≤ cert.storage p j (y, e) (y, e) := by
  induction runs generalizing j with
  | last n => simp [Runs.switches] at switch
  | @next p n bridge rest ih =>
    rcases hw with ⟨R, hR, _, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, R.comp (transfer.bridge p bridge), (LinearMap.comp_assoc ..).symm, ?_⟩
    intro y e
    cases rest with
    | last depth =>
      rcases hR with ⟨v, hv, rfl⟩
      simp only [Runs.switches] at fits stop
      exact cert.close p j label (by omega) stop bridge v hv y e
    | next depth nextBridge suffix =>
      obtain ⟨v, hv, Q, eq, hQ⟩ :=
        ih R hR (j + 1) (congrArg Peripheral.other label)
          (by simp [Runs.switches]) (by simp only [Runs.switches] at fits ⊢; omega)
          (by
            convert stop using 1
            simp only [Runs.switches]
            omega)
      rw [eq]
      exact (hQ _ e).trans (cert.advance p j label (by simp only [Runs.switches] at fits; omega)
        bridge v hv y e)

/-- Local comparisons on complete vertex paths imply the reserved physical
bound for every independently chosen run depth on the covered skeleton. -/
theorem Continuation.physicalBound
    (cert : Continuation transfer verts G f c reserve start layers accepts)
    (hG : G.IsPosSemidef) (hc : 0 ≤ c)
    (covered : ∀ p n, transfer.excursion p ^ n ∈ convexHull ℝ (verts p))
    (runs : Runs start) (switch : 0 < runs.switches) (fits : runs.switches ≤ layers)
    (stop : accepts (runs.switches + 1)) (x : V .center) :
    reserve * G x x ≤ endpointSlack G f c LinearMap.id (runs.linearReturn transfer) x x := by
  obtain ⟨I, inst, w, W, hw₀, hw₁, hW, hmix⟩ := mem_convexHull_iff_exists_fintype.mp
    (runs.linearReturn_mem_vertexHull transfer covered)
  letI := inst
  have branch (i : I) : reserve * G x x ≤ endpointSlack G f c LinearMap.id (W i) x x := by
    obtain ⟨R, hR, eq⟩ := hW i
    obtain ⟨u, hu, Q, rfl, hQ⟩ := cert.vertexTail runs R hR 0 rfl switch
      (by simpa only [Nat.zero_add] using fits) (by simpa only [Nat.zero_add] using stop)
    have h := (hQ (u (transfer (.outer start) .center x)) (f x)).trans (cert.entry u hu x)
    rw [terminal_diag] at h
    rw [← eq, endpointSlack_diag, RemeshingSignedReturn.lossForm_apply,
      RemeshingSignedReturn.defect_apply]
    simp only [LinearMap.id_apply, LinearMap.comp_apply]
    linarith only [h]
  rw [← hmix]
  apply le_trans _ (WhitneyFiniteReturnCover.weighted_slack_le_mixture hG hc hw₀ hw₁ x)
  calc
    _ = ∑ i, w i * (reserve * G x x) := by rw [← Finset.sum_mul, hw₁, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (branch i) (hw₀ i)

end

end Max.WhitneyReturnRuns

namespace Max.WhitneyReturnContinuation

open WhitneyReturnRuns

set_option autoImplicit false

/-- The partitions in the strict-region witness, in record order. -/
inductive Manifest where
  | oneThree
  | oneLong
  | three

def Manifest.start : Manifest → Peripheral
  | .oneThree | .oneLong => .one
  | .three => .three

def Manifest.layers : Manifest → ℕ
  | .oneThree => 2
  | .oneLong | .three => 9

def Manifest.accepts : Manifest → ℕ → Prop
  | .oneThree, runs => runs = 3
  | .oneLong, runs => 4 ≤ runs ∧ runs ≤ 10
  | .three, runs => 3 ≤ runs ∧ runs ≤ 10

theorem Manifest.fits {m : Manifest} {runs : ℕ} (h : m.accepts runs) :
    runs - 1 ≤ m.layers := by
  cases m <;> simp only [Manifest.accepts, Manifest.layers] at h ⊢ <;> omega

theorem Manifest.existsUnique_for_start_and_length (start : Peripheral) (runs : ℕ) :
    (∃! m : Manifest, m.start = start ∧ m.accepts runs) ↔ 3 ≤ runs ∧ runs ≤ 10 := by
  constructor
  · rintro ⟨m, ⟨_, h⟩, _⟩
    cases m <;> simp only [Manifest.accepts] at h <;> omega
  · rintro ⟨min, max⟩
    cases start with
    | one =>
      by_cases short : runs = 3
      · refine ⟨.oneThree, ⟨rfl, short⟩, ?_⟩
        rintro (_ | _ | _) ⟨hs, h⟩ <;>
          simp_all [Manifest.start, Manifest.accepts]
      · refine ⟨.oneLong, ⟨rfl, ?_⟩, ?_⟩
        · exact ⟨by omega, max⟩
        · rintro (_ | _ | _) ⟨hs, h⟩ <;>
            simp_all [Manifest.start, Manifest.accepts]
    | three =>
      refine ⟨.three, ⟨rfl, min, max⟩, ?_⟩
      rintro (_ | _ | _) ⟨hs, h⟩ <;> simp_all [Manifest.start, Manifest.accepts]

open LinearMap (BilinForm)
open WhitneyFiniteReturnCover (endpointSlack)

/-- Checking the three manifests covers exactly the strict region with three
through ten runs, for either start and any independently chosen depths. -/
theorem strictRegionBound {V : Visit → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℝ (V v)]
    {transfer : LinearTransfer V}
    {verts : (p : Peripheral) → Set (Module.End ℝ (V (.outer p)))}
    {G : BilinForm ℝ (V .center)} {f : V .center →ₗ[ℝ] ℝ} {c reserve : ℝ}
    (certs : ∀ m : Manifest,
      Continuation transfer verts G f c reserve m.start m.layers m.accepts)
    (hG : G.IsPosSemidef) (hc : 0 ≤ c)
    (covered : ∀ p n, transfer.excursion p ^ n ∈ convexHull ℝ (verts p))
    {start : Peripheral} (runs : Runs start) (min : 3 ≤ runs.switches + 1)
    (max : runs.switches + 1 ≤ 10) (x : V .center) :
    reserve * G x x ≤ endpointSlack G f c LinearMap.id (runs.linearReturn transfer) x x := by
  obtain ⟨m, ⟨rfl, accepts⟩, _⟩ :=
    (Manifest.existsUnique_for_start_and_length start (runs.switches + 1)).mpr ⟨min, max⟩
  have fits := m.fits accepts
  exact (certs m).physicalBound hG hc covered runs (by omega) (by omega) accepts x

end Max.WhitneyReturnContinuation

/-- info: 'Max.WhitneyReturnContinuation.strictRegionBound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyReturnContinuation.strictRegionBound
