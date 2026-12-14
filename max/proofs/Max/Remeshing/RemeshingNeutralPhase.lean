import Max.BackwardEuler.PassiveFeedback
import Max.Remeshing.RemeshingJumpEnergy
import Max.BackwardEuler.NeutralPhaseObstruction

/-! # Stationary fields and outgoing kernels in a Whitney remeshing menu

The synchronized Maxwell equations determine the physical mass pairing of a
stationary electric/magnetic field. On a recurrent menu, transfer contraction
then constrains which directions the combined step and transfer may delete.
-/

namespace Max.RemeshingNeutralPhase

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)
open PassiveFeedback (IsMetric productForm productForm_apply)
open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (propagate)
open VariableStepLeapfrog (Step magneticHalf physicalEnergy)

section Observations

variable {V : Type*} {Edge : V → V → Type*} {X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
variable (F : ∀ v w, Edge v w → X v →ₗ[ℝ] X w)

/-- Directions deleted by at least one legal next edge. -/
abbrev outgoingKernels (v : V) : Set (X v) := NeutralPhaseObstruction.outgoingKernels F v

/-- Any retained linear observation which detects the section at this vertex
excludes it from the span of all the outgoing kernels. -/
theorem not_mem_kernel_span_of_observation (obs : (v : V) → X v →ₗ[ℝ] ℝ)
    (v : V) (q : X v) (seen : obs v q ≠ 0)
    (retained : ∀ w (e : Edge v w) (z : X v), obs w (F v w e z) = obs v z) :
    q ∉ Submodule.span ℝ (outgoingKernels F v) := by
  have killed : Submodule.span ℝ (outgoingKernels F v) ≤ LinearMap.ker (obs v) := by
    apply Submodule.span_le.mpr
    rintro z ⟨w, e, hz⟩
    exact LinearMap.mem_ker.mpr (by rw [← retained w e, hz, map_zero])
  exact fun h => seen (LinearMap.mem_ker.mp (killed h))

/-- Directions erased by at least one finite legal continuation. -/
def futureKernels (v : V) : Set (X v) :=
  {z | ∃ (w : V) (p : Path Edge v w), propagate F p z = 0}

theorem outgoingKernels_subset_futureKernels (v : V) : outgoingKernels F v ⊆ futureKernels F v := by
  rintro z ⟨w, e, zero⟩
  exact ⟨w, Path.nil.snoc e, zero⟩

end Observations

section Maxwell

variable {E B : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
variable {M : BilinForm ℝ E} {N : BilinForm ℝ B} {C : E →ₗ[ℝ] B} {τ : ℝ}
variable {q x y : E × B} {load : Dual ℝ E}

/-- The electric component is curl-free and the magnetic component is
mass-orthogonal to every curl in the declared electric space. -/
def Stationary (N : BilinForm ℝ B) (C : E →ₗ[ℝ] B) (q : E × B) : Prop :=
  C q.1 = 0 ∧ ∀ z, N q.2 (C z) = 0

/-- The weak magnetic condition is the kernel of the registered mass-adjoint curl. -/
theorem stationary_iff_curl_adjoint_zero {A : B →ₗ[ℝ] E}
    (adjoint : LinearMap.IsAdjointPair N M A C) (injective : Function.Injective M) :
    Stationary N C q ↔ C q.1 = 0 ∧ A q.2 = 0 := by
  constructor
  · rintro ⟨ce, mb⟩
    refine ⟨ce, injective ?_⟩
    ext z
    rw [map_zero, LinearMap.zero_apply, adjoint q.2 z, mb z]
  · rintro ⟨ce, ab⟩
    refine ⟨ce, fun z => ?_⟩
    rw [← adjoint q.2 z, ab, map_zero, LinearMap.zero_apply]

/-- A fixed unloaded dwell at any nonzero step forces both physical stationarity equations. -/
theorem stationary_of_fixed_step (hτ : τ ≠ 0) (dwell : Step M N C τ q q 0) :
    Stationary N C q := by
  have hf := dwell.faraday
  rw [magneticHalf, sub_sub, ← add_smul, add_halves] at hf
  have cz : C q.1 = 0 := (smul_eq_zero.mp (sub_eq_self.mp hf.symm)).resolve_left hτ
  refine ⟨cz, fun z => ?_⟩
  have ha := dwell.ampere z
  simp only [sub_self, map_zero, LinearMap.zero_apply, magneticHalf, cz, smul_zero, sub_zero,
    add_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_left hτ

/-- Every unloaded interval fixes a genuinely stationary field, with any step label. -/
theorem step_fixes_stationary (injective : Function.Injective M) (quiet : Stationary N C q)
    (step : Step M N C τ q y 0) : y = q := by
  have electric : y.1 = q.1 := by
    apply sub_eq_zero.mp
    apply injective
    ext z
    simpa only [map_zero, LinearMap.zero_apply, magneticHalf, quiet.1, smul_zero, sub_zero,
      quiet.2, mul_zero, add_zero] using step.ampere z
  refine Prod.ext electric ?_
  rw [step.faraday, magneticHalf, electric, quiet.1, smul_zero, sub_zero, sub_zero]

/-- The kernel conditions characterize fixed states of the registered nonzero-step update. -/
theorem step_fixed_iff_stationary (hτ : τ ≠ 0) (injective : Function.Injective M)
    (step : Step M N C τ q y 0) : y = q ↔ Stationary N C q := by
  constructor
  · rintro rfl
    exact stationary_of_fixed_step hτ step
  · exact fun quiet => step_fixes_stationary injective quiet step

/-- A flux row annihilating every curl is preserved by both magnetic half-kicks. -/
theorem magnetic_flux_step (row : B →ₗ[ℝ] ℝ) (closed : ∀ z, row (C z) = 0)
    (step : Step M N C τ x y load) : row y.2 = row x.2 := by
  simp only [step.faraday, magneticHalf, map_sub, map_smul, closed, smul_zero, sub_zero]

/-- The weight of a genuine stationary field against any state changes only by its electric
load pairing. Both half-kicks and the weak Ampère equation use the actual step. -/
theorem stationary_loaded_pairing (symmetric : M.IsSymm) (quiet : Stationary N C q)
    (step : Step M N C τ x y load) :
    productForm M N q y = productForm M N q x + load q.1 := by
  have amp := step.ampere q.1
  simp only [BilinForm.sub_left, quiet.1, map_zero, mul_zero, zero_add] at amp
  rw [productForm_apply, productForm_apply, symmetric.eq q.1 y.1, symmetric.eq q.1 x.1, step.faraday]
  simp only [magneticHalf, BilinForm.sub_right, BilinForm.smul_right, quiet.2, mul_zero, sub_zero]
  linarith

theorem stationary_step_pairing (symmetric : M.IsSymm) (quiet : Stationary N C q)
    (step : Step M N C τ x y 0) : productForm M N q y = productForm M N q x := by
  simpa only [LinearMap.zero_apply, add_zero] using stationary_loaded_pairing symmetric quiet step

end Maxwell

section Contraction

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- A physical contraction which attains equality on one vector transports
its full physical covector on that vector. -/
theorem pairing_of_tight_transfer (G : BilinForm ℝ X) (H : BilinForm ℝ Y) (J : X →ₗ[ℝ] Y)
    (gs : G.IsSymm) (hs : H.IsSymm) (contractive : ∀ z, H (J z) (J z) ≤ G z z)
    (q : X) (tight : H (J q) (J q) = G q q) (z : X) : H (J q) (J z) = G q z := by
  let D := RemeshingJumpEnergy.transferDeficit G H J
  have sd : D.IsSymm := ⟨fun x y => by
    simp only [D, RemeshingJumpEnergy.transferDeficit_apply, gs.eq x y, hs.eq (J x) (J y)]⟩
  have nn (x : X) : 0 ≤ D x x := by
    simpa only [D, RemeshingJumpEnergy.transferDeficit_apply] using sub_nonneg.mpr (contractive x)
  have zero : D q q = 0 := by simp only [D, RemeshingJumpEnergy.transferDeficit_apply, tight, sub_self]
  have pair := NeutralPhaseObstruction.pairing_of_null D sd nn q zero z
  simp only [D, RemeshingJumpEnergy.transferDeficit_apply] at pair
  exact (sub_eq_zero.mp pair).symm

private theorem metric_injective (G : BilinForm ℝ X) (metric : IsMetric G) :
    Function.Injective G := by
  intro x y same
  apply sub_eq_zero.mp
  by_contra ne
  have ker : G (x - y) = 0 := by rw [map_sub, same, sub_self]
  have zero : G (x - y) (x - y) = 0 := by rw [ker, LinearMap.zero_apply]
  exact (metric.pos _ ne).ne' zero

private theorem metric_nonneg (G : BilinForm ℝ X) (metric : IsMetric G) (x : X) :
    0 ≤ G x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (metric.pos x hx).le

end Contraction

section Menu

variable {V : Type*} (E B : V → Type*) (Edge : V → V → Type*)
variable [∀ v, AddCommGroup (E v)] [∀ v, Module ℝ (E v)]
variable [∀ v, AddCommGroup (B v)] [∀ v, Module ℝ (B v)]

/-- A menu binds each unloaded edge to its actual synchronized source interval and then
to a rectangular physical contraction. Both block transfers and general linear contractions
can supply the transfer field. Step labels may differ between edges. -/
structure PhysicalMenu where
  mass : ∀ v, BilinForm ℝ (E v)
  magnetic : ∀ v, BilinForm ℝ (B v)
  massMetric : ∀ v, IsMetric (mass v)
  magneticMetric : ∀ v, IsMetric (magnetic v)
  curl : ∀ v, E v →ₗ[ℝ] B v
  tau : ∀ v w, Edge v w → ℝ
  advance : ∀ v w, Edge v w → (E v × B v) →ₗ[ℝ] (E v × B v)
  homogeneous : ∀ v w (e : Edge v w) (x : E v × B v),
    Step (mass v) (magnetic v) (curl v) (tau v w e) x (advance v w e x) 0
  transfer : ∀ v w, Edge v w → (E v × B v) →ₗ[ℝ] (E w × B w)
  contractive : ∀ v w (e : Edge v w) (x : E v × B v),
    physicalEnergy (mass w) (magnetic w) (transfer v w e x) ≤ physicalEnergy (mass v) (magnetic v) x

namespace PhysicalMenu

variable {E B Edge} (menu : PhysicalMenu E B Edge)

/-- The chronological combined edge. -/
def action (v w : V) (e : Edge v w) : (E v × B v) →ₗ[ℝ] (E w × B w) :=
  (menu.transfer v w e).comp (menu.advance v w e)

/-- The full physical bilinear pairing at a vertex. -/
noncomputable abbrev massPair (v : V) : BilinForm ℝ (E v × B v) := productForm (menu.mass v) (menu.magnetic v)

theorem massPair_metric (v : V) : IsMetric (menu.massPair v) where
  symm := ⟨fun x y => by
    simp only [massPair, productForm_apply, (menu.massMetric v).symm.eq x.1 y.1,
      (menu.magneticMetric v).symm.eq x.2 y.2]⟩
  pos := by
    rintro ⟨x, y⟩ nonzero
    change 0 < menu.mass v x x + menu.magnetic v y y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => nonzero (Prod.ext hx hy)
      simpa [hx] using (menu.magneticMetric v).pos y hy
    · exact add_pos_of_pos_of_nonneg ((menu.massMetric v).pos _ hx)
        (metric_nonneg _ (menu.magneticMetric v) _)

/-- Every combined edge carries its source section to its destination section. -/
def FixedSection (q : (v : V) → E v × B v) : Prop :=
  ∀ v w (e : Edge v w), menu.action v w e (q v) = q w

/-- Each vertex admits a nonzero-step self-edge with the identity transfer. -/
def HasDwell : Prop :=
  ∀ v, ∃ e : Edge v v, menu.tau v v e ≠ 0 ∧ menu.transfer v v e = LinearMap.id

variable {q : (v : V) → E v × B v}

/-- A physically retained flux row detecting the queried field excludes it from the outgoing
kernel span, independently of whether that field is stationary or has a legal dwell. -/
theorem not_mem_kernel_span_of_flux (row : (v : V) → B v →ₗ[ℝ] ℝ)
    (v : V) (x : E v × B v) (seen : row v x.2 ≠ 0)
    (closed : ∀ z, row v (menu.curl v z) = 0)
    (transferRow : ∀ w (e : Edge v w) (y : E v × B v), row w (menu.transfer v w e y).2 = row v y.2) :
    x ∉ Submodule.span ℝ (outgoingKernels menu.action v) := by
  apply not_mem_kernel_span_of_observation menu.action
    (fun t => (row t).comp (LinearMap.snd ℝ (E t) (B t))) v x seen
  intro w e y
  exact (transferRow w e _).trans (magnetic_flux_step (row v) closed (menu.homogeneous v w e y))

/-- A legal dwell tests the actual source step on a section fixed by the combined edges. -/
theorem stationary_of_dwell (fixed : menu.FixedSection q) (dwell : menu.HasDwell) (v : V) :
    Stationary (menu.magnetic v) (menu.curl v) (q v) := by
  obtain ⟨e, time, transfer⟩ := dwell v
  have quiet : menu.advance v v e (q v) = q v := by
    simpa only [action, LinearMap.comp_apply, transfer, LinearMap.id_apply] using fixed v v e
  have step := menu.homogeneous v v e (q v)
  rw [quiet] at step
  exact stationary_of_fixed_step time step

private theorem advance_fixes (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    {v w : V} (e : Edge v w) : menu.advance v w e (q v) = q v :=
  step_fixes_stationary (metric_injective _ (menu.massMetric v)) (quiet v) (menu.homogeneous v w e _)

private theorem transfer_fixes (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    {v w : V} (e : Edge v w) : menu.transfer v w e (q v) = q w := by
  simpa only [action, LinearMap.comp_apply, menu.advance_fixes quiet e] using fixed v w e

/-- Along a stationary Maxwell section, transfer contraction is already physical energy descent. -/
theorem stationary_edge_energy (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    {v w : V} (e : Edge v w) : menu.massPair w (q w) (q w) ≤ menu.massPair v (q v) (q v) := by
  rw [← menu.transfer_fixes fixed quiet e]
  exact menu.contractive v w e (q v)

/-- On an edge with equal physical energy on the stationary section, the combined action
preserves its mass pairing with any source field. -/
theorem stationary_edge_pairing (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    {v w : V} (e : Edge v w) (tight : menu.massPair w (q w) (q w) = menu.massPair v (q v) (q v))
    (x : E v × B v) : menu.massPair w (q w) (menu.action v w e x) = menu.massPair v (q v) x := by
  have transported := menu.transfer_fixes fixed quiet e
  rw [← transported] at tight ⊢
  exact (pairing_of_tight_transfer (menu.massPair v) (menu.massPair w) (menu.transfer v w e)
    (menu.massPair_metric v).symm (menu.massPair_metric w).symm (menu.contractive v w e)
    (q v) tight (menu.advance v w e x)).trans
      (stationary_step_pairing (menu.massMetric v).symm (quiet v) (menu.homogeneous v w e x))

theorem stationary_path_energy (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    {v w : V} (p : Path Edge v w) : menu.massPair w (q w) (q w) ≤ menu.massPair v (q v) (q v) := by
  induction p with
  | nil => exact le_rfl
  | snoc p e ih => exact (menu.stationary_edge_energy fixed quiet e).trans ih

/-- Matching endpoint section energies force preservation of the physical covector on
the entire chronological product. Every intermediate section energy is squeezed between them. -/
theorem stationary_path_pairing (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    {v w : V} (p : Path Edge v w) (tight : menu.massPair w (q w) (q w) = menu.massPair v (q v) (q v))
    (x : E v × B v) :
    menu.massPair w (q w) (propagate menu.action p x) = menu.massPair v (q v) x := by
  induction p with
  | nil => rfl
  | snoc p e ih =>
    have before := menu.stationary_path_energy fixed quiet p
    have last := menu.stationary_edge_energy fixed quiet e
    rw [RemeshingPhaseCertificate.propagate_snoc,
      menu.stationary_edge_pairing fixed quiet e (le_antisymm last (before.trans tight.ge))]
    exact ih (le_antisymm before (tight.ge.trans last))

/-- A return path forces equality on its outward edge, even when other states gain physical energy. -/
theorem returning_edge_pairing (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    {v w : V} (e : Edge v w) (back : Path Edge w v) (x : E v × B v) :
    menu.massPair w (q w) (menu.action v w e x) = menu.massPair v (q v) x :=
  menu.stationary_edge_pairing fixed quiet e
    (le_antisymm (menu.stationary_edge_energy fixed quiet e) (menu.stationary_path_energy fixed quiet back)) x

/-- In a recurrent component the physical covector of every nonzero stationary field detects
that field and annihilates each outgoing kernel with a legal return. -/
theorem not_mem_kernel_span_of_returns (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    (v : V) (nonzero : q v ≠ 0) (returns : ∀ w, Edge v w → Nonempty (Path Edge w v)) :
    q v ∉ Submodule.span ℝ (outgoingKernels menu.action v) := by
  apply not_mem_kernel_span_of_observation menu.action (fun t => menu.massPair t (q t)) v (q v)
    ((menu.massPair_metric v).pos _ nonzero).ne'
  intro w e z
  obtain ⟨back⟩ := returns w e
  exact menu.returning_edge_pairing fixed quiet e back z

/-- At a minimum-energy vertex, no linear combination of directions erased by finite legal
continuations can equal the nonzero stationary field. -/
theorem not_mem_future_kernel_span_at_minimum (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    (v : V) (nonzero : q v ≠ 0)
    (minimum : ∀ w, Path Edge v w → menu.massPair v (q v) (q v) ≤ menu.massPair w (q w) (q w)) :
    q v ∉ Submodule.span ℝ (futureKernels menu.action v) := by
  have killed : Submodule.span ℝ (futureKernels menu.action v) ≤ LinearMap.ker (menu.massPair v (q v)) := by
    apply Submodule.span_le.mpr
    rintro z ⟨w, p, hz⟩
    have tight := le_antisymm (menu.stationary_path_energy fixed quiet p) (minimum w p)
    exact LinearMap.mem_ker.mpr (by rw [← menu.stationary_path_pairing fixed quiet p tight, hz, map_zero])
  exact fun h => ((menu.massPair_metric v).pos _ nonzero).ne' (LinearMap.mem_ker.mp (killed h))

/-- On a return-connected menu every vertex detects its own nonzero stationary field
against the kernels of all finite continuations, without a finiteness hypothesis. -/
theorem not_mem_future_kernel_span_of_returns (fixed : menu.FixedSection q)
    (quiet : ∀ v, Stationary (menu.magnetic v) (menu.curl v) (q v))
    (v : V) (nonzero : q v ≠ 0) (returns : ∀ w, Path Edge v w → Nonempty (Path Edge w v)) :
    q v ∉ Submodule.span ℝ (futureKernels menu.action v) := by
  apply menu.not_mem_future_kernel_span_at_minimum fixed quiet v nonzero
  intro w p
  obtain ⟨back⟩ := returns w p
  exact menu.stationary_path_energy fixed quiet back

/-- A finite menu with a legal dwell at every vertex excludes the future-product kernel span
at some phase for a combined-fixed section that is nonzero at every vertex. -/
theorem dwell_excludes_future_kernel_span [Fintype V] [Nonempty V]
    (fixed : menu.FixedSection q) (dwell : menu.HasDwell) (nonzero : ∀ v, q v ≠ 0) :
    ∃ v, q v ∉ Submodule.span ℝ (futureKernels menu.action v) := by
  obtain ⟨v, _, small⟩ :=
    Finset.univ.exists_min_image (fun v : V => menu.massPair v (q v) (q v)) Finset.univ_nonempty
  exact ⟨v, menu.not_mem_future_kernel_span_at_minimum fixed (menu.stationary_of_dwell fixed dwell)
    v (nonzero v) (fun w _ => small w (Finset.mem_univ w))⟩

/-- In particular, a dwell-admitted finite Whitney menu excludes the outgoing-kernel
obstruction for every nonvanishing combined-stationary section. -/
theorem dwell_excludes_kernel_span [Fintype V] [Nonempty V]
    (fixed : menu.FixedSection q) (dwell : menu.HasDwell) (nonzero : ∀ v, q v ≠ 0) :
    ∃ v, q v ∉ Submodule.span ℝ (outgoingKernels menu.action v) := by
  obtain ⟨v, outside⟩ := menu.dwell_excludes_future_kernel_span fixed dwell nonzero
  exact ⟨v, fun h => outside (Submodule.span_mono (outgoingKernels_subset_futureKernels menu.action v) h)⟩

end PhysicalMenu
end Menu

end Max.RemeshingNeutralPhase

/-- info: 'Max.RemeshingNeutralPhase.not_mem_kernel_span_of_observation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.not_mem_kernel_span_of_observation

/-- info: 'Max.RemeshingNeutralPhase.stationary_iff_curl_adjoint_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.stationary_iff_curl_adjoint_zero

/-- info: 'Max.RemeshingNeutralPhase.step_fixed_iff_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.step_fixed_iff_stationary

/-- info: 'Max.RemeshingNeutralPhase.stationary_loaded_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.stationary_loaded_pairing

/-- info: 'Max.RemeshingNeutralPhase.PhysicalMenu.not_mem_kernel_span_of_flux' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.PhysicalMenu.not_mem_kernel_span_of_flux

/-- info: 'Max.RemeshingNeutralPhase.PhysicalMenu.stationary_of_dwell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.PhysicalMenu.stationary_of_dwell

/-- info: 'Max.RemeshingNeutralPhase.PhysicalMenu.returning_edge_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.PhysicalMenu.returning_edge_pairing

/-- info: 'Max.RemeshingNeutralPhase.PhysicalMenu.not_mem_kernel_span_of_returns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.PhysicalMenu.not_mem_kernel_span_of_returns

/-- info: 'Max.RemeshingNeutralPhase.PhysicalMenu.not_mem_future_kernel_span_of_returns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.PhysicalMenu.not_mem_future_kernel_span_of_returns

/-- info: 'Max.RemeshingNeutralPhase.PhysicalMenu.dwell_excludes_future_kernel_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.PhysicalMenu.dwell_excludes_future_kernel_span

/-- info: 'Max.RemeshingNeutralPhase.PhysicalMenu.dwell_excludes_kernel_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingNeutralPhase.PhysicalMenu.dwell_excludes_kernel_span
