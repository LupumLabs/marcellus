import Max.Whitney.WorkCurlCondensationComposition
import Max.Whitney.WorkCurlBudget

/-! Soundness of the retained-row stationary charts used by the two-patch curl checker. -/

namespace Max.PatchCurlChartSoundness

open LinearMap (BilinForm)
open WorkCurlCondensation

set_option autoImplicit false

variable {F V S T W : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup S] [Module F S]
  [AddCommGroup T] [Module F T] [AddCommGroup W] [Module F W]

/-- The right inverse, full-port factorization and mixed energy factorization checked by a chart.
The row map `P` may omit dependent trace and signed-work rows. -/
structure Chart (A : BilinForm F V) (trace : V →ₗ[F] T) (work : V →ₗ[F] W) (P : V →ₗ[F] S) where
  lift : S →ₗ[F] V
  project : ∀ s, P (lift s) = s
  traceFactor : ∀ v, trace v = trace (lift (P v))
  workFactor : ∀ v, work v = work (lift (P v))
  energyFactor : ∀ s v, A (lift s) v = A (lift s) (lift (P v))

variable {A : BilinForm F V} {trace : V →ₗ[F] T} {work : V →ₗ[F] W} {P : V →ₗ[F] S}

namespace Chart

/-- Testing the chart on coordinate bases suffices. The final premise is checked for each
entry of `Lᵀ A = (Lᵀ A L) P`, including columns discarded by the projection. -/
def ofBasis {I J : Type*} (v : Module.Basis I F V) (s : Module.Basis J F S) (L : S →ₗ[F] V)
    (right : ∀ j, P (L (s j)) = s j)
    (tr : ∀ i, trace (v i) = trace (L (P (v i))))
    (wk : ∀ i, work (v i) = work (L (P (v i))))
    (station : ∀ j i, A (L (s j)) (v i) = A (L (s j)) (L (P (v i)))) :
    Chart A trace work P where
  lift := L
  project := LinearMap.congr_fun (s.ext (f₁ := P.comp L) (f₂ := LinearMap.id) right)
  traceFactor := LinearMap.congr_fun (v.ext (f₁ := trace) (f₂ := (trace.comp L).comp P) tr)
  workFactor := LinearMap.congr_fun (v.ext (f₁ := work) (f₂ := (work.comp L).comp P) wk)
  energyFactor := by
    have eq : A.compl₁₂ L LinearMap.id = A.compl₁₂ L (L.comp P) := by
      apply s.ext
      intro j
      exact v.ext (station j)
    exact fun q w => LinearMap.congr_fun (LinearMap.congr_fun eq q) w

/-- The checked lift is stationary against the entire kernel of the retained rows. -/
def sectionOf (c : Chart A trace work P) : StationarySection A P where
  lift := c.lift
  project := c.project
  stationary s k hk := by rw [c.energyFactor s k, hk, map_zero, map_zero]

/-- Reduced equilibrium of a lifted adjoint is full equilibrium for every local variation. -/
theorem adjoint_iff (c : Chart A trace work P) (z : S) (y : W →ₗ[F] F) (reaction : T →ₗ[F] F) :
    (∀ q, c.sectionOf.reducedForm z q = y (work (c.lift q)) + reaction (trace (c.lift q))) ↔
      ∀ v, A (c.lift z) v = y (work v) + reaction (trace v) := by
  constructor
  · intro reduced v
    rw [c.energyFactor z v, c.workFactor v, c.traceFactor v]
    exact reduced (P v)
  · intro full q
    exact full (c.lift q)

end Chart

variable {V₂ S₂ : Type*} [AddCommGroup V₂] [Module F V₂] [AddCommGroup S₂] [Module F S₂]
  {A₂ : BilinForm F V₂} {trace₂ : V₂ →ₗ[F] T} {work₂ : V₂ →ₗ[F] W} {P₂ : V₂ →ₗ[F] S₂}

/-- The trace difference for a pair of coordinate fields, in the global edge orientation. -/
def traceJump (left : V →ₗ[F] T) (right : V₂ →ₗ[F] T) : (V × V₂) →ₗ[F] T :=
  left.coprod (-right)

@[simp] theorem traceJump_apply (x : V × V₂) :
    traceJump trace trace₂ x = trace x.1 - trace₂ x.2 := by
  simp [traceJump, sub_eq_add_neg]

theorem mem_trace_kernel (x : V × V₂) :
    x ∈ LinearMap.ker (traceJump trace trace₂) ↔ trace x.1 = trace₂ x.2 := by
  rw [LinearMap.mem_ker, traceJump_apply, sub_eq_zero]

/-- The local witnesses in the checked charts share a trace and a work multiplier.
The interface force enters the two local equations with opposite signs. -/
structure ReducedAdjoint (c : Chart A trace work P) (d : Chart A₂ trace₂ work₂ P₂)
    (z : S) (u : S₂) (y : W →ₗ[F] F) (reaction : T →ₗ[F] F) : Prop where
  matchTrace : trace (c.lift z) = trace₂ (d.lift u)
  left : ∀ q, c.sectionOf.reducedForm z q = y (work (c.lift q)) + reaction (trace (c.lift q))
  right : ∀ q, d.sectionOf.reducedForm u q = y (work₂ (d.lift q)) - reaction (trace₂ (d.lift q))

namespace ReducedAdjoint

variable {c : Chart A trace work P} {d : Chart A₂ trace₂ work₂ P₂}
  {z : S} {u : S₂} {y : W →ₗ[F] F} {reaction : T →ₗ[F] F}

/-- The native energy loop tests rows of the reduced Gram against each reduced adjoint.
Symmetry gives the covector equation on each chart basis and hence on every variation. -/
theorem ofBasis {I J : Type*} (basis : Module.Basis I F S) (basis₂ : Module.Basis J F S₂)
    (symm : A.IsSymm) (symm₂ : A₂.IsSymm) (shared : trace (c.lift z) = trace₂ (d.lift u))
    (left : ∀ i, c.sectionOf.reducedForm (basis i) z =
      y (work (c.lift (basis i))) + reaction (trace (c.lift (basis i))))
    (right : ∀ j, d.sectionOf.reducedForm (basis₂ j) u =
      y (work₂ (d.lift (basis₂ j))) - reaction (trace₂ (d.lift (basis₂ j)))) :
    ReducedAdjoint c d z u y reaction := by
  refine ⟨shared, ?_, ?_⟩
  · have eq : c.sectionOf.reducedForm z = (y.comp work + reaction.comp trace).comp c.lift := by
      apply basis.ext
      intro i
      exact (symm.eq (c.lift z) (c.lift (basis i))).trans (left i)
    exact LinearMap.congr_fun eq
  · have eq : d.sectionOf.reducedForm u = (y.comp work₂ - reaction.comp trace₂).comp d.lift := by
      apply basis₂.ext
      intro j
      exact (symm₂.eq (d.lift u) (d.lift (basis₂ j))).trans (right j)
    exact LinearMap.congr_fun eq

/-- Both local equilibrium equations hold for arbitrary independent full-patch variations. -/
theorem full_local (h : ReducedAdjoint c d z u y reaction) :
    (∀ v, A (c.lift z) v = y (work v) + reaction (trace v)) ∧
      (∀ w, A₂ (d.lift u) w = y (work₂ w) - reaction (trace₂ w)) := by
  refine ⟨(c.adjoint_iff z y reaction).mp h.left, ?_⟩
  simpa only [LinearMap.neg_apply, ← sub_eq_add_neg] using
    (d.adjoint_iff u y (-reaction)).mp (by
      simpa only [LinearMap.neg_apply, ← sub_eq_add_neg] using h.right)

/-- A trace-compatible adjoint field in the full coordinate space. -/
def glued (h : ReducedAdjoint c d z u y reaction) : LinearMap.ker (traceJump trace trace₂) :=
  ⟨(c.lift z, d.lift u), (mem_trace_kernel _).mpr h.matchTrace⟩

/-- The reactions cancel on every glued variation, giving the global work-curl adjoint. -/
theorem equilibrated (h : ReducedAdjoint c d z u y reaction) :
    WorkCurlBudget.Equilibrated (sumForm A A₂) (LinearMap.ker (traceJump trace trace₂)).subtype
      ((work.coprod work₂).comp (LinearMap.ker (traceJump trace trace₂)).subtype)
      h.glued.val y := by
  intro v
  change A (c.lift z) v.val.1 + A₂ (d.lift u) v.val.2 = y (work v.val.1 + work₂ v.val.2)
  rw [h.full_local.1, h.full_local.2, (mem_trace_kernel _).mp v.property, map_add]
  abel

end ReducedAdjoint

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F]

/-- Glued full fields with the prescribed total work and a closed squared budget exist
exactly when such a pair exists in the two retained charts. -/
theorem primal_budget_iff (c : Chart A trace work P) (d : Chart A₂ trace₂ work₂ P₂)
    (psd : A.IsPosSemidef) (psd₂ : A₂.IsPosSemidef) (b : W) (budget : F) :
    (∃ x w, trace x = trace₂ w ∧ work x + work₂ w = b ∧ A x x + A₂ w w ≤ budget) ↔
      ∃ s q, trace (c.lift s) = trace₂ (d.lift q) ∧ work (c.lift s) + work₂ (d.lift q) = b ∧
        c.sectionOf.reducedForm s s + d.sectionOf.reducedForm q q ≤ budget := by
  constructor
  · rintro ⟨x, w, ht, hw, he⟩
    refine ⟨P x, P₂ w, ?_, ?_, (add_le_add (c.sectionOf.minimal psd x)
      (d.sectionOf.minimal psd₂ w)).trans he⟩
    · rw [← c.traceFactor x, ← d.traceFactor w, ht]
    · rw [← c.workFactor x, ← d.workFactor w, hw]
  · rintro ⟨s, q, ht, hw, he⟩
    exact ⟨c.lift s, d.lift q, ht, hw, he⟩

/-- A strict product test excludes every feasible full field at this budget.
At zero energy, a nonzero pairing excludes the work itself. -/
theorem ReducedAdjoint.excludes {c : Chart A trace work P} {d : Chart A₂ trace₂ work₂ P₂}
    {z : S} {u : S₂} {y : W →ₗ[F] F} {reaction : T →ₗ[F] F}
    (h : ReducedAdjoint c d z u y reaction) (psd : A.IsPosSemidef) (psd₂ : A₂.IsPosSemidef)
    (b : W) (budget : F)
    (strict : budget * (c.sectionOf.reducedForm z z + d.sectionOf.reducedForm u u) < (y b)^2) :
    ¬ ∃ x w, trace x = trace₂ w ∧ work x + work₂ w = b ∧ A x x + A₂ w w ≤ budget := by
  rintro ⟨x, w, ht, hw, he⟩
  let v : LinearMap.ker (traceJump trace trace₂) := ⟨(x,w), (mem_trace_kernel _).mpr ht⟩
  have bound := WorkCurlBudget.lower_product (sumForm_isPosSemidef psd psd₂) h.equilibrated
    (v := v) (b := b) hw
  change (y b)^2 ≤ (c.sectionOf.reducedForm z z + d.sectionOf.reducedForm u u) * (A x x + A₂ w w) at bound
  have nonneg : 0 ≤ c.sectionOf.reducedForm z z + d.sectionOf.reducedForm u u :=
    add_nonneg ((c.sectionOf.reducedForm_isPosSemidef psd).isNonneg.nonneg z)
      ((d.sectionOf.reducedForm_isPosSemidef psd₂).isNonneg.nonneg u)
  exact (not_lt_of_ge (bound.trans (mul_le_mul_of_nonneg_left he nonneg))) (by
    simpa only [mul_comm budget] using strict)

end Ordered

namespace ActiveEdges

variable {E : Type*} (left right : Set E)

/-- Restriction of one global edge coefficient vector to the two active-edge lists.
Edges retain their global orientation in both restrictions. -/
def restrictPair : (E → F) →ₗ[F] ((left → F) × (right → F)) :=
  (LinearMap.funLeft F F Subtype.val).prod (LinearMap.funLeft F F Subtype.val)

/-- Trace on the left copy of the shared edges. -/
def leftTrace : (left → F) →ₗ[F] ((left ∩ right : Set E) → F) :=
  LinearMap.funLeft F F (fun e => ⟨e.val, e.property.1⟩)

/-- Trace on the right copy of the shared edges, in the same edge order. -/
def rightTrace : (right → F) →ₗ[F] ((left ∩ right : Set E) → F) :=
  LinearMap.funLeft F F (fun e => ⟨e.val, e.property.2⟩)

/-- Every trace-matched pair of patch coefficients comes from one global vector,
including cases with no shared edges or empty local coefficient spaces. -/
theorem range_restrictPair_eq_ker :
    LinearMap.range (restrictPair (F := F) left right) =
      LinearMap.ker (traceJump (leftTrace left right) (rightTrace left right)) := by
  classical
  ext p
  rw [mem_trace_kernel]
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro matched
    let g (e : E) : F := if hl : e ∈ left then p.1 ⟨e, hl⟩
      else if hr : e ∈ right then p.2 ⟨e, hr⟩ else 0
    refine ⟨g, Prod.ext ?_ ?_⟩
    · funext e
      change g e.val = p.1 e
      simp [g, e.property]
    · funext e
      change g e.val = p.2 e
      by_cases hl : e.val ∈ left
      · simpa only [g, dif_pos hl, leftTrace, rightTrace, LinearMap.funLeft_apply] using congrFun matched ⟨e.val, hl, e.property⟩
      · simp [g, hl, e.property]

/-- Forms local blocks into a global energy by evaluating both restrictions. -/
theorem global_primal_iff [LinearOrder F] [IsStrictOrderedRing F] {AL : BilinForm F (left → F)} {AR : BilinForm F (right → F)}
    {wl : (left → F) →ₗ[F] W} {wr : (right → F) →ₗ[F] W}
    {pl : (left → F) →ₗ[F] S} {pr : (right → F) →ₗ[F] S₂}
    (c : Chart AL (leftTrace left right) wl pl) (d : Chart AR (rightTrace left right) wr pr)
    (psd : AL.IsPosSemidef) (psd₂ : AR.IsPosSemidef) (b : W) (budget : F) :
    (∃ g : E → F, let p := restrictPair left right g
      wl p.1 + wr p.2 = b ∧ sumForm AL AR p p ≤ budget) ↔
      ∃ s q, leftTrace left right (c.lift s) = rightTrace left right (d.lift q) ∧
        wl (c.lift s) + wr (d.lift q) = b ∧
        c.sectionOf.reducedForm s s + d.sectionOf.reducedForm q q ≤ budget := by
  rw [← primal_budget_iff c d psd psd₂]
  constructor
  · rintro ⟨g, hw, he⟩
    exact ⟨(restrictPair left right g).1, (restrictPair left right g).2, rfl, hw, he⟩
  · rintro ⟨x, w, ht, hw, he⟩
    have inRange : (x,w) ∈ LinearMap.range (restrictPair left right) := by
      rw [range_restrictPair_eq_ker, mem_trace_kernel]
      exact ht
    obtain ⟨g, hg⟩ := inRange
    exact ⟨g, by simpa only [hg] using hw, by simpa only [hg, sumForm_apply] using he⟩

/-- Reconstruct the global adjoint coefficients and obtain the equilibrium on every global
target variation. Both energy and work are assembled using the same restrictions. -/
theorem exists_global_adjoint {AL : BilinForm F (left → F)} {AR : BilinForm F (right → F)}
    {wl : (left → F) →ₗ[F] W} {wr : (right → F) →ₗ[F] W}
    {pl : (left → F) →ₗ[F] S} {pr : (right → F) →ₗ[F] S₂}
    {c : Chart AL (leftTrace left right) wl pl} {d : Chart AR (rightTrace left right) wr pr}
    {z : S} {u : S₂} {y : W →ₗ[F] F} {reaction : ((left ∩ right : Set E) → F) →ₗ[F] F}
    (h : ReducedAdjoint c d z u y reaction) :
    ∃ g : E → F, restrictPair left right g = (c.lift z, d.lift u) ∧
      WorkCurlBudget.Equilibrated (sumForm AL AR) (restrictPair left right)
        ((wl.coprod wr).comp (restrictPair left right)) (restrictPair left right g) y := by
  have mem : (c.lift z, d.lift u) ∈ LinearMap.range (restrictPair left right) := by
    rw [range_restrictPair_eq_ker, mem_trace_kernel]
    exact h.matchTrace
  obtain ⟨g, hg⟩ := mem
  refine ⟨g, hg, ?_⟩
  rw [hg]
  intro v
  exact h.equilibrated ⟨restrictPair left right v, (mem_trace_kernel _).mpr rfl⟩

end ActiveEdges

namespace Standing

private def flatForm : BilinForm ℚ ℚ := 0
private def zeroRow : ℚ →ₗ[ℚ] ℚ := 0

private def flatChart : Chart flatForm zeroRow zeroRow (LinearMap.id : ℚ →ₗ[ℚ] ℚ) where
  lift := LinearMap.id
  project _ := rfl
  traceFactor _ := rfl
  workFactor _ := rfl
  energyFactor _ _ := rfl

/-- A zero work row and a unit receipt yield a strict obstruction with zero curl energy. -/
theorem zero_energy_excludes_unreachable (budget : ℚ) :
    ¬ ∃ x w, zeroRow x = zeroRow w ∧ zeroRow x + zeroRow w = 1 ∧
      flatForm x x + flatForm w w ≤ budget := by
  have psd : flatForm.IsPosSemidef := ⟨⟨by simp [flatForm]⟩, ⟨by simp [flatForm]⟩⟩
  have witness : ReducedAdjoint flatChart flatChart 0 0 LinearMap.id (0 : ℚ →ₗ[ℚ] ℚ) := by
    constructor <;> simp [flatForm, zeroRow, Chart.sectionOf, StationarySection.reducedForm]
  apply witness.excludes psd psd 1 budget
  norm_num [flatForm, Chart.sectionOf, StationarySection.reducedForm]

end Standing

end Max.PatchCurlChartSoundness

/-- info: 'Max.PatchCurlChartSoundness.Chart.ofBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.Chart.ofBasis

/-- info: 'Max.PatchCurlChartSoundness.Chart.sectionOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.Chart.sectionOf

/-- info: 'Max.PatchCurlChartSoundness.ReducedAdjoint.ofBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.ReducedAdjoint.ofBasis

/-- info: 'Max.PatchCurlChartSoundness.ReducedAdjoint.full_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.ReducedAdjoint.full_local

/-- info: 'Max.PatchCurlChartSoundness.ReducedAdjoint.equilibrated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.ReducedAdjoint.equilibrated

/-- info: 'Max.PatchCurlChartSoundness.primal_budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.primal_budget_iff

/-- info: 'Max.PatchCurlChartSoundness.ReducedAdjoint.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.ReducedAdjoint.excludes

/-- info: 'Max.PatchCurlChartSoundness.ActiveEdges.range_restrictPair_eq_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.ActiveEdges.range_restrictPair_eq_ker

/-- info: 'Max.PatchCurlChartSoundness.ActiveEdges.global_primal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.ActiveEdges.global_primal_iff

/-- info: 'Max.PatchCurlChartSoundness.ActiveEdges.exists_global_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchCurlChartSoundness.ActiveEdges.exists_global_adjoint
