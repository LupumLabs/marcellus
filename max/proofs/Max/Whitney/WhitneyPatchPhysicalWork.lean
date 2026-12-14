import Max.Whitney.WhitneyPatchFrame

/-! Signed Whitney work rows assembled from physical tetrahedral moments. -/

namespace Max.WhitneyPatchPhysicalWork

open AffineTetrahedralOverlap MeasureTheory TetrahedronMoments
open WhitneyPatchFrame WhitneyTetrahedralMoments
open scoped Classical

set_option autoImplicit false

variable {C E W : Type*} {cells : C → Tet}

private def pieceBasisWorkQ (child source target : Tet)
    (a b : Option (Fin 4 × Fin 4)) : ℚ :=
  match a, b with
  | some a, some b => pieceWorkQ child source target a.1 a.2 b.1 b.2
  | _, _ => 0

/-- One self-overlap entry in ticks, in test-edge then trial-edge order. -/
def cellWorkQ (frame : Frame cells E) (c : C) (e f : E) : ℚ :=
  pieceBasisWorkQ (cells c) (cells c) (cells c) (frame.incident c e) (frame.incident c f)

private theorem integral_basis_dot (frame : Frame cells E) (c : C) (e f : E) :
    (∫ p in carrier (cells c), frame.basis c e p ⬝ᵥ frame.basis c f p) =
      (cellWorkQ frame c e f : ℝ) := by
  cases he : frame.incident c e <;> cases hf : frame.incident c f <;>
    simp [Frame.basis, cellWorkQ, pieceBasisWorkQ, he, hf, integral_whitney_dot]

private theorem continuous_basis_component (frame : Frame cells E) (c : C) (e : E) (k : Fin 3) :
    Continuous (fun p => frame.basis c e p k) := by
  cases he : frame.incident c e with
  | none =>
      simpa [Frame.basis, he] using (continuous_const : Continuous (fun _ : Point => (0 : ℝ)))
  | some pair =>
      rcases pair with ⟨a, b⟩
      simp only [Frame.basis, he, whitney, weight, Plane.atPoint, Fin.sum_univ_three, coord,
        Matrix.cons_val]
      fun_prop

private theorem integral_field_dot {D F : Type*} {other : D → Tet} [Fintype E] [Fintype F]
    (left : Frame cells E) (right : Frame other F) (c : C) (d : D)
    (x : E → ℝ) (y : F → ℝ) (s : Set Point) (hs : IsCompact s) :
    (∫ p in s, left.field c x p ⬝ᵥ right.field d y p) =
      ∑ e, ∑ f, (x e * y f) * ∫ p in s, left.basis c e p ⬝ᵥ right.basis d f p := by
  have expand (p : Point) : left.field c x p ⬝ᵥ right.field d y p =
      ∑ e, ∑ f, (x e * y f) * (left.basis c e p ⬝ᵥ right.basis d f p) := by
    simp only [Frame.field]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, mul_assoc]
  have cont (e : E) (f : F) : Continuous (fun p =>
      (x e * y f) * (left.basis c e p ⬝ᵥ right.basis d f p)) :=
    continuous_const.mul (continuous_finsetSum _ fun k _ =>
      (continuous_basis_component left c e k).mul (continuous_basis_component right d f k))
  simp_rw [expand]
  rw [integral_finsetSum _ fun e _ =>
    (continuous_finsetSum _ fun f _ => cont e f).continuousOn.integrableOn_compact hs]
  simp_rw [integral_finsetSum _ (fun f _ => (cont _ f).continuousOn.integrableOn_compact hs),
    integral_const_mul]

variable [Fintype E]

/-- Assemble the signed target tests on the owned cells. A physical tick has length h. -/
def targetWork (frame : Frame cells E) (tests : W → E → ℝ) (cellsOwned : Finset C) (h : ℝ) :
    (E → ℝ) →ₗ[ℝ] (W → ℝ) :=
  LinearMap.pi fun w => h • ∑ c ∈ cellsOwned, ∑ e, ∑ f,
    (tests w e * (cellWorkQ frame c e f : ℝ)) • LinearMap.proj f

theorem targetWork_apply (frame : Frame cells E) (tests : W → E → ℝ)
    (cellsOwned : Finset C) (h : ℝ) (x : E → ℝ) (w : W) :
    targetWork frame tests cellsOwned h x w =
      h * ∑ c ∈ cellsOwned, ∑ e, ∑ f, tests w e * (cellWorkQ frame c e f : ℝ) * x f := by
  simp only [targetWork, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, smul_eq_mul]

/-- The chart work map uses just the active edge coefficients of its owner cells. -/
noncomputable def localWork (frame : Frame cells E) (tests : W → E → ℝ) (cellsOwned : Finset C) (h : ℝ) :
    (frame.active cellsOwned → ℝ) →ₗ[ℝ] (W → ℝ) :=
  (targetWork frame tests cellsOwned h).comp (extend (frame.active cellsOwned))

/-- Each assembled work row is the physical signed integral for every target field. -/
theorem targetWork_eq_integral (frame : Frame cells E) (tests : W → E → ℝ)
    (cellsOwned : Finset C) (h : ℝ) (hh : 0 < h) (x : E → ℝ) (w : W) :
    targetWork frame tests cellsOwned h x w =
      ∑ c ∈ cellsOwned, ∫ p in (fun q : Point => h • q) '' carrier (cells c),
        scaledForm h (frame.field c (tests w)) p ⬝ᵥ scaledForm h (frame.field c x) p := by
  rw [targetWork_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [scaled_work h hh _ (compact_carrier (cells c)).measurableSet,
    integral_field_dot _ _ _ _ _ _ _ (compact_carrier (cells c))]
  apply congrArg (fun t : ℝ => h * t)
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [integral_basis_dot]
  ring

/-- Owner-local work has the same integral, using the zero-extended local field. -/
theorem localWork_eq_integral (frame : Frame cells E) (tests : W → E → ℝ)
    (cellsOwned : Finset C) (h : ℝ) (hh : 0 < h) (x : frame.active cellsOwned → ℝ) (w : W) :
    localWork frame tests cellsOwned h x w =
      ∑ c ∈ cellsOwned, ∫ p in (fun q : Point => h • q) '' carrier (cells c),
        scaledForm h (frame.field c (tests w)) p ⬝ᵥ
          scaledForm h (frame.field c (extend (frame.active cellsOwned) x)) p :=
  targetWork_eq_integral frame tests cellsOwned h hh _ w

theorem targetWork_extend_restrict (frame : Frame cells E) (tests : W → E → ℝ)
    (cellsOwned : Finset C) (h : ℝ) (x : E → ℝ) :
    targetWork frame tests cellsOwned h (extend (frame.active cellsOwned) (fun e => x e.val)) =
      targetWork frame tests cellsOwned h x := by
  funext w
  simp only [targetWork_apply]
  apply congrArg (fun t : ℝ => h * t)
  refine Finset.sum_congr rfl fun c hc =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : f ∈ frame.active cellsOwned
  · simp [hf]
  · simp [hf, cellWorkQ, pieceBasisWorkQ, frame.absent hc hf]

/-- Restricting a global field to the patch supports accounts for each work contribution once. -/
theorem partition_work [Fintype C] (frame : Frame cells E)
    (tests : W → E → ℝ) (owner : C → Bool) (h : ℝ) (x : E → ℝ) :
    localWork frame tests (owned owner false) h (fun e => x e.val) +
        localWork frame tests (owned owner true) h (fun e => x e.val) =
      targetWork frame tests Finset.univ h x := by
  funext w
  simp only [Pi.add_apply, localWork, LinearMap.comp_apply, targetWork_extend_restrict,
    targetWork_apply]
  rw [← mul_add, sum_owned]

section Original

variable {S F K : Type*} {source : S → Tet} [DecidableEq S] [DecidableEq C] [Fintype K]

/-- One signed mixed Gram entry in ticks, summed over the assigned refinement pieces. -/
def crossWorkQ (sourceFrame : Frame source F) (targetFrame : Frame cells E)
    (child : K → Tet) (row : K → S) (col : K → C) (i : S) (j : C) (e : F) (f : E) : ℚ :=
  ∑ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j),
    pieceBasisWorkQ (child k) (source i) (cells j) (sourceFrame.incident i e)
      (targetFrame.incident j f)

omit [Fintype E] in
private theorem integral_overlap_basis_dot {child : K → Tet} {row : K → S} {col : K → C}
    (cert : Certificate source cells child row col) (sourceFrame : Frame source F)
    (targetFrame : Frame cells E) (i : S) (j : C) (e : F) (f : E) :
    (∫ p in carrier (source i) ∩ carrier (cells j),
      sourceFrame.basis i e p ⬝ᵥ targetFrame.basis j f p) =
        (crossWorkQ sourceFrame targetFrame child row col i j e f : ℝ) := by
  cases he : sourceFrame.incident i e <;> cases hf : targetFrame.incident j f <;>
    simp [Frame.basis, crossWorkQ, pieceBasisWorkQ, he, hf, overlap_work cert]

variable [Fintype S] [Fintype C] [Fintype F]

/-- The exact signed source work evaluated against the original tests on the target frame. -/
def originalWork (sourceFrame : Frame source F) (targetFrame : Frame cells E)
    (tests : W → E → ℝ) (child : K → Tet) (row : K → S) (col : K → C) (h : ℝ) :
    (F → ℝ) →ₗ[ℝ] (W → ℝ) :=
  LinearMap.pi fun w => h • ∑ i, ∑ j, ∑ e, ∑ f,
    (tests w f * (crossWorkQ sourceFrame targetFrame child row col i j e f : ℝ)) • LinearMap.proj e

theorem originalWork_apply (sourceFrame : Frame source F) (targetFrame : Frame cells E)
    (tests : W → E → ℝ) (child : K → Tet) (row : K → S) (col : K → C) (h : ℝ)
    (x : F → ℝ) (w : W) :
    originalWork sourceFrame targetFrame tests child row col h x w =
      h * ∑ i, ∑ j, ∑ e, ∑ f,
        tests w f * (crossWorkQ sourceFrame targetFrame child row col i j e f : ℝ) * x e := by
  simp only [originalWork, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, smul_eq_mul]

/-- The certified cross Gram gives the physical signed work for any original source vector. -/
theorem originalWork_eq_integral {child : K → Tet} {row : K → S} {col : K → C}
    (cert : Certificate source cells child row col) (sourceFrame : Frame source F)
    (targetFrame : Frame cells E) (tests : W → E → ℝ) (h : ℝ) (hh : 0 < h)
    (x : F → ℝ) (w : W) :
    originalWork sourceFrame targetFrame tests child row col h x w =
      ∑ i, ∑ j, ∫ p in (fun q : Point => h • q) '' (carrier (source i) ∩ carrier (cells j)),
        scaledForm h (sourceFrame.field i x) p ⬝ᵥ scaledForm h (targetFrame.field j (tests w)) p := by
  rw [originalWork_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have compact := (compact_carrier (source i)).inter (compact_carrier (cells j))
  rw [scaled_work h hh _ compact.measurableSet, integral_field_dot _ _ _ _ _ _ _ compact]
  apply congrArg (fun t : ℝ => h * t)
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [integral_overlap_basis_dot cert]
  ring

end Original

end Max.WhitneyPatchPhysicalWork

/-- info: 'Max.WhitneyPatchPhysicalWork.targetWork_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalWork.targetWork_eq_integral

/-- info: 'Max.WhitneyPatchPhysicalWork.partition_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalWork.partition_work

/-- info: 'Max.WhitneyPatchPhysicalWork.originalWork_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchPhysicalWork.originalWork_eq_integral
