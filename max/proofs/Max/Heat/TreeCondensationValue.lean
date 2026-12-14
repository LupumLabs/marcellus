import Max.Whitney.WorkCurlCondensation
import Mathlib.Algebra.Order.Ring.WithTop

/-! # Partial quadratic values

A partial quadratic value on `X` is a subspace domain with a positive semidefinite form. Its
value is the form on the domain and `+∞` off it. Budgets are closed, so the predicate
`Admits q x β` carries the whole value function. Singular forms are allowed throughout.

Hypothesis ledger for the tree condensation campaign (modules `TreeCondensation*`):
* H1 proved here: closure under pullback (`val_pullback`), sum with intersected domains
  (`val_add`, `val_sum`) and exact infimal projection along any linear map
  (`exists_isInfProj`, attained by `IsInfProj.attain`, with `IsInfProj.isGLB`).
* H2 proved, refuted and corrected in `TreeCondensationSchur`.
* H3 refuted and H3' proved in `TreeCondensationRegressions` and `TreeCondensationTree`.
* H4 and its strong form refuted, H4' proved in `TreeCondensationExchange`.
* H5 proved for every rooted patch tree in `TreeCondensationTree`.
* H6 proved in `TreeCondensationTree` for sibling reorders and root moves along edges.
* H7 proved (counterexample) in `TreeCondensationRegressions`.
* H8 soundness and completeness proved, reaction-free candidate refuted, in
  `TreeCondensationDual`.
* H9 proved in `TreeCondensationHeight`.
-/

namespace Max.TreeCondensation

open LinearMap (BilinForm)

set_option autoImplicit false

variable {R : Type*} [Field R] [LinearOrder R]

section Def

variable (R) (X : Type*) [AddCommGroup X] [Module R X]

/-- A subspace domain with a positive semidefinite form on the ambient space. -/
structure PartialQuad where
  dom : Submodule R X
  form : BilinForm R X
  psd : form.IsPosSemidef

end Def

variable {X Y Z : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

namespace PartialQuad

@[ext] theorem ext {q r : PartialQuad R X} (hd : q.dom = r.dom) (hf : q.form = r.form) :
    q = r := by
  cases q
  cases r
  cases hd
  cases hf
  rfl

/-- The closed budget `β` is met at `x`. -/
def Admits (q : PartialQuad R X) (x : X) (β : R) : Prop := x ∈ q.dom ∧ q.form x x ≤ β

open scoped Classical in
/-- The extended value, `+∞` off the domain. -/
noncomputable def val (q : PartialQuad R X) (x : X) : WithTop R :=
  if x ∈ q.dom then ((q.form x x : R) : WithTop R) else ⊤

variable {q r : PartialQuad R X} {x : X} {β : R}

theorem nonneg (q : PartialQuad R X) (x : X) : 0 ≤ q.form x x := q.psd.isNonneg.nonneg x

theorem val_of_mem (hx : x ∈ q.dom) : q.val x = (q.form x x : WithTop R) := by
  simp [val, hx]

theorem val_of_not_mem (hx : x ∉ q.dom) : q.val x = ⊤ := by
  simp [val, hx]

theorem val_eq_top_iff : q.val x = ⊤ ↔ x ∉ q.dom := by
  by_cases hx : x ∈ q.dom
  · simp [val_of_mem hx, hx]
  · simp [val_of_not_mem hx, hx]

theorem val_le_coe : q.val x ≤ (β : WithTop R) ↔ q.Admits x β := by
  by_cases hx : x ∈ q.dom
  · simp [val_of_mem hx, Admits, hx]
  · simp [val_of_not_mem hx, Admits, hx]

theorem Admits.mono {β γ : R} (h : q.Admits x β) (le : β ≤ γ) : q.Admits x γ :=
  ⟨h.1, h.2.trans le⟩

/-- Two values agree when they admit the same closed budgets at a point. -/
theorem val_eq_of_admits_iff (h : ∀ β, q.Admits x β ↔ r.Admits x β) : q.val x = r.val x := by
  by_cases hq : x ∈ q.dom
  · obtain ⟨hr, le⟩ := (h _).mp ⟨hq, le_rfl⟩
    have ge := ((h _).mpr ⟨hr, le_rfl⟩).2
    rw [val_of_mem hq, val_of_mem hr, le_antisymm le ge]
  · have hr : x ∉ r.dom := fun hr => hq ((h _).mpr ⟨hr, le_rfl⟩).1
    rw [val_of_not_mem hq, val_of_not_mem hr]

/-! ## Pullback -/

/-- Pullback along a linear map. The domain is the preimage. -/
def pullback (q : PartialQuad R Y) (f : X →ₗ[R] Y) : PartialQuad R X where
  dom := q.dom.comap f
  form := q.form.compl₁₂ f f
  psd := ⟨⟨fun x y => q.psd.isSymm.eq (f x) (f y)⟩, ⟨fun x => q.psd.isNonneg.nonneg (f x)⟩⟩

@[simp] theorem admits_pullback (q : PartialQuad R Y) (f : X →ₗ[R] Y) :
    (q.pullback f).Admits x β ↔ q.Admits (f x) β := Iff.rfl

/-- H1 proved, closure under pullback. -/
theorem val_pullback (q : PartialQuad R Y) (f : X →ₗ[R] Y) (x : X) :
    (q.pullback f).val x = q.val (f x) :=
  val_eq_of_admits_iff fun _ => Iff.rfl

/-! ## Sums on a common space -/

instance : Zero (PartialQuad R X) := ⟨⟨⊤, 0, LinearMap.BilinForm.isPosSemidef_zero⟩⟩

@[simp] theorem dom_zero : (0 : PartialQuad R X).dom = ⊤ := rfl
@[simp] theorem form_zero : (0 : PartialQuad R X).form = 0 := rfl

theorem val_zero (x : X) : (0 : PartialQuad R X).val x = 0 := by
  rw [val_of_mem (Submodule.mem_top)]
  rfl

section Sum

variable [IsStrictOrderedRing R]

instance : Add (PartialQuad R X) :=
  ⟨fun q r => ⟨q.dom ⊓ r.dom, q.form + r.form, q.psd.add r.psd⟩⟩


@[simp] theorem dom_add (q r : PartialQuad R X) : (q + r).dom = q.dom ⊓ r.dom := rfl
@[simp] theorem form_add (q r : PartialQuad R X) : (q + r).form = q.form + r.form := rfl

instance : AddCommMonoid (PartialQuad R X) where
  add_assoc a b c := ext (inf_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (top_inf_eq _) (zero_add _)
  add_zero a := ext (inf_top_eq _) (add_zero _)
  add_comm a b := ext (inf_comm _ _) (add_comm _ _)
  nsmul := nsmulRec

/-- H1 proved, closure under sums: domains intersect and values add in `WithTop`. -/
theorem val_add (q r : PartialQuad R X) (x : X) : (q + r).val x = q.val x + r.val x := by
  by_cases hq : x ∈ q.dom
  · by_cases hr : x ∈ r.dom
    · rw [val_of_mem (show x ∈ (q + r).dom from ⟨hq, hr⟩), val_of_mem hq, val_of_mem hr]
      rfl
    · rw [val_of_not_mem (fun h => hr (Submodule.mem_inf.mp h).2), val_of_not_mem hr,
        WithTop.add_top]
  · rw [val_of_not_mem (fun h => hq (Submodule.mem_inf.mp h).1), val_of_not_mem hq,
      WithTop.top_add]

theorem val_sum {ι : Type*} (s : Finset ι) (q : ι → PartialQuad R X) (x : X) :
    (∑ i ∈ s, q i).val x = ∑ i ∈ s, (q i).val x := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, val_zero]
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, val_add, ih]

theorem mem_dom_sum {ι : Type*} (s : Finset ι) (q : ι → PartialQuad R X) (x : X) :
    x ∈ (∑ i ∈ s, q i).dom ↔ ∀ i ∈ s, x ∈ (q i).dom := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, dom_add, Submodule.mem_inf, ih, Finset.forall_mem_cons]

/-- The form of a sum, as an additive map. -/
def formHom : PartialQuad R X →+ BilinForm R X where
  toFun := form
  map_zero' := rfl
  map_add' _ _ := rfl

theorem form_sum {ι : Type*} (s : Finset ι) (q : ι → PartialQuad R X) :
    (∑ i ∈ s, q i).form = ∑ i ∈ s, (q i).form :=
  map_sum (formHom (R := R) (X := X)) q s

end Sum

/-- The value `0` on a subspace and `+∞` elsewhere. Its pullback along a map is the
constraint that the map vanishes. -/
def zeroOn (L : Submodule R X) : PartialQuad R X := ⟨L, 0, LinearMap.BilinForm.isPosSemidef_zero⟩

@[simp] theorem zeroOn_dom (L : Submodule R X) : (zeroOn L).dom = L := rfl
@[simp] theorem zeroOn_form (L : Submodule R X) : (zeroOn L).form = 0 := rfl

/-- A total quadratic value from a positive semidefinite form. -/
def ofForm (A : BilinForm R X) (hA : A.IsPosSemidef) : PartialQuad R X := ⟨⊤, A, hA⟩

end PartialQuad

open PartialQuad

/-! ## Exact representation and infimal projection -/

/-- `q` is the exact minimum of the energies `S x` offered at each point. Every closed budget
is admitted by `q` exactly when some offered energy meets it. -/
def Represents (q : PartialQuad R X) (S : X → R → Prop) : Prop :=
  ∀ x β, q.Admits x β ↔ ∃ e, S x e ∧ e ≤ β

namespace Represents

variable {q r : PartialQuad R X} {S : X → R → Prop} (h : Represents q S)
include h

/-- On the domain the form value is offered and is the least offer. -/
theorem isLeast {x : X} (hx : x ∈ q.dom) : IsLeast {e | S x e} (q.form x x) := by
  obtain ⟨e, he, le⟩ := (h x _).mp ⟨hx, le_rfl⟩
  have ge : q.form x x ≤ e := ((h x e).mpr ⟨e, he, le_rfl⟩).2
  refine ⟨le_antisymm le ge ▸ he, fun e' he' => ((h x e').mpr ⟨e', he', le_rfl⟩).2⟩

/-- Off the domain nothing is offered: the value `+∞` is infeasibility. -/
theorem not_offered {x : X} (hx : x ∉ q.dom) (e : R) : ¬ S x e :=
  fun he => hx ((h x e).mpr ⟨e, he, le_rfl⟩).1

theorem nonneg {x : X} {e : R} (he : S x e) : 0 ≤ e :=
  (q.nonneg x).trans ((h x e).mpr ⟨e, he, le_rfl⟩).2

/-- The extended value is the greatest lower bound of the offers, `+∞` when there are none. -/
theorem isGLB (x : X) : IsGLB ((fun e : R => (e : WithTop R)) '' {e | S x e}) (q.val x) := by
  by_cases hx : x ∈ q.dom
  · obtain ⟨mem, low⟩ := h.isLeast hx
    rw [val_of_mem hx]
    refine ⟨?_, fun v hv => hv ⟨_, mem, rfl⟩⟩
    rintro _ ⟨e, he, rfl⟩
    exact WithTop.coe_le_coe.mpr (low he)
  · rw [val_of_not_mem hx]
    refine ⟨?_, fun _ _ => le_top⟩
    rintro _ ⟨e, he, rfl⟩
    exact (h.not_offered hx e he).elim

/-- The represented value function is unique. -/
theorem val_eq (h' : Represents r S) : q.val = r.val :=
  funext fun x => val_eq_of_admits_iff fun β => (h x β).trans (h' x β).symm

end Represents

/-- `q'` is the exact infimal projection of `q` along `f`. -/
def IsInfProj (q : PartialQuad R X) (f : X →ₗ[R] Y) (q' : PartialQuad R Y) : Prop :=
  Represents q' fun y e => ∃ x, f x = y ∧ x ∈ q.dom ∧ q.form x x = e

theorem isInfProj_iff {q : PartialQuad R X} {f : X →ₗ[R] Y} {q' : PartialQuad R Y} :
    IsInfProj q f q' ↔ ∀ y β, q'.Admits y β ↔ ∃ x, f x = y ∧ q.Admits x β := by
  refine forall_congr' fun y => forall_congr' fun β => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨_, ⟨x, rfl, hx, rfl⟩, le⟩
    exact ⟨x, rfl, hx, le⟩
  · rintro ⟨x, rfl, hx, le⟩
    exact ⟨_, ⟨x, rfl, hx, rfl⟩, le⟩

namespace IsInfProj

variable {q : PartialQuad R X} {f : X →ₗ[R] Y} {q' : PartialQuad R Y} (h : IsInfProj q f q')
include h

theorem admits_iff (y : Y) (β : R) : q'.Admits y β ↔ ∃ x, f x = y ∧ q.Admits x β :=
  isInfProj_iff.mp h y β

theorem le {x : X} (hx : x ∈ q.dom) : q'.Admits (f x) (q.form x x) :=
  (h.admits_iff _ _).mpr ⟨x, rfl, hx, le_rfl⟩

theorem val_le (x : X) : q'.val (f x) ≤ q.val x := by
  by_cases hx : x ∈ q.dom
  · rw [val_of_mem hx]
    exact val_le_coe.mpr (h.le hx)
  · rw [val_of_not_mem hx]
    exact le_top

/-- H1 proved: the minimum is attained at every point of the projected domain. -/
theorem attain {y : Y} (hy : y ∈ q'.dom) :
    ∃ x, f x = y ∧ x ∈ q.dom ∧ q.form x x = q'.form y y :=
  (Represents.isLeast h hy).1

theorem dom_eq : q'.dom = q.dom.map f := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl, hx, -⟩ := h.attain hy
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (h.le hx).1

/-- The projected value is the infimum over the fiber in `WithTop`, `+∞` on empty fibers. -/
theorem isGLB (y : Y) : IsGLB (q.val '' {x | f x = y}) (q'.val y) := by
  refine ⟨?_, fun v hv => ?_⟩
  · rintro _ ⟨x, rfl, rfl⟩
    exact h.val_le x
  · by_cases hy : y ∈ q'.dom
    · obtain ⟨x, rfl, hx, eq⟩ := h.attain hy
      rw [val_of_mem hy, ← eq, ← val_of_mem hx]
      exact hv ⟨x, rfl, rfl⟩
    · rw [val_of_not_mem hy]
      exact le_top

omit h in
/-- A nonnegative quadratic in `t` without constant term has zero linear coefficient. -/
private theorem slope_zero [IsStrictOrderedRing R] {a c : R} (hc : 0 ≤ c)
    (h : ∀ t : R, 0 ≤ 2 * t * a + t ^ 2 * c) : a = 0 := by
  by_contra ha
  have pos : 0 < c + 1 := by linarith
  have := h (-a / (c + 1))
  have key : 2 * (-a / (c + 1)) * a + (-a / (c + 1)) ^ 2 * c =
      -(a ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
    field_simp
    ring
  rw [key] at this
  have : 0 < a ^ 2 * (c + 2) / (c + 1) ^ 2 :=
    div_pos (mul_pos (lt_of_le_of_ne (sq_nonneg a) (pow_ne_zero 2 ha).symm) (by linarith))
      (by positivity)
  linarith [neg_div ((c + 1) ^ 2) (a ^ 2 * (c + 2))]

/-- At a fiber minimizer the form pairs every point of the domain as the projected form
pairs the images. This is first-order stationarity, valid for singular forms. -/
theorem pair [IsStrictOrderedRing R] {x₀ : X} (hx₀ : x₀ ∈ q.dom)
    (min : q.form x₀ x₀ = q'.form (f x₀) (f x₀)) {x : X} (hx : x ∈ q.dom) :
    q.form x₀ x = q'.form (f x₀) (f x) := by
  apply sub_eq_zero.mp
  refine slope_zero (sub_nonneg.mpr (h.le hx).2) fun t => ?_
  have low := (h.le (q.dom.add_mem hx₀ (q.dom.smul_mem t hx))).2
  have sq := q.psd.isSymm.eq x x₀
  have sq' := q'.psd.isSymm.eq (f x) (f x₀)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at low
  rw [sq, sq', min] at low
  nlinarith [low]

/-- Eliminating in two stages is eliminating along the composite. -/
theorem comp {g : Y →ₗ[R] Z} {q'' : PartialQuad R Z} (h' : IsInfProj q' g q'') :
    IsInfProj q (g.comp f) q'' := by
  refine isInfProj_iff.mpr fun z β => ?_
  rw [h'.admits_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩
    obtain ⟨x, rfl, hx⟩ := (h.admits_iff y β).mp hy
    exact ⟨x, rfl, hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨f x, rfl, (h.admits_iff _ _).mpr ⟨x, rfl, hx⟩⟩

end IsInfProj

/-- H1 proved, closure under infimal projection. The input form may be singular and `f` need
not be surjective. The projected domain is the image of the domain. -/
theorem exists_isInfProj [IsStrictOrderedRing R] [FiniteDimensional R X] (q : PartialQuad R X)
    (f : X →ₗ[R] Y) : ∃ q' : PartialQuad R Y, IsInfProj q f q' := by
  let D := q.dom
  let B : BilinForm R D := q.form.compl₁₂ D.subtype D.subtype
  have hB : B.IsPosSemidef :=
    ⟨⟨fun x y => q.psd.isSymm.eq x y⟩, ⟨fun x => q.psd.isNonneg.nonneg x⟩⟩
  let P : D →ₗ[R] Y := f.comp D.subtype
  obtain ⟨s⟩ := WorkCurlCondensation.exists_stationarySection_rangeRestrict P hB
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range P)
  let π : Y →ₗ[R] LinearMap.range P := (LinearMap.range P).projectionOnto C hC
  have hπ : ∀ (y : Y) (hy : y ∈ LinearMap.range P), π y = ⟨y, hy⟩ := fun y hy =>
    Submodule.projectionOnto_apply_left hC ⟨y, hy⟩
  have psd := s.reducedForm_isPosSemidef hB
  refine ⟨⟨LinearMap.range P, s.reducedForm.compl₁₂ π π,
    ⟨⟨fun x y => psd.isSymm.eq _ _⟩, ⟨fun x => psd.isNonneg.nonneg _⟩⟩⟩, ?_⟩
  refine isInfProj_iff.mpr fun y β => ?_
  constructor
  · rintro ⟨hy, le⟩
    refine ⟨s.lift (π y), ?_, (s.lift (π y)).property, le⟩
    have proj := congrArg Subtype.val (s.project (π y))
    rw [hπ y hy] at proj ⊢
    exact proj
  · rintro ⟨x, rfl, hx, le⟩
    have hy : f x ∈ LinearMap.range P := ⟨⟨x, hx⟩, rfl⟩
    refine ⟨hy, le_trans ?_ le⟩
    have eq : π (f x) = P.rangeRestrict ⟨x, hx⟩ := by rw [hπ _ hy]; rfl
    change s.reducedForm (π (f x)) (π (f x)) ≤ B ⟨x, hx⟩ ⟨x, hx⟩
    rw [eq]
    exact s.minimal hB ⟨x, hx⟩

/-- A chosen exact infimal projection. Only its value function is canonical. -/
noncomputable def infProj [IsStrictOrderedRing R] [FiniteDimensional R X]
    (q : PartialQuad R X) (f : X →ₗ[R] Y) : PartialQuad R Y :=
  (exists_isInfProj q f).choose

theorem isInfProj_infProj [IsStrictOrderedRing R] [FiniteDimensional R X]
    (q : PartialQuad R X) (f : X →ₗ[R] Y) : IsInfProj q f (infProj q f) :=
  (exists_isInfProj q f).choose_spec

end Max.TreeCondensation

/-- info: 'Max.TreeCondensation.PartialQuad.val_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.PartialQuad.val_pullback

/-- info: 'Max.TreeCondensation.PartialQuad.val_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.PartialQuad.val_sum

/-- info: 'Max.TreeCondensation.exists_isInfProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.exists_isInfProj

/-- info: 'Max.TreeCondensation.IsInfProj.isGLB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.IsInfProj.isGLB

/-- info: 'Max.TreeCondensation.IsInfProj.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.IsInfProj.comp

/-- info: 'Max.TreeCondensation.Represents.val_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Represents.val_eq
