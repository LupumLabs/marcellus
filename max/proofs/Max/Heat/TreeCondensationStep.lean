import Max.Heat.TreeCondensationTree

/-! # Checkable elimination steps

`StepCert q f q'` is the evidence for one elimination: a linear lift of the retained
coordinates with five identities quantified over the two domains. It is sound
(`StepCert.isInfProj`) and every exact elimination has it (`IsInfProj.stepCert`).
`StepCert.ofSpan` reduces the identities to generators over arbitrary index types; it is not a
finite check. The finite entry point is `stepReplay` over `Fin a` and `Fin b` generators with
explicit membership coordinates (`stepReplay_iff`, `StepCert.ofReplay`). The presentations of
the two domains as spans remain premises there: the output presentation holds by definition
when a checker builds the candidate from its generators, while the hub domain's presentation
needs a rank certificate that is not formalized. With evidence at every node, `Certified`
gives an exact leaf-to-root pipeline (`Certified.represents`); `ReplayCertified` is the same
pipeline with a finite replay at every node, up to those presentations.

The range condition of H2' is carried by `project` together with `lift_mem`: every retained
value must be the image of an admissible field. `station` is the balance equation of H2',
solvable exactly under that condition. `energy` and `image_mem` need no range condition.

Ledger:
* H10 proved (step evidence): `StepCert.isInfProj`, `StepCert.ofSpan`, `IsInfProj.stepCert`,
  `stepReplay_iff`, `StepCert.ofReplay`, `Certified.represents`, `certified_summary`,
  `ReplayCertified.certified`, `ReplayCertified.represents`.
* H11 proved (substitution, hypothesis (b) of the bridge order): `StepCert.substitute`,
  `Certified.substitute`. Evidence at a hub reads each child summary only through its value
  function, so a sibling with the same value function, from any producer, keeps it valid.
-/

namespace Max.TreeCondensation

open LinearMap (BilinForm)
open PartialQuad

set_option autoImplicit false

section Step

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/-- Evidence for one exact elimination along `f`: a linear lift and five identities. -/
structure StepCert (q : PartialQuad R X) (f : X →ₗ[R] Y) (q' : PartialQuad R Y) where
  lift : Y →ₗ[R] X
  lift_mem : ∀ y ∈ q'.dom, lift y ∈ q.dom
  project : ∀ y ∈ q'.dom, f (lift y) = y
  image_mem : ∀ x ∈ q.dom, f x ∈ q'.dom
  energy : ∀ y ∈ q'.dom, q'.form y y = q.form (lift y) (lift y)
  station : ∀ y ∈ q'.dom, ∀ x ∈ q.dom, q.form (lift y) x = q.form (lift y) (lift (f x))

variable {q : PartialQuad R X} {f : X →ₗ[R] Y} {q' : PartialQuad R Y}

/-- H10 proved, soundness of the step evidence. -/
theorem StepCert.isInfProj (c : StepCert q f q') : IsInfProj q f q' := by
  refine isInfProj_iff.mpr fun y β => ⟨fun ⟨hy, le⟩ => ?_, fun ⟨x, hx, ⟨hmem, le⟩⟩ => ?_⟩
  · exact ⟨c.lift y, c.project y hy, c.lift_mem y hy, (c.energy y hy).symm.trans_le le⟩
  · subst hx
    have hy := c.image_mem x hmem
    refine ⟨hy, le_trans ?_ le⟩
    set u := c.lift (f x)
    have hk : x - u ∈ q.dom := q.dom.sub_mem hmem (c.lift_mem _ hy)
    have cross : q.form u (x - u) = 0 := by
      rw [map_sub, c.station _ hy x hmem, sub_self]
    have cross' : q.form (x - u) u = 0 := (q.psd.isSymm.eq _ _).trans cross
    have split : q.form x x = q.form u u + q.form (x - u) (x - u) := by
      have : x = u + (x - u) := by abel
      conv_lhs => rw [this]
      simp only [map_add, LinearMap.add_apply, cross, cross', add_zero, zero_add]
    rw [c.energy _ hy, split]
    exact le_add_of_nonneg_right (q.nonneg _)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem eq_on_span {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {ι : Type*} (v : ι → M) (g₁ g₂ : M →ₗ[R] N) (h : ∀ i, g₁ (v i) = g₂ (v i))
    {m : M} (hm : m ∈ Submodule.span R (Set.range v)) : g₁ m = g₂ m := by
  have : Submodule.span R (Set.range v) ≤ LinearMap.eqLocus g₁ g₂ :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  exact this hm

/-- The evidence from generator checks. The domains are spans of the listed vectors, and every
identity is tested on generators only. The index types are arbitrary, so this is not a finite
check; `StepCert.ofReplay` is the finite entry point. -/
def StepCert.ofSpan {ι κ : Type*} (d : ι → X) (e : κ → Y)
    (hd : q.dom = Submodule.span R (Set.range d)) (he : q'.dom = Submodule.span R (Set.range e))
    (L : Y →ₗ[R] X) (lift_mem : ∀ k, L (e k) ∈ q.dom) (project : ∀ k, f (L (e k)) = e k)
    (image_mem : ∀ i, f (d i) ∈ q'.dom)
    (energy : ∀ k l, q'.form (e k) (e l) = q.form (L (e k)) (L (e l)))
    (station : ∀ k i, q.form (L (e k)) (d i) = q.form (L (e k)) (L (f (d i)))) :
    StepCert q f q' where
  lift := L
  lift_mem y hy := by
    rw [he] at hy
    exact (Submodule.span_le.mpr (Set.range_subset_iff.mpr lift_mem) :
      Submodule.span R (Set.range e) ≤ q.dom.comap L) hy
  project y hy := by
    rw [he] at hy
    exact eq_on_span e (f.comp L) LinearMap.id project hy
  image_mem x hx := by
    rw [hd] at hx
    exact (Submodule.span_le.mpr (Set.range_subset_iff.mpr image_mem) :
      Submodule.span R (Set.range d) ≤ q'.dom.comap f) hx
  energy y hy := by
    rw [he] at hy
    have row (k : κ) : q'.form (e k) y = q.form (L (e k)) (L y) :=
      eq_on_span e (q'.form (e k)) ((q.form (L (e k))).comp L) (energy k) hy
    exact eq_on_span e (q'.form.flip y) ((q.form.compl₁₂ L L).flip y) row hy
  station y hy x hx := by
    rw [he] at hy
    rw [hd] at hx
    have col (k : κ) : q.form (L (e k)) x = q.form (L (e k)) (L (f x)) :=
      eq_on_span d (q.form (L (e k))) ((q.form (L (e k))).comp (L.comp f)) (station k) hx
    have := eq_on_span e ((q.form.compl₁₂ L LinearMap.id).flip x)
      ((q.form.compl₁₂ L LinearMap.id).flip (L (f x))) col hy
    exact this

/-- The finite obligations of one step over generators `d : Fin a → X` of `q.dom` and
`e : Fin b → Y` of `q'.dom`, with coordinates `α` and `β` witnessing the two memberships. -/
structure StepChecks {a b : ℕ} (q : PartialQuad R X) (f : X →ₗ[R] Y) (q' : PartialQuad R Y)
    (d : Fin a → X) (e : Fin b → Y) (L : Y →ₗ[R] X) (α : Fin b → Fin a → R)
    (β : Fin a → Fin b → R) : Prop where
  lift_coords : ∀ k, L (e k) = ∑ i, α k i • d i
  project : ∀ k, f (L (e k)) = e k
  image_coords : ∀ i, f (d i) = ∑ l, β i l • e l
  energy : ∀ k l, q'.form (e k) (e l) = q.form (L (e k)) (L (e l))
  station : ∀ k i, q.form (L (e k)) (d i) = q.form (L (e k)) (L (f (d i)))

/-- The Boolean replay of `StepChecks`: five decided conjunctions over `Fin a` and `Fin b`. -/
def stepReplay [DecidableEq R] [DecidableEq X] [DecidableEq Y] {a b : ℕ} (q : PartialQuad R X)
    (f : X →ₗ[R] Y) (q' : PartialQuad R Y) (d : Fin a → X) (e : Fin b → Y) (L : Y →ₗ[R] X)
    (α : Fin b → Fin a → R) (β : Fin a → Fin b → R) : Bool :=
  decide (∀ k, L (e k) = ∑ i, α k i • d i) && decide (∀ k, f (L (e k)) = e k) &&
    decide (∀ i, f (d i) = ∑ l, β i l • e l) &&
    decide (∀ k l, q'.form (e k) (e l) = q.form (L (e k)) (L (e l))) &&
    decide (∀ k i, q.form (L (e k)) (d i) = q.form (L (e k)) (L (f (d i))))

omit [IsStrictOrderedRing R] in
theorem stepReplay_iff [DecidableEq R] [DecidableEq X] [DecidableEq Y] {a b : ℕ}
    (q : PartialQuad R X) (f : X →ₗ[R] Y) (q' : PartialQuad R Y) (d : Fin a → X)
    (e : Fin b → Y) (L : Y →ₗ[R] X) (α : Fin b → Fin a → R) (β : Fin a → Fin b → R) :
    stepReplay q f q' d e L α β = true ↔ StepChecks q f q' d e L α β := by
  simp only [stepReplay, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩⟩

/-- The finite entry point. A passed replay over `Fin a` and `Fin b` generators gives the step
evidence. The span presentations `hd` and `he` are premises, not part of the replay. -/
def StepCert.ofReplay [DecidableEq R] [DecidableEq X] [DecidableEq Y] {a b : ℕ}
    (d : Fin a → X) (e : Fin b → Y) (hd : q.dom = Submodule.span R (Set.range d))
    (he : q'.dom = Submodule.span R (Set.range e)) (L : Y →ₗ[R] X) (α : Fin b → Fin a → R)
    (β : Fin a → Fin b → R) (h : stepReplay q f q' d e L α β = true) : StepCert q f q' :=
  have c := (stepReplay_iff q f q' d e L α β).mp h
  StepCert.ofSpan d e hd he L
    (fun k => by
      rw [c.lift_coords k, hd]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    c.project
    (fun i => by
      rw [c.image_coords i, he]
      exact Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    c.energy c.station

/-- H10 proved, completeness of the step evidence: every exact elimination has a lift. -/
theorem IsInfProj.stepCert [FiniteDimensional R X] (h : IsInfProj q f q') :
    Nonempty (StepCert q f q') := by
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
  have range_eq : LinearMap.range P = q'.dom := by
    rw [h.dom_eq, LinearMap.range_comp, Submodule.range_subtype]
  let L : Y →ₗ[R] X := D.subtype.comp (s.lift.comp π)
  have proj (y : Y) (hy : y ∈ q'.dom) : f (L y) = y := by
    have := congrArg Subtype.val (s.project (π y))
    change f (s.lift (π y) : X) = (π y : Y) at this
    change f (s.lift (π y) : X) = y
    rw [this, hπ y (range_eq ▸ hy)]
  refine ⟨⟨L, fun y _ => (s.lift (π y)).property, proj, fun x hx => (h.le hx).1, ?_, ?_⟩⟩
  · intro y hy
    obtain ⟨x, hfx, hx, eq⟩ := h.attain hy
    have up : q.form (L y) (L y) ≤ q.form x x := by
      have := s.minimal hB ⟨x, hx⟩
      have same : P.rangeRestrict ⟨x, hx⟩ = π y := by
        rw [hπ y (range_eq ▸ hy)]
        exact Subtype.ext hfx
      rw [same] at this
      exact this
    have low := (h.le (s.lift (π y)).property).2
    change q'.form (f (L y)) (f (L y)) ≤ q.form (L y) (L y) at low
    rw [proj y hy] at low
    exact le_antisymm low (up.trans_eq eq)
  · intro y hy x hx
    have hfx : f x ∈ q'.dom := (h.le hx).1
    have kernel : P.rangeRestrict (⟨x, hx⟩ - s.lift (π (f x))) = 0 := by
      apply Subtype.ext
      change f (x - L (f x)) = 0
      rw [map_sub, proj _ hfx, sub_self]
    have := s.stationary (π y) (⟨x, hx⟩ - s.lift (π (f x))) kernel
    change q.form (L y) (x - L (f x)) = 0 at this
    rwa [map_sub, sub_eq_zero] at this

/-- Equal value functions agree on the domain, in both arguments of the form. -/
theorem form_eq_of_val_eq {q₁ q₂ : PartialQuad R X} (h : q₁.val = q₂.val) :
    q₁.dom = q₂.dom ∧ ∀ p ∈ q₁.dom, ∀ p' ∈ q₁.dom, q₁.form p p' = q₂.form p p' := by
  have dom : q₁.dom = q₂.dom := by
    ext p
    have := congrFun h p
    constructor
    · intro hp
      by_contra hp'
      rw [val_of_mem hp, val_of_not_mem hp'] at this
      exact WithTop.coe_ne_top this
    · intro hp
      by_contra hp'
      rw [val_of_not_mem hp', val_of_mem hp] at this
      exact WithTop.top_ne_coe this
  have diag (p : X) (hp : p ∈ q₁.dom) : q₁.form p p = q₂.form p p := by
    have := congrFun h p
    rw [val_of_mem hp, val_of_mem (dom ▸ hp)] at this
    exact WithTop.coe_injective this
  refine ⟨dom, fun p hp p' hp' => ?_⟩
  have sum := diag (p + p') (q₁.dom.add_mem hp hp')
  have s₁ := q₁.psd.isSymm.eq p' p
  have s₂ := q₂.psd.isSymm.eq p' p
  simp only [map_add, LinearMap.add_apply] at sum
  rw [s₁, s₂, diag p hp, diag p' hp'] at sum
  linarith

end Step

section Pipeline

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : Type} [AddCommGroup W] [Module R W]

/-- Candidate summaries with step evidence at every node. -/
def Certified : {m : ℕ} → PatchTree R W m → PartialQuad R ((Fin m → R) × W) → Prop
  | _, .node _ energy up work k width down children, q =>
    ∃ qs : (j : Fin k) → PartialQuad R ((Fin (width j) → R) × W),
      (∀ j, Certified (children j) (qs j)) ∧ Nonempty (StepCert (hubQuad energy down qs)
        (hubPort up work) q)

/-- H10 proved, the verified pipeline. Certified candidates represent the matched energies at
every node. `StepCert` quantifies over whole domains; `ReplayCertified` gives the finite
replay version. -/
theorem Certified.represents : ∀ {m : ℕ} {τ : PatchTree R W m}
    {q : PartialQuad R ((Fin m → R) × W)}, Certified τ q →
      Represents q fun p e => Realizes τ p.1 p.2 e
  | _, .node _ _ _ _ _ _ _ children, _, h => by
    simp only [Certified] at h
    obtain ⟨qs, hqs, ⟨c⟩⟩ := h
    exact hub_represents (fun j => Certified.represents (hqs j)) c.isInfProj

/-- Certified candidates give the exact root budget verdict. -/
theorem Certified.root_admits_iff {τ : PatchTree R W 0} {q : PartialQuad R ((Fin 0 → R) × W)}
    (h : Certified τ q) (b : W) (β : R) :
    q.val (0, b) ≤ β ↔ ∃ e, Realizes τ 0 b e ∧ e ≤ β := by
  rw [val_le_coe]
  exact h.represents (0, b) β

/-- The leaf-to-root summaries carry step evidence at every node. This is existence of a
`StepCert`, not of a finite replay. -/
theorem certified_summary [FiniteDimensional R W] :
    ∀ {m : ℕ} (τ : PatchTree R W m), Certified τ (summary τ)
  | _, .node _ energy up work k width down children => by
    simp only [Certified]
    exact ⟨fun j => summary (children j), fun j => certified_summary (children j),
      (isInfProj_infProj (hubQuad energy down fun j => summary (children j))
        (hubPort up work)).stepCert⟩

/-- Candidate summaries with a passed finite replay at every node, given span presentations of
the hub domain and of each candidate's domain by finitely many generators. -/
def ReplayCertified [DecidableEq R] [DecidableEq W] :
    {m : ℕ} → PatchTree R W m → PartialQuad R ((Fin m → R) × W) → Prop
  | _, .node n energy up work k width down children, q =>
    ∃ qs : (j : Fin k) → PartialQuad R ((Fin (width j) → R) × W),
      (∀ j, ReplayCertified (children j) (qs j)) ∧
      ∃ (a b : ℕ) (d : Fin a → (Fin n → R) × ((j : Fin k) → (Fin (width j) → R) × W))
        (e : Fin b → (Fin _ → R) × W)
        (L : ((Fin _ → R) × W) →ₗ[R] (Fin n → R) × ((j : Fin k) → (Fin (width j) → R) × W))
        (α : Fin b → Fin a → R) (β : Fin a → Fin b → R),
        (hubQuad energy down qs).dom = Submodule.span R (Set.range d) ∧
        q.dom = Submodule.span R (Set.range e) ∧
        stepReplay (hubQuad energy down qs) (hubPort up work) q d e L α β = true

/-- Finite replays give step evidence at every node. -/
theorem ReplayCertified.certified [DecidableEq R] [DecidableEq W] :
    ∀ {m : ℕ} {τ : PatchTree R W m} {q : PartialQuad R ((Fin m → R) × W)},
      ReplayCertified τ q → Certified τ q
  | _, .node _ _ _ _ _ _ _ children, _, h => by
    simp only [ReplayCertified] at h
    simp only [Certified]
    obtain ⟨qs, hqs, a, b, d, e, L, α, β, hd, he, hr⟩ := h
    exact ⟨qs, fun j => ReplayCertified.certified (hqs j),
      ⟨StepCert.ofReplay d e hd he L α β hr⟩⟩

/-- H10 proved, the finite pipeline. Candidates with a passed replay at every node represent
the matched energies, given the span presentations. -/
theorem ReplayCertified.represents [DecidableEq R] [DecidableEq W] {m : ℕ}
    {τ : PatchTree R W m} {q : PartialQuad R ((Fin m → R) × W)} (h : ReplayCertified τ q) :
    Represents q fun p e => Realizes τ p.1 p.2 e :=
  h.certified.represents

/-- H11 proved. Step evidence at a hub survives replacing child summaries by summaries with the
same value functions. -/
def StepCert.substitute {n k m : ℕ} {energy : PartialQuad R (Fin n → R)}
    {up : (Fin n → R) →ₗ[R] (Fin m → R)} {work : (Fin n → R) →ₗ[R] W} {width : Fin k → ℕ}
    {down : (j : Fin k) → (Fin n → R) →ₗ[R] (Fin (width j) → R)}
    {qs qs' : (j : Fin k) → PartialQuad R ((Fin (width j) → R) × W)}
    {q : PartialQuad R ((Fin m → R) × W)} (c : StepCert (hubQuad energy down qs) (hubPort up work) q)
    (same : ∀ j, (qs j).val = (qs' j).val) :
    StepCert (hubQuad energy down qs') (hubPort up work) q := by
  have hdom : ∀ z, z ∈ (hubQuad energy down qs).dom ↔ z ∈ (hubQuad energy down qs').dom := by
    intro z
    rw [mem_dom_hubQuad, mem_dom_hubQuad]
    simp only [(form_eq_of_val_eq (same _)).1]
  have hform : ∀ z ∈ (hubQuad energy down qs).dom, ∀ z' ∈ (hubQuad energy down qs).dom,
      (hubQuad energy down qs).form z z' = (hubQuad energy down qs').form z z' := by
    intro z hz z' hz'
    rw [form_hubQuad, form_hubQuad]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (form_eq_of_val_eq (same j)).2 _ (((mem_dom_hubQuad _ _ _ z).mp hz).2 j).1 _
      (((mem_dom_hubQuad _ _ _ z').mp hz').2 j).1
  refine ⟨c.lift, fun y hy => (hdom _).mp (c.lift_mem y hy), c.project,
    fun x hx => c.image_mem x ((hdom x).mpr hx), fun y hy => ?_, fun y hy x hx => ?_⟩
  · rw [c.energy y hy, hform _ (c.lift_mem y hy) _ (c.lift_mem y hy)]
  · have hx' := (hdom x).mpr hx
    rw [← hform _ (c.lift_mem y hy) _ hx', c.station y hy x hx',
      hform _ (c.lift_mem y hy) _ (c.lift_mem _ (c.image_mem x hx'))]

/-- H11 proved at a hub. Replacing child `j` by any subtree certified with a candidate of the
same value function keeps the hub's certified summary. -/
theorem Certified.substitute {n k m : ℕ} {energy : PartialQuad R (Fin n → R)}
    {up : (Fin n → R) →ₗ[R] (Fin m → R)} {work : (Fin n → R) →ₗ[R] W} {width : Fin k → ℕ}
    {down : (j : Fin k) → (Fin n → R) →ₗ[R] (Fin (width j) → R)}
    {children children' : (j : Fin k) → PatchTree R W (width j)}
    {q : PartialQuad R ((Fin m → R) × W)}
    (h : Certified (.node n energy up work k width down children) q)
    (qs' : (j : Fin k) → PartialQuad R ((Fin (width j) → R) × W))
    (cert' : ∀ j, Certified (children' j) (qs' j))
    (same : ∀ (j : Fin k) (qj : PartialQuad R ((Fin (width j) → R) × W)),
      Certified (children j) qj → qj.val = (qs' j).val) :
    Certified (.node n energy up work k width down children') q := by
  simp only [Certified] at h ⊢
  obtain ⟨qs, hqs, ⟨c⟩⟩ := h
  exact ⟨qs', cert', ⟨c.substitute fun j => same j (qs j) (hqs j)⟩⟩

end Pipeline

end Max.TreeCondensation

/-- info: 'Max.TreeCondensation.StepCert.isInfProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.StepCert.isInfProj

/-- info: 'Max.TreeCondensation.StepCert.ofSpan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.StepCert.ofSpan

/-- info: 'Max.TreeCondensation.IsInfProj.stepCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.IsInfProj.stepCert

/-- info: 'Max.TreeCondensation.Certified.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Certified.represents

/-- info: 'Max.TreeCondensation.certified_summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.certified_summary

/-- info: 'Max.TreeCondensation.Certified.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Certified.substitute

/-- info: 'Max.TreeCondensation.StepCert.ofReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.StepCert.ofReplay

/-- info: 'Max.TreeCondensation.ReplayCertified.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.ReplayCertified.represents
