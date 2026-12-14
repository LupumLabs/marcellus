import Max.Heat.TreeCondensationValue

/-! # Exact condensation along rooted patch trees

A subtree exports one partial quadratic value on (parent trace, subtree work). The hub pulls
back its own energy and the child summaries, imposes seam matching as a zero value on the jump
kernel, and eliminates everything except its parent trace and the total work. Allocations of
work across children are minimized at the hub, never fixed in advance.

Ledger:
* H3' corrected: `hub_represents`. The summary lives on (trace, work output) and the hub
  minimizes over child allocations summing to the reported work.
* H5 proved for every rooted patch tree with any number of children per node:
  `summary_represents`, with the root statements `root_admits_iff`, `root_isGLB`,
  `root_top_iff`. Values `+∞` are exactly the unreachable works.
* H6 proved: `Reordered.summary_val` for sibling order at any nodes, and `Rerooted.root_val`
  for any sequence of root moves along edges (`realizes_rootAt_swap`) and reorders. Moving
  the root to any patch is such a sequence; that combinatorial fact about the encoding is not
  itself formalized.

Conformity here is seam matching along the tree for the supplied trace maps, which are
arbitrary linear maps. The root statements certify feasibility for those maps only. Reading
them as statements about global edge fields needs two further facts that this module does not
prove: both trace maps on each seam restrict to the same shared global coordinates, and the
tree has running intersection. `WhitneyPatchTreeSoundness.matched_iff_restrict` supplies the
identification for Whitney coordinate restrictions. H7 in `TreeCondensationRegressions` shows
the gap when running intersection fails.
-/

namespace Max.TreeCondensation

open LinearMap (BilinForm)
open PartialQuad

set_option autoImplicit false

section Hub

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W V T : Type*} [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]
  [AddCommGroup T] [Module R T]
  {ι : Type*} [Fintype ι] {Tc : ι → Type*} [∀ j, AddCommGroup (Tc j)] [∀ j, Module R (Tc j)]

/-- Child `j`'s slot in the hub variables: its parent trace and its work output. -/
def slot (j : ι) : V × ((j : ι) → Tc j × W) →ₗ[R] Tc j × W :=
  (LinearMap.proj (φ := fun j => Tc j × W) j).comp (LinearMap.snd R V _)

/-- Seam jump at the hub: the patch trace on each child seam minus the child's trace. -/
def hubJump (down : (j : ι) → V →ₗ[R] Tc j) : V × ((j : ι) → Tc j × W) →ₗ[R] ((j : ι) → Tc j) :=
  LinearMap.pi fun j => (down j).comp (LinearMap.fst R V _) -
    (LinearMap.fst R (Tc j) W).comp (slot j)

/-- The hub value before elimination, built from pullbacks and sums only. -/
def hubQuad (energy : PartialQuad R V) (down : (j : ι) → V →ₗ[R] Tc j)
    (child : (j : ι) → PartialQuad R (Tc j × W)) : PartialQuad R (V × ((j : ι) → Tc j × W)) :=
  energy.pullback (LinearMap.fst R V _) + ∑ j, (child j).pullback (slot j) +
    (zeroOn ⊥).pullback (hubJump down)

/-- What crosses the parent seam: the patch trace and the total subtree work. -/
def hubPort (up : V →ₗ[R] T) (work : V →ₗ[R] W) :
    V × ((j : ι) → Tc j × W) →ₗ[R] T × W :=
  (up.comp (LinearMap.fst R V _)).prod
    (work.comp (LinearMap.fst R V _) + ∑ j, (LinearMap.snd R (Tc j) W).comp (slot j))

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp] theorem hubPort_apply (up : V →ₗ[R] T) (work : V →ₗ[R] W)
    (x : V) (c : (j : ι) → Tc j × W) :
    hubPort (Tc := Tc) up work (x, c) = (up x, work x + ∑ j, (c j).2) := by
  simp [hubPort, slot]

theorem admits_hubQuad (energy : PartialQuad R V) (down : (j : ι) → V →ₗ[R] Tc j)
    (child : (j : ι) → PartialQuad R (Tc j × W)) (x : V) (c : (j : ι) → Tc j × W) (β : R) :
    (hubQuad energy down child).Admits (x, c) β ↔
      x ∈ energy.dom ∧ (∀ j, c j ∈ (child j).dom ∧ down j x = (c j).1) ∧
        energy.form x x + ∑ j, (child j).form (c j) (c j) ≤ β := by
  have jump : (x, c) ∈ ((zeroOn (⊥ : Submodule R ((j : ι) → Tc j))).pullback
      (hubJump (W := W) down)).dom ↔ ∀ j, down j x = (c j).1 := by
    change hubJump down (x, c) ∈ (⊥ : Submodule R _) ↔ _
    rw [Submodule.mem_bot, funext_iff]
    exact forall_congr' fun j => by simp [hubJump, slot, sub_eq_zero]
  simp only [Admits, hubQuad, dom_add, Submodule.mem_inf, jump, mem_dom_sum, form_add,
    form_sum, LinearMap.add_apply]
  simp only [pullback, Submodule.mem_comap, LinearMap.fst_apply, Finset.mem_univ, true_implies,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.compl₁₂_apply, zeroOn_form,
    LinearMap.zero_apply, add_zero]
  simp only [slot, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
    LinearMap.coe_proj, Function.eval]
  constructor
  · rintro ⟨⟨⟨hx, hc⟩, hj⟩, le⟩
    exact ⟨hx, fun j => ⟨hc j, hj j⟩, le⟩
  · rintro ⟨hx, hc, le⟩
    exact ⟨⟨⟨hx, fun j => (hc j).1⟩, fun j => (hc j).2⟩, le⟩

theorem mem_dom_hubQuad (energy : PartialQuad R V) (down : (j : ι) → V →ₗ[R] Tc j)
    (child : (j : ι) → PartialQuad R (Tc j × W)) (z : V × ((j : ι) → Tc j × W)) :
    z ∈ (hubQuad energy down child).dom ↔
      z.1 ∈ energy.dom ∧ ∀ j, z.2 j ∈ (child j).dom ∧ down j z.1 = (z.2 j).1 := by
  have := admits_hubQuad energy down child z.1 z.2 ((hubQuad energy down child).form z z)
  exact ⟨fun h => (this.mp ⟨h, le_rfl⟩).imp_right And.left, fun h =>
    (this.mpr ⟨h.1, h.2, (le_of_eq (by
      simp [hubQuad, form_add, form_sum, pullback, slot, zeroOn_form]))⟩).1⟩

theorem form_hubQuad (energy : PartialQuad R V) (down : (j : ι) → V →ₗ[R] Tc j)
    (child : (j : ι) → PartialQuad R (Tc j × W)) (z z' : V × ((j : ι) → Tc j × W)) :
    (hubQuad energy down child).form z z' =
      energy.form z.1 z'.1 + ∑ j, (child j).form (z.2 j) (z'.2 j) := by
  simp [hubQuad, form_add, form_sum, pullback, slot, zeroOn_form]

/-- Offers at a hub: a patch field matched to a child offer on every seam, with patch and child
works summing to the reported work and energies adding. -/
def HubOffers (energy : PartialQuad R V) (up : V →ₗ[R] T) (work : V →ₗ[R] W)
    (down : (j : ι) → V →ₗ[R] Tc j) (S : (j : ι) → Tc j × W → R → Prop) (p : T × W) (e : R) :
    Prop :=
  ∃ (x : V) (c : (j : ι) → Tc j × W) (es : ι → R), x ∈ energy.dom ∧ up x = p.1 ∧
    (∀ j, down j x = (c j).1 ∧ S j (c j) (es j)) ∧ work x + ∑ j, (c j).2 = p.2 ∧
    energy.form x x + ∑ j, es j = e

/-- H3' corrected and the H5 step proved. If each child summary represents the child's offers, the exact
elimination of the hub value represents the hub's offers. Allocations of work across children
are part of the eliminated variables. -/
theorem hub_represents {energy : PartialQuad R V} {up : V →ₗ[R] T} {work : V →ₗ[R] W}
    {down : (j : ι) → V →ₗ[R] Tc j} {S : (j : ι) → Tc j × W → R → Prop}
    {child : (j : ι) → PartialQuad R (Tc j × W)} (hchild : ∀ j, Represents (child j) (S j))
    {q : PartialQuad R (T × W)} (hq : IsInfProj (hubQuad energy down child) (hubPort up work) q) :
    Represents q (HubOffers energy up work down S) := by
  rintro ⟨t, w⟩ β
  rw [hq.admits_iff]
  constructor
  · rintro ⟨⟨x, c⟩, hport, hadm⟩
    obtain ⟨hx, hc, le⟩ := (admits_hubQuad energy down child x c β).mp hadm
    rw [hubPort_apply, Prod.ext_iff] at hport
    have offer (j : ι) : ∃ e, S j (c j) e ∧ e ≤ (child j).form (c j) (c j) :=
      (hchild j (c j) _).mp ⟨(hc j).1, le_rfl⟩
    choose es hes using offer
    refine ⟨energy.form x x + ∑ j, es j,
      ⟨x, c, es, hx, hport.1, fun j => ⟨(hc j).2, (hes j).1⟩, hport.2, rfl⟩, ?_⟩
    exact (add_le_add le_rfl (Finset.sum_le_sum fun j _ => (hes j).2)).trans le
  · rintro ⟨e, ⟨x, c, es, hx, hup, hc, hw, he⟩, le⟩
    have adm (j : ι) := (hchild j (c j) (es j)).mpr ⟨es j, (hc j).2, le_rfl⟩
    refine ⟨(x, c), by rw [hubPort_apply, hup, hw], ?_⟩
    refine (admits_hubQuad energy down child x c β).mpr ⟨hx, fun j => ⟨(adm j).1, (hc j).1⟩, ?_⟩
    rw [← he] at le
    exact (add_le_add le_rfl (Finset.sum_le_sum fun j _ => (adm j).2)).trans le

end Hub

theorem Represents.congr {R X : Type*} [Field R] [LinearOrder R] [AddCommGroup X] [Module R X]
    {q : PartialQuad R X} {S S' : X → R → Prop} (h : Represents q S)
    (same : ∀ x e, S x e ↔ S' x e) : Represents q S' := fun x β =>
  (h x β).trans (exists_congr fun e => and_congr_left' (same x e))

section Tree

variable (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (W : Type) [AddCommGroup W] [Module R W]

/-- A rooted patch tree whose parent seam has width `m`. A node carries patch coordinates, a
partial quadratic energy, its parent trace, its work in the common space `W`, and its children
with their seam traces. -/
inductive PatchTree : ℕ → Type
  | node {m : ℕ} (n : ℕ) (energy : PartialQuad R (Fin n → R))
      (up : (Fin n → R) →ₗ[R] (Fin m → R)) (work : (Fin n → R) →ₗ[R] W)
      (k : ℕ) (width : Fin k → ℕ) (down : (j : Fin k) → (Fin n → R) →ₗ[R] (Fin (width j) → R))
      (children : (j : Fin k) → PatchTree (width j)) : PatchTree m

variable {R W}

/-- Energies of seam-matched subtree fields with parent trace `t` and total work `w`. -/
def Realizes : {m : ℕ} → PatchTree R W m → (Fin m → R) → W → R → Prop
  | _, .node _ energy up work _ _ down children, t, w, e =>
    HubOffers energy up work down (fun j c e => Realizes (children j) c.1 c.2 e) (t, w) e

variable [FiniteDimensional R W]

/-- Leaf-to-root condensation using pullback, sum and infimal projection. -/
noncomputable def summary : {m : ℕ} → PatchTree R W m → PartialQuad R ((Fin m → R) × W)
  | _, .node _ energy up work _ _ down children =>
    infProj (hubQuad energy down fun j => summary (children j)) (hubPort up work)

/-- H5 proved. Every subtree summary represents the energies of the seam-matched subtree
fields at each parent trace and work output. -/
theorem summary_represents : {m : ℕ} → (τ : PatchTree R W m) →
    Represents (summary τ) fun p e => Realizes τ p.1 p.2 e
  | _, .node _ _ _ _ _ _ _ children =>
    hub_represents (fun j => summary_represents (children j)) (isInfProj_infProj _ _)

variable (τ : PatchTree R W 0) (b : W)

/-- H5 proved at the root. A closed budget is admitted by the condensed value exactly when a
field matched on every seam under the supplied trace maps, with total work `b`, meets it. -/
theorem root_admits_iff (β : R) :
    (summary τ).val (0, b) ≤ β ↔ ∃ e, Realizes τ 0 b e ∧ e ≤ β := by
  rw [val_le_coe]
  exact summary_represents τ (0, b) β

/-- The root value is the infimum of all matched energies at `b`, `+∞` when there are none. -/
theorem root_isGLB :
    IsGLB ((fun e : R => (e : WithTop R)) '' {e | Realizes τ 0 b e}) ((summary τ).val (0, b)) :=
  (summary_represents τ).isGLB (0, b)

/-- The root value is `+∞` exactly when `b` is not reached by any matched field. -/
theorem root_top_iff : (summary τ).val (0, b) = ⊤ ↔ ∀ e, ¬ Realizes τ 0 b e := by
  rw [val_eq_top_iff]
  refine ⟨fun h e => (summary_represents τ).not_offered h e, fun h hmem => ?_⟩
  exact h _ ((summary_represents τ).isLeast hmem).1

/-- A finite root value is attained by a matched field. -/
theorem root_attained (hb : (0, b) ∈ (summary τ).dom) :
    IsLeast {e | Realizes τ 0 b e} ((summary τ).form (0, b) (0, b)) :=
  (summary_represents τ).isLeast hb

/-- An exact least matched energy is the summary value, at any trace and work. -/
theorem summary_val_eq_of_isLeast {m : ℕ} (σ : PatchTree R W m) (t : Fin m → R) (w : W) {v : R}
    (h : IsLeast {e | Realizes σ t w e} v) : (summary σ).val (t, w) = v := by
  have hb : (t, w) ∈ (summary σ).dom :=
    ((summary_represents σ (t, w) v).mpr ⟨v, h.1, le_rfl⟩).1
  rw [val_of_mem hb, ((summary_represents σ).isLeast hb).unique h]

/-- An exact least matched energy is the root value. -/
theorem root_val_eq_of_isLeast {v : R} (h : IsLeast {e | Realizes τ 0 b e} v) :
    (summary τ).val (0, b) = v :=
  summary_val_eq_of_isLeast τ 0 b h

variable {τ}

omit [FiniteDimensional R W] [IsStrictOrderedRing R] in
/-- A patch without children offers its own energies. -/
theorem realizes_leaf {m n : ℕ} (energy : PartialQuad R (Fin n → R))
    (up : (Fin n → R) →ₗ[R] (Fin m → R)) (work : (Fin n → R) →ₗ[R] W) (t : Fin m → R) (w : W)
    (e : R) : Realizes (.node n energy up work 0 Fin.elim0 (fun j => j.elim0) fun j => j.elim0)
      t w e ↔ ∃ x ∈ energy.dom, up x = t ∧ work x = w ∧ energy.form x x = e := by
  simp only [Realizes, HubOffers, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  constructor
  · rintro ⟨x, -, -, hx, hup, -, hw, he⟩
    exact ⟨x, hx, hup, hw, he⟩
  · rintro ⟨x, hx, hup, hw, he⟩
    exact ⟨x, fun j => j.elim0, fun j => j.elim0, hx, hup, fun j => j.elim0, hw, he⟩

/-- Sibling reordering at any set of nodes. -/
inductive Reordered : {m : ℕ} → PatchTree R W m → PatchTree R W m → Prop
  | node {m n : ℕ} {energy : PartialQuad R (Fin n → R)} {up : (Fin n → R) →ₗ[R] (Fin m → R)}
      {work : (Fin n → R) →ₗ[R] W} {k : ℕ} {width : Fin k → ℕ}
      {down : (j : Fin k) → (Fin n → R) →ₗ[R] (Fin (width j) → R)}
      {children : (j : Fin k) → PatchTree R W (width j)} (σ : Equiv.Perm (Fin k))
      {children' : (j : Fin k) → PatchTree R W (width (σ j))}
      (h : ∀ j, Reordered (children (σ j)) (children' j)) :
      Reordered (.node n energy up work k width down children)
        (.node n energy up work k (fun j => width (σ j)) (fun j => down (σ j)) children')

omit [FiniteDimensional R W] [IsStrictOrderedRing R] in
theorem Reordered.realizes_iff {m : ℕ} {τ τ' : PatchTree R W m} (h : Reordered τ τ')
    (t : Fin m → R) (w : W) (e : R) : Realizes τ t w e ↔ Realizes τ' t w e := by
  induction h generalizing w e with
  | @node m n energy up work k width down children σ children' h ih =>
    simp only [Realizes, HubOffers]
    constructor
    · rintro ⟨x, c, es, hx, hup, hc, hw, he⟩
      refine ⟨x, fun j => c (σ j), fun j => es (σ j), hx, hup,
        fun j => ⟨(hc (σ j)).1, (ih j _ _ _).mp (hc (σ j)).2⟩, ?_, ?_⟩
      · rw [← hw, Equiv.sum_comp σ fun j => (c j).2]
      · rw [← he, Equiv.sum_comp σ es]
    · rintro ⟨x, c, es, hx, hup, hc, hw, he⟩
      let P := fun i : Fin k => (Fin (width i) → R) × W
      refine ⟨x, Equiv.piCongrLeft P σ c, fun i => es (σ.symm i), hx, hup, fun i => ?_, ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := σ.surjective i
        simp only [Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
        exact ⟨(hc j).1, (ih j _ _ _).mpr (hc j).2⟩
      · rw [← hw, ← Equiv.sum_comp σ]
        simp only [Equiv.piCongrLeft_apply_apply]
      · rw [← he, ← Equiv.sum_comp σ]
        simp only [Equiv.symm_apply_apply]

/-- H6 proved for sibling order. Reordering children anywhere leaves every summary value
unchanged, at every trace and work. -/
theorem Reordered.summary_val {m : ℕ} {τ τ' : PatchTree R W m} (h : Reordered τ τ') :
    (summary τ).val = (summary τ').val :=
  (summary_represents τ).val_eq
    ((summary_represents τ').congr fun p e => (h.realizes_iff p.1 p.2 e).symm)

omit [FiniteDimensional R W] [IsStrictOrderedRing R] in
theorem Reordered.refl : ∀ {m : ℕ} (τ : PatchTree R W m), Reordered τ τ
  | _, .node _ _ _ _ _ _ _ children => .node (Equiv.refl _) fun j => Reordered.refl (children j)

/-- The tree rooted at `r` whose first child `c` hangs from the seam `d = u`. -/
abbrev rootAt {nr nc m k kc : ℕ} (Er : PartialQuad R (Fin nr → R))
    (Ec : PartialQuad R (Fin nc → R)) (wr : (Fin nr → R) →ₗ[R] W) (wc : (Fin nc → R) →ₗ[R] W)
    (d : (Fin nr → R) →ₗ[R] (Fin m → R)) (u : (Fin nc → R) →ₗ[R] (Fin m → R))
    (widthr : Fin k → ℕ) (downr : (j : Fin k) → (Fin nr → R) →ₗ[R] (Fin (widthr j) → R))
    (childr : (j : Fin k) → PatchTree R W (widthr j))
    (widthc : Fin kc → ℕ) (downc : (j : Fin kc) → (Fin nc → R) →ₗ[R] (Fin (widthc j) → R))
    (childc : (j : Fin kc) → PatchTree R W (widthc j)) : PatchTree R W 0 :=
  .node nr Er 0 wr (k + 1) (Fin.cons m widthr) (Fin.cons d downr)
    (Fin.cons (.node nc Ec u wc kc widthc downc childc) childr)

omit [FiniteDimensional R W] [IsStrictOrderedRing R] in
/-- H6, one root move. Moving the root from `r` to its first child `c` keeps every offered
energy at every work. -/
theorem realizes_rootAt_swap {nr nc m k kc : ℕ} (Er : PartialQuad R (Fin nr → R))
    (Ec : PartialQuad R (Fin nc → R)) (wr : (Fin nr → R) →ₗ[R] W) (wc : (Fin nc → R) →ₗ[R] W)
    (d : (Fin nr → R) →ₗ[R] (Fin m → R)) (u : (Fin nc → R) →ₗ[R] (Fin m → R))
    (widthr : Fin k → ℕ) (downr : (j : Fin k) → (Fin nr → R) →ₗ[R] (Fin (widthr j) → R))
    (childr : (j : Fin k) → PatchTree R W (widthr j))
    (widthc : Fin kc → ℕ) (downc : (j : Fin kc) → (Fin nc → R) →ₗ[R] (Fin (widthc j) → R))
    (childc : (j : Fin kc) → PatchTree R W (widthc j)) (b : W) (e : R) :
    Realizes (rootAt Er Ec wr wc d u widthr downr childr widthc downc childc) 0 b e ↔
      Realizes (rootAt Ec Er wc wr u d widthc downc childc widthr downr childr) 0 b e := by
  have side {na nb ka kb : ℕ} (Ea : PartialQuad R (Fin na → R)) (Eb : PartialQuad R (Fin nb → R))
      (wa : (Fin na → R) →ₗ[R] W) (wb : (Fin nb → R) →ₗ[R] W)
      (da : (Fin na → R) →ₗ[R] (Fin m → R)) (db : (Fin nb → R) →ₗ[R] (Fin m → R))
      (widtha : Fin ka → ℕ) (downa : (j : Fin ka) → (Fin na → R) →ₗ[R] (Fin (widtha j) → R))
      (childa : (j : Fin ka) → PatchTree R W (widtha j))
      (widthb : Fin kb → ℕ) (downb : (j : Fin kb) → (Fin nb → R) →ₗ[R] (Fin (widthb j) → R))
      (childb : (j : Fin kb) → PatchTree R W (widthb j)) :
      Realizes (rootAt Ea Eb wa wb da db widtha downa childa widthb downb childb) 0 b e →
        Realizes (rootAt Eb Ea wb wa db da widthb downb childb widtha downa childa) 0 b e := by
    simp only [Realizes, HubOffers, Fin.sum_univ_succ, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ]
    rintro ⟨xa, cs, es, hxa, -, ⟨⟨hd, xb, cb, eb, hxb, hu, hcb, hwb, heb⟩, hrest⟩, hw, he⟩
    refine ⟨xb, Fin.cons (db xb, wa xa + ∑ j : Fin ka, (cs j.succ).2) cb,
      Fin.cons (Ea.form xa xa + ∑ j : Fin ka, es j.succ) eb, hxb, Subsingleton.elim _ _,
      ⟨⟨rfl, xa, fun j : Fin ka => cs j.succ, fun j : Fin ka => es j.succ, hxa, hd.trans hu.symm,
        hrest, rfl, rfl⟩,
        fun i => ?_⟩, ?_, ?_⟩
    · exact hcb i
    · simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hw, ← hwb]
      abel
    · simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← he, ← heb]
      ring
  exact ⟨side Er Ec wr wc d u widthr downr childr widthc downc childc,
    side Ec Er wc wr u d widthc downc childc widthr downr childr⟩

/-- Root moves along an edge and sibling reorders, closed under symmetry and composition. -/
inductive Rerooted : PatchTree R W 0 → PatchTree R W 0 → Prop
  | reorder {τ τ' : PatchTree R W 0} : Reordered τ τ' → Rerooted τ τ'
  | swap {nr nc m k kc : ℕ} (Er : PartialQuad R (Fin nr → R)) (Ec : PartialQuad R (Fin nc → R))
      (wr : (Fin nr → R) →ₗ[R] W) (wc : (Fin nc → R) →ₗ[R] W)
      (d : (Fin nr → R) →ₗ[R] (Fin m → R)) (u : (Fin nc → R) →ₗ[R] (Fin m → R))
      (widthr : Fin k → ℕ) (downr : (j : Fin k) → (Fin nr → R) →ₗ[R] (Fin (widthr j) → R))
      (childr : (j : Fin k) → PatchTree R W (widthr j))
      (widthc : Fin kc → ℕ) (downc : (j : Fin kc) → (Fin nc → R) →ₗ[R] (Fin (widthc j) → R))
      (childc : (j : Fin kc) → PatchTree R W (widthc j)) :
      Rerooted (rootAt Er Ec wr wc d u widthr downr childr widthc downc childc)
        (rootAt Ec Er wc wr u d widthc downc childc widthr downr childr)
  | symm {τ τ' : PatchTree R W 0} : Rerooted τ τ' → Rerooted τ' τ
  | trans {τ τ' τ'' : PatchTree R W 0} : Rerooted τ τ' → Rerooted τ' τ'' → Rerooted τ τ''

omit [FiniteDimensional R W] [IsStrictOrderedRing R] in
theorem Rerooted.realizes_iff {τ τ' : PatchTree R W 0} (h : Rerooted τ τ') (b : W) (e : R) :
    Realizes τ 0 b e ↔ Realizes τ' 0 b e := by
  induction h with
  | reorder h => exact h.realizes_iff 0 b e
  | swap => exact realizes_rootAt_swap ..
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- H6 proved for root moves. The root value is unchanged by any sequence of root moves along
edges and sibling reorders, at every work, including `+∞`. -/
theorem Rerooted.root_val {τ τ' : PatchTree R W 0} (h : Rerooted τ τ') (b : W) :
    (summary τ).val (0, b) = (summary τ').val (0, b) := by
  have := (summary_represents τ).val_eq ((summary_represents τ').congr fun p e => by
    rw [show p.1 = 0 from Subsingleton.elim _ _]
    exact (h.realizes_iff p.2 e).symm)
  exact congrFun this (0, b)

end Tree

end Max.TreeCondensation

/-- info: 'Max.TreeCondensation.hub_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.hub_represents

/-- info: 'Max.TreeCondensation.summary_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.summary_represents

/-- info: 'Max.TreeCondensation.root_admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.root_admits_iff

/-- info: 'Max.TreeCondensation.root_isGLB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.root_isGLB

/-- info: 'Max.TreeCondensation.root_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.root_top_iff

/-- info: 'Max.TreeCondensation.Reordered.summary_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Reordered.summary_val

/-- info: 'Max.TreeCondensation.realizes_rootAt_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.realizes_rootAt_swap

/-- info: 'Max.TreeCondensation.Rerooted.root_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Rerooted.root_val
