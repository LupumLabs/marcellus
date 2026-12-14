import Max.Heat.TreeCondensationRegressions

/-! # Composed dual certificates for strict exclusion

The root fixes one work covector `y`. A subtree exports a reaction covector `ρ` on its
parent seam and a scalar dual energy bound `D`. A patch checks one local product bound for its
own functional `ρ ∘ up - Σ ρⱼ ∘ downⱼ + y ∘ work` against its own energy, and adds the child
bounds. Scalar Cauchy-Schwarz composes the bounds without square roots. Adjoint traces need
not be exported or matched: the local witness field stays inside the patch check.

Ledger:
* H8 soundness proved: `DualCert.sound`, `DualCert.excludes`, `DualCert.val_gt`.
* H8 sharp on the H3 fixture: `hub_cert`, `hub_excludes_iff`. Every `β < 1/5` is excluded and
  `1/5` is the exact value.
* H8 refuted for the reaction-free candidate: `free_incomplete`. With every seam reaction zero
  no certificate excludes `β = 0`, although the value is `1/5`.
* H8 completeness proved for every rooted patch tree: `DualCert.complete`,
  `DualCert.exclusion_iff`. The reactions come from one factorization of the hub residual
  through the seam jump (`exists_factor_on`), after first-order stationarity of the hub
  minimizer (`IsInfProj.pair`). Singular energies and unreachable works are included.
-/

namespace Max.TreeCondensation

open LinearMap (BilinForm)
open PartialQuad

set_option autoImplicit false

section Scalar

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Two product bounds add, with no square roots. -/
theorem sq_add_le_mul_add {a b D₁ D₂ e₁ e₂ : R} (h₁ : a ^ 2 ≤ D₁ * e₁) (h₂ : b ^ 2 ≤ D₂ * e₂)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    (a + b) ^ 2 ≤ (D₁ + D₂) * (e₁ + e₂) := by
  have prod : a ^ 2 * b ^ 2 ≤ (D₁ * e₁) * (D₂ * e₂) :=
    mul_le_mul h₁ h₂ (sq_nonneg b) (mul_nonneg hD₁ he₁)
  have hab : (a * b) ^ 2 ≤ (D₁ * e₂) * (D₂ * e₁) := by
    calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ ≤ (D₁ * e₁) * (D₂ * e₂) := prod
      _ = (D₁ * e₂) * (D₂ * e₁) := by ring
  have p0 : 0 ≤ D₁ * e₂ + D₂ * e₁ := add_nonneg (mul_nonneg hD₁ he₂) (mul_nonneg hD₂ he₁)
  have cross : 2 * (a * b) ≤ D₁ * e₂ + D₂ * e₁ := by
    nlinarith [hab, sq_nonneg (D₁ * e₂ - D₂ * e₁), p0]
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ ≤ D₁ * e₁ + (D₁ * e₂ + D₂ * e₁) + D₂ * e₂ := by linarith
    _ = (D₁ + D₂) * (e₁ + e₂) := by ring

/-- Finitely many product bounds add. -/
theorem sq_sum_le {ι : Type*} (s : Finset ι) (a D e : ι → R)
    (h : ∀ i ∈ s, a i ^ 2 ≤ D i * e i) (hD : ∀ i ∈ s, 0 ≤ D i) (he : ∀ i ∈ s, 0 ≤ e i) :
    (∑ i ∈ s, a i) ^ 2 ≤ (∑ i ∈ s, D i) * ∑ i ∈ s, e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    simp only [Finset.mem_cons, forall_eq_or_imp] at h hD he
    exact sq_add_le_mul_add h.1 (ih h.2 hD.2 he.2) hD.1
      (Finset.sum_nonneg hD.2) he.1 (Finset.sum_nonneg he.2)

end Scalar

section Tree

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : Type} [AddCommGroup W] [Module R W]

/-- Matched energies are nonnegative. -/
theorem Realizes.nonneg : ∀ {m : ℕ} {τ : PatchTree R W m} {t : Fin m → R} {w : W} {e : R},
    Realizes τ t w e → 0 ≤ e
  | _, .node _ energy _ _ _ _ _ _, _, _, _, h => by
    simp only [Realizes, HubOffers] at h
    obtain ⟨x, _, _, _, _, hc, _, he⟩ := h
    exact he ▸ add_nonneg (energy.nonneg x)
      (Finset.sum_nonneg fun j _ => Realizes.nonneg (hc j).2)

/-- A composed dual certificate at the common work covector `y`. The subtree exports the
reaction `ρ` on its parent seam and the dual energy bound `D`. -/
def DualCert (y : W →ₗ[R] R) : {m : ℕ} → PatchTree R W m → ((Fin m → R) →ₗ[R] R) → R → Prop
  | _, .node _ energy up work k width down children, ρ, D =>
    ∃ (ρs : (j : Fin k) → (Fin (width j) → R) →ₗ[R] R) (Ds : Fin k → R) (Dv : R),
      0 ≤ Dv ∧ Dv + ∑ j, Ds j ≤ D ∧
      (∀ x ∈ energy.dom,
        (ρ (up x) - ∑ j, ρs j (down j x) + y (work x)) ^ 2 ≤ Dv * energy.form x x) ∧
      ∀ j, DualCert y (children j) (ρs j) (Ds j)

/-- H8 proved, soundness. A composed certificate bounds the pairing of every matched subtree
field by the product of the dual bound and the field's energy. -/
theorem DualCert.sound {y : W →ₗ[R] R} : ∀ {m : ℕ} (τ : PatchTree R W m)
    {ρ : (Fin m → R) →ₗ[R] R} {D : R}, DualCert y τ ρ D →
      0 ≤ D ∧ ∀ t w e, Realizes τ t w e → (ρ t + y w) ^ 2 ≤ D * e
  | _, .node _ energy up work _ _ down children, ρ, D, h => by
    simp only [DualCert] at h
    obtain ⟨ρs, Ds, Dv, hDv, hD, hloc, hch⟩ := h
    have ih := fun j => DualCert.sound (children j) (hch j)
    have hDs : ∀ j, 0 ≤ Ds j := fun j => (ih j).1
    have sumDs : 0 ≤ ∑ j, Ds j := Finset.sum_nonneg fun j _ => hDs j
    refine ⟨(add_nonneg hDv sumDs).trans hD, ?_⟩
    intro t w e hr
    simp only [Realizes, HubOffers] at hr
    obtain ⟨x, c, es, hx, hup, hc, hw, he⟩ := hr
    have trace : ∑ j, ρs j (c j).1 = ∑ j, ρs j (down j x) :=
      Finset.sum_congr rfl fun j _ => by rw [(hc j).1]
    have split : ρ t + y w = (ρ (up x) - ∑ j, ρs j (down j x) + y (work x)) +
        ∑ j, (ρs j (c j).1 + y (c j).2) := by
      rw [Finset.sum_add_distrib, trace, ← hup, ← hw, map_add, map_sum]
      ring
    have kids := sq_sum_le Finset.univ (fun j => ρs j (c j).1 + y (c j).2) Ds es
      (fun j _ => (ih j).2 _ _ _ (hc j).2) (fun j _ => hDs j) (fun j _ => (hc j).2.nonneg)
    have total := sq_add_le_mul_add (hloc x hx) kids hDv sumDs (energy.nonneg x)
      (Finset.sum_nonneg fun j _ => (hc j).2.nonneg)
    have he0 : 0 ≤ e := he ▸ add_nonneg (energy.nonneg x)
      (Finset.sum_nonneg fun j _ => (hc j).2.nonneg)
    rw [split, ← he]
    exact total.trans (mul_le_mul_of_nonneg_right hD (he ▸ he0))

/-- H8 proved at the root. A strict product test excludes every matched field at work `b`
within the closed budget `β`. -/
theorem DualCert.excludes {τ : PatchTree R W 0} {y : W →ₗ[R] R} {ρ : (Fin 0 → R) →ₗ[R] R}
    {D : R} (h : DualCert y τ ρ D) (b : W) (β : R) (strict : β * D < (y b) ^ 2) :
    ¬ ∃ e, Realizes τ 0 b e ∧ e ≤ β := by
  rintro ⟨e, he, le⟩
  obtain ⟨hD, bound⟩ := h.sound τ
  have := bound 0 b e he
  rw [map_zero, zero_add] at this
  have : (y b) ^ 2 ≤ β * D := this.trans (by rw [mul_comm β]; exact mul_le_mul_of_nonneg_left le hD)
  exact (not_lt_of_ge this) strict

/-- The condensed root value exceeds `β`. -/
theorem DualCert.val_gt [FiniteDimensional R W] {τ : PatchTree R W 0} {y : W →ₗ[R] R}
    {ρ : (Fin 0 → R) →ₗ[R] R} {D : R} (h : DualCert y τ ρ D) (b : W) (β : R)
    (strict : β * D < (y b) ^ 2) : ¬ (summary τ).val (0, b) ≤ β := by
  rw [root_admits_iff]
  exact h.excludes b β strict

/-- The reaction-free candidate: every seam reaction is zero. -/
def FreeCert (y : W →ₗ[R] R) : {m : ℕ} → PatchTree R W m → R → Prop
  | _, .node _ energy _ work k _ _ children, D =>
    ∃ (Ds : Fin k → R) (Dv : R), 0 ≤ Dv ∧ Dv + ∑ j, Ds j ≤ D ∧
      (∀ x ∈ energy.dom, (y (work x)) ^ 2 ≤ Dv * energy.form x x) ∧
      ∀ j, FreeCert y (children j) (Ds j)

omit [IsStrictOrderedRing R] in
/-- Reaction-free certificates are composed certificates with zero reactions. -/
theorem FreeCert.toDualCert {y : W →ₗ[R] R} : ∀ {m : ℕ} (τ : PatchTree R W m) {D : R},
    FreeCert y τ D → DualCert y τ 0 D
  | _, .node _ _ _ _ _ _ _ children, _, h => by
    simp only [FreeCert] at h
    obtain ⟨Ds, Dv, hDv, hD, hloc, hch⟩ := h
    simp only [DualCert]
    exact ⟨fun _ => 0, Ds, Dv, hDv, hD, fun x hx => by simpa using hloc x hx,
      fun j => FreeCert.toDualCert (children j) (hch j)⟩

omit [IsStrictOrderedRing R] in
/-- A larger bound keeps a certificate. -/
theorem DualCert.mono {y : W →ₗ[R] R} {m : ℕ} {τ : PatchTree R W m}
    {ρ : (Fin m → R) →ₗ[R] R} {D D' : R} (h : DualCert y τ ρ D) (le : D ≤ D') :
    DualCert y τ ρ D' := by
  cases τ
  simp only [DualCert] at h ⊢
  obtain ⟨ρs, Ds, Dv, h0, hD, hloc, hch⟩ := h
  exact ⟨ρs, Ds, Dv, h0, hD.trans le, hloc, hch⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A functional vanishing on `D ∩ ker f` agrees on `D` with a functional of `f`. -/
theorem exists_factor_on {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (D : Submodule R X) (f : X →ₗ[R] Y) (g : X →ₗ[R] R)
    (h : ∀ x ∈ D, f x = 0 → g x = 0) : ∃ l : Y →ₗ[R] R, ∀ x ∈ D, g x = l (f x) := by
  let f' : D →ₗ[R] Y := f.comp D.subtype
  obtain ⟨s, hs⟩ := f'.rangeRestrict.exists_rightInverse_of_surjective f'.range_rangeRestrict
  obtain ⟨l, hl⟩ := LinearMap.exists_extend ((g.comp D.subtype).comp s)
  refine ⟨l, fun x hx => ?_⟩
  let r := f'.rangeRestrict ⟨x, hx⟩
  have back : f (s r : X) = f x := congrArg Subtype.val (LinearMap.congr_fun hs r)
  have zero := h ((s r : X) - x) (sub_mem (s r).property hx) (by rw [map_sub, back, sub_self])
  rw [map_sub, sub_eq_zero] at zero
  have lift : l (r : Y) = g (s r : X) := LinearMap.congr_fun hl r
  calc g x = g (s r : X) := zero.symm
    _ = l (r : Y) := lift.symm
    _ = l (f x) := rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A functional on a finite product is the sum of its restrictions to the factors. -/
theorem pi_functional_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
    [∀ j, AddCommGroup (T j)] [∀ j, Module R (T j)] (l : ((j : ι) → T j) →ₗ[R] R)
    (v : (j : ι) → T j) : l v = ∑ j, (l.comp (LinearMap.single R T j)) (v j) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  rfl

variable [FiniteDimensional R W]

/-- Completeness at a subtree. A point of the summary domain whose form pairing is the
functional `ρ ⊕ y` yields a composed certificate with bound equal to its summary value. -/
theorem DualCert.complete_aux : ∀ {m : ℕ} (τ : PatchTree R W m) (ρ : (Fin m → R) →ₗ[R] R)
    (y : W →ₗ[R] R) (p : (Fin m → R) × W), p ∈ (summary τ).dom →
    (∀ p' ∈ (summary τ).dom, (summary τ).form p p' = ρ p'.1 + y p'.2) →
    DualCert y τ ρ ((summary τ).form p p)
  | _, .node n energy up work k width down children, ρ, y, p, hp, hpair => by
    classical
    let S := fun j => summary (children j)
    let Q := hubQuad energy down S
    have hS : IsInfProj Q (hubPort up work)
        (summary (.node n energy up work k width down children)) :=
      isInfProj_infProj _ _
    obtain ⟨z, hz, hzQ, hzS⟩ := hS.attain hp
    have hQ (z' : (Fin n → R) × ((j : Fin k) → (Fin (width j) → R) × W)) :
        Q.form z z' = energy.form z.1 z'.1 + ∑ j, (S j).form (z.2 j) (z'.2 j) :=
      form_hubQuad energy down S z z'
    have pairQ (z' : (Fin n → R) × ((j : Fin k) → (Fin (width j) → R) × W)) (hz' : z' ∈ Q.dom) :
        Q.form z z' = ρ (up z'.1) + y (work z'.1 + ∑ j, (z'.2 j).2) := by
      have := hS.pair hzQ (by rw [hzS, hz]) hz'
      rw [this, hz, hpair _ (hS.le hz').1]
      obtain ⟨x', c'⟩ := z'
      simp only [hubPort_apply]
    let D : Submodule R ((Fin n → R) × ((j : Fin k) → (Fin (width j) → R) × W)) :=
      energy.dom.comap (LinearMap.fst R _ _) ⊓ ⨅ j, (S j).dom.comap (slot j)
    have memD (z' : (Fin n → R) × ((j : Fin k) → (Fin (width j) → R) × W)) :
        z' ∈ D ↔ z'.1 ∈ energy.dom ∧ ∀ j, z'.2 j ∈ (S j).dom := by
      simp [D, Submodule.mem_iInf, slot]
    let Ψ := ((ρ.coprod y).comp (hubPort up work)) - Q.form z
    obtain ⟨l, hl⟩ := exists_factor_on D (hubJump down) Ψ fun z' hz' hj => by
      have seams : ∀ j, down j z'.1 = (z'.2 j).1 := fun j => by
        have := congrFun hj j
        simpa [hubJump, slot, sub_eq_zero] using this
      have mem : z' ∈ Q.dom := (mem_dom_hubQuad energy down S z').mpr
        ⟨((memD z').mp hz').1, fun j => ⟨((memD z').mp hz').2 j, seams j⟩⟩
      obtain ⟨x', c'⟩ := z'
      simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, hubPort_apply,
        LinearMap.coprod_apply, pairQ _ mem, sub_self]
    let ρs : (j : Fin k) → (Fin (width j) → R) →ₗ[R] R := fun j =>
      l.comp (LinearMap.single R (fun j => Fin (width j) → R) j)
    have hubPair (x : Fin n → R) (hx : x ∈ energy.dom) :
        energy.form z.1 x = ρ (up x) - ∑ j, ρs j (down j x) + y (work x) := by
      have hx' : ((x, 0) : (Fin n → R) × ((j : Fin k) → (Fin (width j) → R) × W)) ∈ D :=
        (memD _).mpr ⟨hx, fun j => (S j).dom.zero_mem⟩
      have := hl _ hx'
      rw [pi_functional_eq l] at this
      simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, hubPort_apply,
        LinearMap.coprod_apply, hQ, Pi.zero_apply, Prod.snd_zero, Finset.sum_const_zero,
        add_zero, map_zero] at this
      simp only [hubJump, slot, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.coe_proj, Function.eval,
        Pi.zero_apply, Prod.fst_zero, sub_zero] at this
      change _ = ∑ j, ρs j (down j x) at this
      linarith
    have childPair (j : Fin k) (p' : (Fin (width j) → R) × W) (hp' : p' ∈ (S j).dom) :
        (S j).form (z.2 j) p' = ρs j p'.1 + y p'.2 := by
      let c : (i : Fin k) → (Fin (width i) → R) × W := Pi.single j p'
      have hc : ∀ i, c i ∈ (S i).dom := fun i => by
        by_cases hi : i = j
        · subst hi
          simpa [c] using hp'
        · simp [c, Pi.single_eq_of_ne hi, (S i).dom.zero_mem]
      have hz' : ((0, c) : (Fin n → R) × ((j : Fin k) → (Fin (width j) → R) × W)) ∈ D :=
        (memD _).mpr ⟨energy.dom.zero_mem, hc⟩
      have := hl _ hz'
      rw [pi_functional_eq l] at this
      have work_sum : ∑ i, (c i).2 = p'.2 := by
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [c, Pi.single_eq_of_ne hi])
          (by simp)]
        simp [c]
      have form_sum : ∑ i, (S i).form (z.2 i) (c i) = (S j).form (z.2 j) p' := by
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [c, Pi.single_eq_of_ne hi])
          (by simp)]
        simp [c]
      have jump_sum : ∑ i, (l.comp (LinearMap.single R (fun j => Fin (width j) → R) i))
          ((hubJump down (0, c)) i) = -ρs j p'.1 := by
        rw [Finset.sum_eq_single j (fun i _ hi => by
          simp [hubJump, slot, c, Pi.single_eq_of_ne hi]) (by simp)]
        simp [hubJump, slot, c, ρs, Pi.single_neg]
      rw [jump_sum] at this
      simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, hubPort_apply,
        LinearMap.coprod_apply, hQ, map_zero, zero_add, work_sum, form_sum] at this
      linarith
    simp only [DualCert]
    refine ⟨ρs, fun j => (S j).form (z.2 j) (z.2 j), energy.form z.1 z.1, energy.nonneg _, ?_,
      fun x hx => ?_, fun j => ?_⟩
    · rw [← hzS, hQ]
    · rw [← hubPair x hx]
      exact energy.form.apply_sq_le_of_symm energy.psd.isNonneg.nonneg
        (LinearMap.BilinForm.isSymm_iff.mp energy.psd.isSymm) z.1 x
    · have hzj := (((mem_dom_hubQuad energy down S z).mp hzQ).2 j).1
      exact DualCert.complete_aux (children j) (ρs j) y (z.2 j) hzj (childPair j)

/-- H8 proved, completeness. Every strict exclusion of the condensed root value has a
composed certificate with zero root reaction. -/
theorem DualCert.complete (τ : PatchTree R W 0) (b : W) (β : R)
    (h : ¬ (summary τ).val (0, b) ≤ β) :
    ∃ (y : W →ₗ[R] R) (D : R), DualCert y τ 0 D ∧ β * D < (y b) ^ 2 := by
  have triv (y : W →ₗ[R] R) (hy : ∀ p' ∈ (summary τ).dom, y p'.2 = 0) : DualCert y τ 0 0 := by
    have := DualCert.complete_aux τ 0 y 0 (summary τ).dom.zero_mem fun p' hp' => by
      simp [hy p' hp']
    simpa using this
  have split (p' : (Fin 0 → R) × W) : p' = (0, p'.2) := Prod.ext (Subsingleton.elim _ _) rfl
  rcases lt_or_ge β 0 with hβ | hβ
  · exact ⟨0, 1, (triv 0 fun _ _ => rfl).mono zero_le_one, by simpa using hβ⟩
  by_cases hb : ((0 : Fin 0 → R), b) ∈ (summary τ).dom
  · have hE : β < (summary τ).form (0, b) (0, b) := by
      rw [val_of_mem hb] at h
      exact lt_of_not_ge fun h' => h (WithTop.coe_le_coe.mpr h')
    let y := ((summary τ).form (0, b)).comp (LinearMap.inr R (Fin 0 → R) W)
    have cert := DualCert.complete_aux τ 0 y (0, b) hb fun p' _ => by
      rw [split p']
      simp [y]
    refine ⟨y, _, cert, ?_⟩
    change β * (summary τ).form (0, b) (0, b) < ((summary τ).form (0, b) (0, b)) ^ 2
    nlinarith
  · have hb' : b ∉ (summary τ).dom.comap (LinearMap.inr R (Fin 0 → R) W) := hb
    obtain ⟨y, hyb, hyW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb' inferInstance
    refine ⟨y, 0, triv y fun p' hp' => ?_, ?_⟩
    · have mem : p'.2 ∈ (summary τ).dom.comap (LinearMap.inr R (Fin 0 → R) W) := by
        change (0, p'.2) ∈ (summary τ).dom
        rwa [← split p']
      have := Submodule.mem_map_of_mem (f := y) mem
      rw [hyW] at this
      exact (Submodule.mem_bot R).mp this
    · rw [mul_zero]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hyb).symm

/-- H8 proved. The condensed root value exceeds `β` exactly when a composed certificate
witnesses it. -/
theorem DualCert.exclusion_iff (τ : PatchTree R W 0) (b : W) (β : R) :
    ¬ (summary τ).val (0, b) ≤ β ↔
      ∃ (y : W →ₗ[R] R) (D : R), DualCert y τ 0 D ∧ β * D < (y b) ^ 2 :=
  ⟨DualCert.complete τ b β, fun ⟨_, _, h, strict⟩ => h.val_gt b β strict⟩

end Tree

namespace Regressions

/-- The work covector `y = 1/5`. -/
def y₅ : ℚ →ₗ[ℚ] ℚ := (1 / 5 : ℚ) • LinearMap.id

/-- The certificate on the H3 fixture: child reaction `-s/5`, hub bound `4/25`, child bound
`1/25`. -/
theorem hub_cert : DualCert y₅ (hub 1 zero_le_one) 0 (1 / 5) := by
  have child_cert : DualCert y₅ child ((-1 / 5 : ℚ) • coord 0) (1 / 25) := by
    simp only [child, DualCert]
    refine ⟨fun j => j.elim0, fun j => j.elim0, 1 / 25, by norm_num, by simp, fun x _ => ?_,
      fun j => j.elim0⟩
    simp only [ofForm, y₅, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero, coord, LinearMap.coe_proj,
      Function.eval, LinearMap.pi_apply, LinearMap.add_apply, sq_apply]
    nlinarith [sq_nonneg (x 1)]
  simp only [hub, DualCert]
  refine ⟨fun _ => (-1 / 5 : ℚ) • coord 0, fun _ => 1 / 25, 4 / 25, by norm_num, by norm_num,
    fun x _ => ?_, fun _ => child_cert⟩
  simp only [ofForm, y₅, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    LinearMap.zero_apply, Fin.sum_univ_one, coord, LinearMap.coe_proj, Function.eval,
    sq_apply, one_mul]
  nlinarith [sq_nonneg (x 0)]

/-- The composed certificate excludes exactly the budgets below the exact value `1/5`. -/
theorem hub_excludes_iff (β : ℚ) :
    ¬ (summary (hub 1 zero_le_one)).val (0, 1) ≤ β ↔ β < 1 / 5 := by
  constructor
  · intro h
    by_contra hβ
    push Not at hβ
    exact h (by rw [condensed_value]; exact WithTop.coe_le_coe.mpr hβ)
  · intro hβ
    apply hub_cert.val_gt 1 β
    simp only [y₅, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    linarith

/-- H8 refuted for the reaction-free candidate. Every such certificate on the H3 fixture has
`y 1 = 0`, so none excludes the budget `0`, yet the exact value is `1/5`. -/
theorem free_incomplete :
    (∀ (y : ℚ →ₗ[ℚ] ℚ) (D : ℚ), FreeCert y (hub 1 zero_le_one) D → ¬ 0 * D < (y 1) ^ 2) ∧
      ¬ (summary (hub 1 zero_le_one)).val (0, 1) ≤ (0 : ℚ) := by
  refine ⟨fun y D h => ?_, (hub_excludes_iff 0).mpr (by norm_num)⟩
  simp only [hub, FreeCert] at h
  obtain ⟨_, _, -, -, -, hch⟩ := h
  have hc := hch 0
  simp only [child, FreeCert] at hc
  obtain ⟨_, Dv, -, -, hloc, -⟩ := hc
  have := hloc ![1, 0] Submodule.mem_top
  simp only [ofForm, coord, LinearMap.add_apply, LinearMap.coe_proj, Function.eval, sq_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, mul_zero] at this
  rw [zero_mul]
  exact not_lt_of_ge this

end Regressions

end Max.TreeCondensation

/-- info: 'Max.TreeCondensation.DualCert.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.DualCert.sound

/-- info: 'Max.TreeCondensation.DualCert.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.DualCert.excludes

/-- info: 'Max.TreeCondensation.Regressions.hub_excludes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Regressions.hub_excludes_iff

/-- info: 'Max.TreeCondensation.Regressions.free_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Regressions.free_incomplete

/-- info: 'Max.TreeCondensation.DualCert.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.DualCert.complete

/-- info: 'Max.TreeCondensation.DualCert.exclusion_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.DualCert.exclusion_iff
