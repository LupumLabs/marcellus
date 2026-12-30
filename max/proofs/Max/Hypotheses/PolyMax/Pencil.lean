import Max.Hypotheses.PolyMax.Basic
import Max.Hypotheses.PolyMax.Regions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Isolated equilibria shared by a space of strengths

Choose sites whose unit charges form a basis modulo the strength space.
Their individual forces must then determine every site's force. Only the
pivot sites need auxiliary inverse cubes, even if no single field has
isolated zeros.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology Module MvPolynomial

set_option autoImplicit false
noncomputable section

variable {ι κ δ : Type*} [Fintype ι]

/-- All strengths in W give an equilibrium here. -/
def commonRoot (p : ι → Space) (W : Submodule ℝ (ι → ℝ)) (x : Space) : Prop :=
  ∀ q ∈ W, Equilibrium p q x

namespace Pencil

private def force (p : ι → Space) (x : Space) (i : ι) (j : Fin 3) : ℝ :=
  (dist x (p i) ^ 3)⁻¹ * (x j - p i j)

private def response (p : ι → Space) (x : Space) (j : Fin 3) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  (Pi.basisFun ℝ ι).constr ℝ fun i => force p x i j

private theorem response_apply (p : ι → Space) (x : Space) (j : Fin 3) (q : ι → ℝ) :
    response p x j q = field p q x j := by
  rw [response, Basis.constr_apply_fintype]
  simp only [force, field, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, weight, div_eq_mul_inv, mul_assoc, Basis.equivFun_apply,
    Pi.basisFun_repr]

variable {W : Submodule ℝ (ι → ℝ)} {p : ι → Space} {x : Space}
  {a : δ → ι} {b : Basis δ ℝ ((ι → ℝ) ⧸ W)} [Fintype δ]

private def coeff (b : Basis δ ℝ ((ι → ℝ) ⧸ W)) (i : ι) (k : δ) : ℝ :=
  b.repr (W.mkQ (Pi.basisFun ℝ ι i)) k

private theorem common_iff (hb : ∀ k, b k = W.mkQ (Pi.basisFun ℝ ι (a k))) :
    commonRoot p W x ↔ (∀ i, x ≠ p i) ∧
      ∀ i j, (∑ k, coeff b i k * force p x (a k) j) = force p x i j := by
  constructor
  · intro h
    refine ⟨(h 0 W.zero_mem).1, fun i j => ?_⟩
    have ker : W ≤ LinearMap.ker (response p x j) := by
      intro q hq
      rw [LinearMap.mem_ker, response_apply, (h q hq).2]
      rfl
    have e := congrArg (W.liftQ (response p x j) ker)
      (b.sum_repr (W.mkQ (Pi.basisFun ℝ ι i)))
    simp only [map_sum, map_smul, hb, Submodule.mkQ_apply, Submodule.liftQ_apply,
      response, Basis.constr_basis, smul_eq_mul] at e
    exact e
  · rintro ⟨away, h⟩ q hq
    refine ⟨away, PiLp.ext fun j => ?_⟩
    let L := b.constr ℝ fun k => force p x (a k) j
    have e : response p x j = L.comp W.mkQ := by
      apply (Pi.basisFun ℝ ι).ext
      intro i
      unfold L
      rw [response, Basis.constr_basis, LinearMap.comp_apply,
        Basis.constr_apply_fintype]
      exact (h i j).symm
    rw [← response_apply, e, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr hq, map_zero]
    rfl

private abbrev Coord (δ : Type*) := Fin 3 ⊕ δ
private abbrev Poly (δ : Type*) := MvPolynomial (Coord δ) ℝ

private def point (y : Coord δ → ℝ) : Space :=
  WithLp.toLp 2 (fun j => y (.inl j))

private def encode (p : ι → Space) (a : δ → ι) (x : Space) : Coord δ → ℝ :=
  Sum.elim (fun j => x j) fun k => (dist x (p (a k)) ^ 3)⁻¹

private def offset (p : ι → Space) (i : ι) (j : Fin 3) : Poly δ :=
  X (.inl j) - C (p i j)

private def radiusSq (p : ι → Space) (i : ι) : Poly δ :=
  ∑ j, offset p i j ^ 2

private def predicted (p : ι → Space) (a : δ → ι) (c : ι → δ → ℝ)
    (i : ι) (j : Fin 3) : Poly δ :=
  ∑ k, C (c i k) * (X (.inr k) * offset p (a k) j)

/-- At a solution the dot product of displacement and force is the inverse distance. -/
private def radial (p : ι → Space) (a : δ → ι) (c : ι → δ → ℝ) (i : ι) : Poly δ :=
  ∑ j, predicted p a c i j * offset p i j

private def energy (p : ι → Space) (a : δ → ι) (c : ι → δ → ℝ) : Poly δ :=
  ∑ i, ((radiusSq p i * radial p a c i ^ 2 - 1) ^ 2 +
    ∑ j, (radiusSq p i * predicted p a c i j - radial p a c i * offset p i j) ^ 2)

variable {c : ι → δ → ℝ}

private theorem degree (p : ι → Space) (a : δ → ι) (c : ι → δ → ℝ) :
    (energy p a c).totalDegree ≤ 16 := by
  have ho (i : ι) (j : Fin 3) : (offset (δ := δ) p i j).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  have hr (i : ι) : (radiusSq (δ := δ) p i).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun j _ => (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (ho i j))
  have hp (i : ι) (j : Fin 3) : (predicted p a c i j).totalDegree ≤ 2 := by
    refine totalDegree_finsetSum_le fun k _ => (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul ..).trans (Nat.add_le_add (show _ ≤ 1 from by simp) (ho _ _))
  have hd (i : ι) : (radial p a c i).totalDegree ≤ 3 :=
    totalDegree_finsetSum_le fun j _ => (totalDegree_mul ..).trans (Nat.add_le_add (hp i j) (ho i j))
  refine totalDegree_finsetSum_le fun i _ =>
    (totalDegree_add ..).trans (max_le ?_ (totalDegree_finsetSum_le fun j _ => ?_))
  · refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2
      ((totalDegree_sub ..).trans (max_le (show _ ≤ 8 from ?_) (by simp))))
    exact (totalDegree_mul ..).trans
      (Nat.add_le_add (hr i) ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (hd i))))
  · refine le_trans (b := 8) ?_ (by decide)
    exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2
      ((totalDegree_sub ..).trans (max_le
        ((totalDegree_mul ..).trans (Nat.add_le_add (hr i) (hp i j)))
        ((totalDegree_mul ..).trans (show _ ≤ 3 + 1 from Nat.add_le_add (hd i) (ho i j))))))

private theorem nonneg (p : ι → Space) (a : δ → ι) (c : ι → δ → ℝ) (y : Coord δ → ℝ) :
    0 ≤ eval y (energy p a c) := by
  simp only [energy, map_sum, map_add, map_pow]
  exact Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype ι] [Fintype δ] in
private theorem radius_eval (p : ι → Space) (y : Coord δ → ℝ) (i : ι) :
    eval y (radiusSq p i) = dist (point y) (p i) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [radiusSq, offset, map_sub, map_pow, map_sum, eval_X, eval_C, Real.dist_eq, sq_abs]
  rfl

private theorem zero_iff (y : Coord δ → ℝ) :
    eval y (energy p a c) = 0 ↔ ∀ i,
      dist (point y) (p i) ^ 2 * eval y (radial p a c i) ^ 2 = 1 ∧
      ∀ j, dist (point y) (p i) ^ 2 * eval y (predicted p a c i j) =
        eval y (radial p a c i) * (point y j - p i j) := by
  simp only [energy, map_sum, map_add, map_pow, map_sub, map_mul, map_one, radius_eval,
    offset, eval_X, eval_C]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  simp only [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sq_eq_zero_iff, sub_eq_zero,
    Finset.mem_univ, forall_true_left]
  rfl

omit [Fintype ι] in
private theorem predicted_eval (p : ι → Space) (a : δ → ι) (c : ι → δ → ℝ)
    (x : Space) (i : ι) (j : Fin 3) :
    eval (encode p a x) (predicted p a c i j) =
      ∑ k, c i k * force p x (a k) j := by
  simp only [predicted, offset, map_sum, map_mul, map_sub, eval_C, eval_X, force]
  rfl

private theorem encoded (hb : ∀ k, b k = W.mkQ (Pi.basisFun ℝ ι (a k)))
    (h : commonRoot p W x) :
    eval (encode p a x) (energy p a (coeff b)) = 0 ∧
    ∀ i, 0 < eval (encode p a x) (radial p a (coeff b) i) := by
  obtain ⟨away, pred⟩ := (common_iff hb).mp h
  have hp (i : ι) (j : Fin 3) : eval (encode p a x) (predicted p a (coeff b) i j) =
      force p x i j := (predicted_eval ..).trans (pred i j)
  have hr (i : ι) : eval (encode p a x) (radial p a (coeff b) i) =
      (dist x (p i))⁻¹ := by
    have e : eval (encode p a x) (radial p a (coeff b) i) =
        (dist x (p i) ^ 3)⁻¹ * eval (encode p a x) (radiusSq p i) := by
      simp only [radial, radiusSq, map_sum, map_mul, hp, offset,
        map_sub, eval_X, eval_C, force, Finset.mul_sum, mul_assoc, sq]
      rfl
    rw [e, radius_eval]
    change (dist x (p i) ^ 3)⁻¹ * dist x (p i) ^ 2 = _
    field_simp [dist_ne_zero.mpr (away i)]
  refine ⟨(zero_iff _).mpr (fun i => ?_), fun i => by
    rw [hr]; exact inv_pos.mpr (dist_pos.mpr (away i))⟩
  simp only [hr, hp, force, show point (encode p a x) = x from rfl]
  constructor
  · field_simp [dist_ne_zero.mpr (away i)]
  · intro j
    field_simp [dist_ne_zero.mpr (away i)]

private theorem decode (hb : ∀ k, b k = W.mkQ (Pi.basisFun ℝ ι (a k)))
    {y : Coord δ → ℝ} (pos : ∀ i, 0 < eval y (radial p a (coeff b) i))
    (h : eval y (energy p a (coeff b)) = 0) :
    commonRoot p W (point y) ∧ y = encode p a (point y) := by
  classical
  have eq := (zero_iff _).mp h
  have mul (i : ι) : dist (point y) (p i) * eval y (radial p a (coeff b) i) = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg dist_nonneg (pos i).le) zero_le_one).mp
    rw [mul_pow, (eq i).1, one_pow]
  have ne (i : ι) : dist (point y) (p i) ≠ 0 := left_ne_zero_of_mul_eq_one (mul i)
  have pred (i : ι) (j : Fin 3) : eval y (predicted p a (coeff b) i j) =
      force p (point y) i j := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne i))
    rw [(eq i).2 j, eq_inv_of_mul_eq_one_right (mul i), force]
    field_simp [ne i]
  have he : y = encode p a (point y) := by
    funext s
    cases s with
    | inl j => rfl
    | inr k =>
      obtain ⟨j, hj⟩ : ∃ j, point y j ≠ p (a k) j := by
        by_contra! e
        exact ne (a k) (dist_eq_zero.mpr (PiLp.ext e))
      have hk := pred (a k) j
      simp only [predicted, map_sum, map_mul, eval_C, eval_X, coeff, ← hb,
        Basis.repr_self, Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, offset, map_sub, force] at hk
      exact mul_right_cancel₀ (sub_ne_zero.mpr hj) hk
  refine ⟨(common_iff hb).mpr ⟨fun i => dist_ne_zero.mp (ne i), fun i j => ?_⟩, he⟩
  rw [← predicted_eval, ← (pred i j)]
  exact congrArg (fun z => eval z (predicted p a (coeff b) i j)) he.symm

private theorem isolated (hb : ∀ k, b k = W.mkQ (Pi.basisFun ℝ ι (a k)))
    (h : commonRoot p W x) (iso : ∀ᶠ z in 𝓝 x, commonRoot p W z → z = x) :
    ∀ᶠ y in 𝓝 (encode p a x), eval y (energy p a (coeff b)) = 0 → y = encode p a x := by
  have pos : ∀ᶠ y in 𝓝 (encode p a x), ∀ i, 0 < eval y (radial p a (coeff b) i) :=
    eventually_all.mpr fun i => continuousAt_const.eventually_lt
      (radial p a (coeff b) i).continuous_eval.continuousAt ((encoded hb h).2 i)
  have ht : Tendsto point (𝓝 (encode p a x)) (𝓝 x) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      continuous_apply (Sum.inl j : Coord δ))).continuousAt
  filter_upwards [pos, ht.eventually iso] with y hy near eq
  obtain ⟨root, e⟩ := decode hb hy eq
  exact e.trans (congrArg (encode p a) (near root))

omit [Fintype ι] in
private theorem rows_surjective {r : δ → (ι → ℝ) →ₗ[ℝ] ℝ}
    (ind : LinearIndependent ℝ r) : Function.Surjective (LinearMap.pi r) := by
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have eq : ∑ j, f (Pi.basisFun ℝ δ j) • r j = 0 := by
    ext q
    have e := congrArg f ((Pi.basisFun ℝ δ).sum_repr (LinearMap.pi r q))
    rw [show f (LinearMap.pi r q) = 0 from hk (LinearMap.mem_range_self _ _)] at e
    simp only [map_sum, map_smul, Pi.basisFun_repr, LinearMap.pi_apply, smul_eq_mul] at e
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm,
      LinearMap.zero_apply] using e
  exact hf ((Pi.basisFun ℝ δ).ext (Fintype.linearIndependent_iff.mp ind _ eq))

private theorem pivots {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : (ι → ℝ) →ₗ[ℝ] V} (surj : Function.Surjective L) :
    ∃ (a : Fin (finrank ℝ V) ↪ ι) (b : Basis (Fin (finrank ℝ V)) ℝ V),
      ∀ j, b j = L (Pi.basisFun ℝ ι (a j)) := by
  classical
  let v := L ∘ Pi.basisFun ℝ ι
  have span : Submodule.span ℝ (Set.range v) = ⊤ := by
    unfold v
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top]
    exact surj
  obtain ⟨γ, a, ha, hs, hi⟩ := exists_linearIndependent' ℝ v
  letI := Fintype.ofInjective a ha
  let b := Basis.mk hi (hs.trans span).ge
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  refine ⟨⟨a ∘ e.symm, ha.comp e.symm.injective⟩, b.reindex e, fun j => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.mk_apply ..

private theorem columns {L : (ι → ℝ) →ₗ[ℝ] (δ → ℝ)}
    (surj : Function.Surjective L) :
    ∃ sites : Fin (Fintype.card δ) ↪ ι, ∀ y, ∃ h : ι → ℝ,
      (∀ i, i ∉ Set.range sites → h i = 0) ∧ L h = y := by
  classical
  obtain ⟨a, b, hb⟩ := pivots surj
  have card := finrank_pi (ι := δ) ℝ
  let e := (finCongr card).symm
  refine ⟨⟨a ∘ e, a.injective.comp e.injective⟩, fun y =>
    ⟨∑ j, b.repr y j • Pi.basisFun ℝ ι (a j), ?_, ?_⟩⟩
  · intro i hout
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have ne : i ≠ a j := fun he => hout ⟨e.symm j,
      (congrArg a (e.apply_symm_apply j)).trans he.symm⟩
    simp [Pi.basisFun_apply, ne]
  · rw [map_sum]
    simp only [map_smul]
    simpa only [hb] using b.sum_repr y

end Pencil

variable {W : Submodule ℝ (ι → ℝ)} {p : ι → Space}

/-- Only the codimension of the strength space enters. Isolation is relative
to the common locus, even when every individual zero lies on a curve. -/
theorem common_root_bound [Fintype κ] {x : κ → Space} (inj : Function.Injective x)
    (root : ∀ k, commonRoot p W (x k))
    (iso : ∀ k, ∀ᶠ z in 𝓝 (x k), commonRoot p W z → z = x k) :
    Fintype.card κ ≤ 16 ^ (3 + finrank ℝ ((ι → ℝ) ⧸ W)) := by
  classical
  obtain ⟨a, b, hb⟩ := Pencil.pivots W.mkQ_surjective
  have enc : Function.Injective (fun k => Pencil.encode p a (x k)) :=
    fun _ _ e => inj (congrArg Pencil.point e)
  have bound := isolated_zero_bound (by decide : 0 < 16)
    (Pencil.degree p a (Pencil.coeff b)) (Pencil.nonneg _ _ _) enc
    (fun k => (Pencil.encoded hb (root k)).1) (fun k => Pencil.isolated hb (root k) (iso k))
  simpa only [Pencil.Coord, Fintype.card_sum, Fintype.card_fin] using bound

/-- Among M isolated roots one can prescribe at least log₁₆ M - 3 scalar
field responses independently, varying only as many charges. -/
theorem sparse_response [Fintype κ] {x : κ → Space} {q : ι → ℝ}
    (inj : Function.Injective x) (root : ∀ k, x k ∈ isolatedLocus p q) :
    ∃ (d : ℕ) (obs : Fin d ↪ κ × Fin 3) (sites : Fin d ↪ ι),
      Fintype.card κ ≤ 16 ^ (3 + d) ∧
      ∀ y : Fin d → ℝ, ∃ h : ι → ℝ, (∀ i, i ∉ Set.range sites → h i = 0) ∧
        ∀ t, field p h (x (obs t).1) (obs t).2 = y t := by
  classical
  let r := fun u : κ × Fin 3 => Pencil.response p (x u.1) u.2
  obtain ⟨δ, a, ha, hs, hi⟩ := exists_linearIndependent' ℝ r
  letI := Fintype.ofInjective a ha
  let L := LinearMap.pi (r ∘ a)
  have surj : Function.Surjective L := Pencil.rows_surjective hi
  have hq : q ∈ LinearMap.ker L := by
    ext t
    change Pencil.response p (x (a t).1) (a t).2 q = 0
    rw [Pencil.response_apply, (root (a t).1).1.2]
    rfl
  have shared (k : κ) : commonRoot p (LinearMap.ker L) (x k) := by
    intro h hh
    refine ⟨(root k).1.1, PiLp.ext fun j => ?_⟩
    have mem : r (k, j) ∈ Submodule.span ℝ (Set.range (r ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
    rw [← Pencil.response_apply]
    change r (k, j) h = 0
    rw [← hc, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun t _ => by
      rw [LinearMap.smul_apply, show (r ∘ a) t h = 0 from congrFun (LinearMap.mem_ker.mp hh) t,
        smul_zero]
  have bound := common_root_bound inj shared fun k =>
    (root k).2.mono fun z hz he => hz (he q hq)
  rw [(L.quotKerEquivOfSurjective surj).finrank_eq, finrank_pi] at bound
  obtain ⟨sites, control⟩ := Pencil.columns surj
  let e := Fintype.equivFin δ
  refine ⟨Fintype.card δ, ⟨a ∘ e.symm, ha.comp e.symm.injective⟩, sites, bound, fun y => ?_⟩
  obtain ⟨h, supp, eq⟩ := control (y ∘ e)
  refine ⟨h, supp, fun t => ?_⟩
  rw [← Pencil.response_apply]
  exact (congrFun eq (e.symm t)).trans (congrArg y (e.apply_symm_apply t))

end
end Max.Hypotheses.PolyMax
