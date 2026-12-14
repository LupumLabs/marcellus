import Max.Hypotheses.Electrostatics.KelvinPairLaw

/-! # Inversion in a sphere centered at the partner of infinity

With seven spanning sites in three dimensions there are three degrees
of freedom in the affine relations. Restrict to the positive member of
each finite pair. This gives independent coordinates. A relation on
one pair and the center then determines the inversion radius.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

open SevenSystem EuclideanGeometry

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {C : ℝ} {k : ι} {τ : ι → ι} {x : V}

structure SpherePairs (p : ι → V) (q : ι → ℝ) (C : ℝ) (k : ι) (τ : ι → ι) : Prop where
  inv : Function.Involutive τ
  fixed : τ k = k
  opposite : ∀ i, i ≠ k → q i * q (τ i) < 0
  positive : 0 < q k / C
  pair : ∀ w, Relation p w → ∀ i, i ≠ k → q i ^ 2 * w i + q (τ i) ^ 2 * w (τ i) = 0
  center : ∀ w, Relation p w → ∀ y, ∑ i, w i * dist y (p i) ^ 2 = (q k / C) ^ 2 * w k

theorem sphere_pairs {σ : Option ι → Option ι} (hq : ∀ i, q i ≠ 0) (nz : C ≠ 0)
    (inv : Function.Involutive σ) (ne : ∀ i, σ i ≠ i)
    (law : ∀ w ∈ graph p, ∀ i : Option ι,
      i.elim (-C) q ^ 2 * w i + (σ i).elim (-C) q ^ 2 * w (σ i) = 0)
    (hx : Exceptional p q x) (level : potential p q x = C) :
    ∃ k τ, σ none = some k ∧ (∀ i, i ≠ k → σ (some i) = some (τ i)) ∧
      SpherePairs p q C k τ := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (ne none)
  let τ (i : ι) := (σ (some i)).getD k
  have back : σ (some k) = none := hk ▸ inv none
  have fixed : τ k = k := by simp [τ, back]
  have image (i) (hi : i ≠ k) : σ (some i) = some (τ i) := by
    have h := inv.injective.ne (Option.some_injective ι |>.ne hi)
    rw [back] at h
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h
    simp [τ, hj]
  have geom := graph_distance law hx level none
  simp only [hk, Option.elim_some, Option.elim_none, neg_neg, mul_one] at geom
  refine ⟨k, τ, hk, image, ?_, fixed, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = k
    · rw [hi, fixed, fixed]
    unfold τ at *
    rw [← image i hi, inv]
    rfl
  · intro i hi
    simpa only [image i hi, Option.elim_some] using graph_opposite hq nz law hx level (some i)
  · rw [geom, mul_div_cancel_left₀ _ nz]
    exact dist_pos.mpr (hx.1.1 k)
  · intro w hw i hi
    let u := (graphEquiv p).symm ⟨w, mem_moments.mpr hw⟩
    have h := law u u.property (some i)
    rw [image i hi] at h
    exact h
  · intro w hw y
    let u := (graphEquiv p).symm ⟨w, mem_moments.mpr hw⟩
    have h := law u u.property none
    rw [hk] at h
    change (-C) ^ 2 * u.val none + q k ^ 2 * w k = 0 at h
    have e : u.val none + ∑ i, w i * dist y (p i) ^ 2 = 0 := u.property.2 y
    field_simp
    linear_combination C ^ 2 * e - h

namespace SpherePairs

theorem away (H : SpherePairs p q C k τ) {i} (hi : i ≠ k) : τ i ≠ k :=
  fun eq => hi (H.inv.injective (eq.trans H.fixed.symm))

theorem moved (H : SpherePairs p q C k τ) {i} (hi : i ≠ k) : τ i ≠ i := by
  intro e
  have h := H.opposite i hi
  rw [e] at h
  exact (mul_self_nonneg _).not_gt h

theorem sum_pairs [DecidableEq ι] (H : SpherePairs p q C k τ) {M : Type*} [AddCommMonoid M]
    (f : ι → M) : ∑ i, f i = f k + ∑ i with i ≠ k ∧ 0 < q i, (f i + f (τ i)) := by
  let P (i) := i ≠ k ∧ 0 < q i
  have split : ∑ i with ¬ P i, f i = f k + ∑ i with P i, f (τ i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, show ¬ P k by simp [P]⟩)]
    congr 1
    rw [← Finset.filter_ne', Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    apply Fintype.sum_equiv (H.inv.toPerm τ)
    intro i
    change (if ¬P i then if i ≠ k then f i else 0 else 0) =
      if P (τ i) then f (τ (τ i)) else 0
    by_cases hi : i = k
    · simp [hi, H.fixed, P]
    rcases mul_neg_iff.mp (H.opposite i hi) with ⟨a, b⟩ | ⟨a, b⟩
    · simp [P, hi, a, b.not_gt]
    simp [P, hi, a.not_gt, b, H.away hi, H.inv i]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ P f,
    split, add_left_comm]

theorem three [DecidableEq ι] (H : SpherePairs p q C k τ) (size : Fintype.card ι = 7) :
    (Finset.univ.filter fun i => i ≠ k ∧ 0 < q i).card = 3 := by
  have h := H.sum_pairs (fun _ => (1 : ℕ))
  simp [size] at h ⊢
  omega

variable [FiniteDimensional ℝ V]

/-- The three pair equations and the scalar balance recover all affine relations. -/
theorem complete (H : SpherePairs p q C k τ) (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤)
    (hq : ∀ i, q i ≠ 0) {w : ι → ℝ} (bal : ∑ i, w i = 0)
    (pair : ∀ i, i ≠ k → q i ^ 2 * w i + q (τ i) ^ 2 * w (τ i) = 0) :
    Relation p w := by
  classical
  let P := {i // i ≠ k ∧ 0 < q i}
  let f : LinearMap.ker (moments p) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun u i => u.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have unique (u v : ι → ℝ) (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
      (pu : ∀ i, i ≠ k → q i ^ 2 * u i + q (τ i) ^ 2 * u (τ i) = 0)
      (pv : ∀ i, i ≠ k → q i ^ 2 * v i + q (τ i) ^ 2 * v (τ i) = 0)
      (eq : ∀ i : P, u i = v i) : u = v := by
    have off (i) (hi : i ≠ k) : u i = v i := by
      rcases mul_neg_iff.mp (H.opposite i hi) with ⟨a, _⟩ | ⟨_, b⟩
      · exact eq ⟨i, hi, a⟩
      have h := eq ⟨τ i, H.away hi, b⟩
      change u (τ i) = v (τ i) at h
      apply mul_left_cancel₀ (pow_ne_zero 2 (hq i))
      linear_combination pu i hi - pv i hi - q (τ i) ^ 2 * h
    funext i
    by_cases hi : i = k
    · subst i
      have h : ∑ j ∈ Finset.univ.erase k, u j = ∑ j ∈ Finset.univ.erase k, v j :=
        Finset.sum_congr rfl fun j hj => off j (Finset.mem_erase.mp hj).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hu hv
      linarith
    exact off i hi
  have rank : Module.finrank ℝ (LinearMap.ker (moments p)) = Module.finrank ℝ (P → ℝ) := by
    rw [finrank_affine size dim span, Module.finrank_pi, Fintype.card_subtype, H.three size]
  have inj : Function.Injective f := by
    intro u v h
    have hu := mem_moments.mp u.property
    have hv := mem_moments.mp v.property
    exact Subtype.ext (unique _ _ hu.1 hv.1 (H.pair _ hu) (H.pair _ hv) (congrFun h))
  obtain ⟨u, eq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj
    (fun i => w i.val)
  have hu := mem_moments.mp u.property
  exact unique _ _ hu.1 bal (H.pair _ hu) pair (congrFun eq) ▸ hu

theorem chord (H : SpherePairs p q C k τ) (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤)
    (hq : ∀ i, q i ≠ 0) (i) (hi : i ≠ k) (t : ℝ) (ht : t = -q (τ i) / q i) :
    p (τ i) - p k = t ^ 2 • (p i - p k) ∧
    ∀ y, dist y (p (τ i)) ^ 2 - t ^ 2 * dist y (p i) ^ 2 =
      (1 - t ^ 2) * (dist y (p k) ^ 2 - (q k / C) ^ 2) := by
  classical
  let w (j : ι) := (if j = i then t ^ 2 else 0) - (if j = τ i then 1 else 0) +
    (if j = k then 1 - t ^ 2 else 0)
  have bal : ∑ j, w j = 0 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hi' := H.away hi
  have hn := H.moved hi
  have base : q i ^ 2 * w i + q (τ i) ^ 2 * w (τ i) = 0 := by
    simp only [w, if_true, if_neg hi, if_neg hi', if_neg hn, if_neg hn.symm,
      sub_zero, add_zero, zero_sub, ht, div_pow, neg_sq]
    field_simp [hq]
    ring
  have hw : Relation p w := H.complete size dim span hq bal (by
    intro j hj
    by_cases e : j = i
    · exact e ▸ base
    by_cases f : j = τ i
    · rw [f, H.inv i, add_comm]
      exact base
    have g : τ j ≠ i := fun h => f (by rw [← h, H.inv j])
    simp [w, hj, e, f, g, H.away hj, H.inv.injective.ne e])
  constructor
  · have hm := hw.2
    simp only [w, add_smul, sub_smul, ite_smul, zero_smul, one_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at hm
    rw [smul_sub]
    linear_combination (norm := module) -hm
  · intro y
    have h := H.center _ hw y
    simp only [w, add_mul, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, if_neg hi.symm,
      if_neg hi'.symm] at h
    linear_combination -h

theorem geometry (H : SpherePairs p q C k τ) (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i) (hi : i ≠ k) :
    p (τ i) = inversion (p k) (q k / C) (p i) ∧
    q (τ i) * dist (p i) (p k) = -q i * (q k / C) ∧
    ∀ y, q (τ i) * dist y (p i) = -q i * dist y (p (τ i)) ↔
      dist y (p k) = q k / C := by
  let t := -q (τ i) / q i
  have pos : 0 < t := by
    rcases mul_neg_iff.mp (H.opposite i hi) with ⟨u, v⟩ | ⟨u, v⟩
    · exact div_pos (neg_pos.mpr v) u
    exact div_pos_of_neg_of_neg (neg_neg_of_pos v) u
  obtain ⟨delta, eq⟩ := H.chord size dim span hq i hi t rfl
  have diff : 1 - t ^ 2 ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e, one_smul] at delta
    exact H.moved hi (hp (sub_left_injective delta))
  have rad : t * dist (p i) (p k) = q k / C := by
    apply (sq_eq_sq₀ (mul_nonneg pos.le dist_nonneg) H.positive.le).mp
    have h := eq (p k)
    rw [dist_self, dist_comm _ (p (τ i)), dist_comm _ (p i), dist_eq_norm,
      delta, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      ← dist_eq_norm] at h
    apply mul_left_cancel₀ diff
    linear_combination -h
  refine ⟨?_, ?_, fun y => ?_⟩
  · have e := inversion_vsub_center (p k) (q k / C) (p i)
    rw [vsub_eq_sub, vsub_eq_sub, ← rad, mul_div_cancel_right₀ _ (dist_ne_zero.mpr (hp.ne hi))] at e
    rw [rad] at e
    exact sub_left_injective (delta.trans e.symm)
  · rw [← rad]
    unfold t
    field_simp [hq]
  have he : q (τ i) * dist y (p i) = -q i * dist y (p (τ i)) ↔
      dist y (p (τ i)) = t * dist y (p i) := by
    unfold t
    field_simp [hq]
    constructor <;> intro h <;> linear_combination h
  rw [he, ← sq_eq_sq₀ dist_nonneg (mul_nonneg pos.le dist_nonneg), mul_pow,
    ← sub_eq_zero, eq, mul_eq_zero, or_iff_right diff, sub_eq_zero,
    sq_eq_sq₀ dist_nonneg H.positive.le]

end SpherePairs
end
end Max.Hypotheses.Electrostatics.Kelvin
