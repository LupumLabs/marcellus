import Max.Hypotheses.Electrostatics.KelvinProjection
import Max.Hypotheses.Electrostatics.SevenPhysical

/-! # The Kelvin site at infinity

Append a coordinate of charge and weight both equal to minus the potential
level. Its squared distance is one in this chart. The relation space is the
graph of the negative second moment over the original affine relations.
No choice of inversion center or physical point is needed to define it.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

open SevenSystem

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x : V} {C : ℝ}

/-- The new coordinate balances squared distances about every origin. -/
def graph (p : ι → V) : Submodule ℝ (Option ι → ℝ) where
  carrier := {w | w ∘ some ∈ LinearMap.ker (moments p) ∧
    ∀ x, w none + ∑ i, w (some i) * dist x (p i) ^ 2 = 0}
  zero_mem' := ⟨(LinearMap.ker (moments p)).zero_mem, by simp⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨(LinearMap.ker (moments p)).add_mem hu.1 hv.1, fun y => ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    linear_combination hu.2 y + hv.2 y
  smul_mem' := by
    intro r u hu
    refine ⟨(LinearMap.ker (moments p)).smul_mem r hu.1, fun y => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_add, hu.2 y, mul_zero]

private theorem moment_constant {w : ι → ℝ} (h : Relation p w) (y : V) :
    ∑ i, w i * dist y (p i) ^ 2 = ∑ i, w i * ‖p i‖ ^ 2 := by
  have eq (i : ι) : w i * dist y (p i) ^ 2 =
      w i * ‖y‖ ^ 2 - 2 * inner ℝ y (w i • p i) + w i * ‖p i‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
    ring
  simp only [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← inner_sum, h.1, h.2, inner_zero_right, zero_mul, mul_zero,
    sub_zero, zero_add]

/-- Forgetting the site at infinity is an isomorphism. -/
def graphEquiv (p : ι → V) : graph p ≃ₗ[ℝ] LinearMap.ker (moments p) where
  toFun w := ⟨w.val ∘ some, w.property.1⟩
  invFun w := ⟨fun i => i.elim (-(∑ j, w.val j * ‖p j‖ ^ 2)) w.val, w.property, by
    intro y
    simp only [Option.elim_some, Option.elim_none, moment_constant (mem_moments.mp w.property),
      neg_add_cancel]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    cases i with
    | some i => rfl
    | none =>
      have h := w.property.2 0
      simp only [dist_zero_left] at h
      exact (eq_neg_of_add_eq_zero_left h).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem graph_finrank [FiniteDimensional ℝ V] (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (span : affineSpan ℝ (Set.range p) = ⊤) :
    Module.finrank ℂ (complexify (graph p)) = 3 := by
  rw [finrank_complexify, (graphEquiv p).finrank_eq, finrank_affine size dim span]

def augmented (p : ι → V) (q : ι → ℝ) (C : ℝ) (x : V) (i : Option ι) : ℂ :=
  (i.elim (-C) (weight p q x) : ℝ)

theorem augmented_mem (hx : Exceptional p q x) (level : potential p q x = C) :
    augmented p q C x ∈ complexify (graph p) := by
  change (fun i => (augmented p q C x i).re) ∈ graph p ∧
    (fun i => (augmented p q C x i).im) ∈ graph p
  simp only [augmented, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨⟨mem_moments.mpr ((exceptional_iff ..).mp hx).2, fun y => ?_⟩, (graph p).zero_mem⟩
  simp only [Option.elim_some, Option.elim_none, neg_add_eq_zero]
  simpa only [mul_comm, dist_comm] using ((second_moment hx y).trans level).symm

private theorem gradient {w : Option ι → ℂ} (hw : w ∈ complexify (graph p)) (x : V) :
    w none + ∑ i, w (some i) * (dist x (p i) : ℂ) ^ 2 = 0 := by
  apply Complex.ext
  · simpa only [Complex.add_re, Complex.re_sum, Complex.mul_re, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] using hw.1.2 x
  · simpa only [Complex.add_im, Complex.im_sum, Complex.mul_im, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.zero_im] using hw.2.2 x

/-- A single choice of coefficients works over the entire level. -/
theorem graph_lift (hq : ∀ i, q i ≠ 0) (nz : C ≠ 0) :
    ∃ a, (∀ i, a i ≠ 0) ∧ ∀ x, Exceptional p q x → potential p q x = C →
      ∃ t, Solution (complexify (graph p)) a t ∧ cube t = augmented p q C x := by
  let charges (i : Option ι) : ℂ := (i.elim (-C) q : ℝ)
  have active (i) : charges i ≠ 0 := by
    cases i <;> simp [charges, nz, hq]
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (charges i) (by decide : 0 < 3)
  have nr (i) : r i ≠ 0 := fun h => active i (by rw [← hr, h]; simp)
  refine ⟨fun i => r i ^ 2, fun i => pow_ne_zero _ (nr i), ?_⟩
  intro x hx level
  let d (i : Option ι) : ℂ := (i.elim 1 (fun j => dist x (p j)) : ℝ)
  have nd (i) : d i ≠ 0 := by
    cases i with
    | none => simp [d]
    | some i => exact Complex.ofReal_ne_zero.mpr (dist_ne_zero.mpr (hx.1.1 i))
  let t (i) := r i / d i
  have eq : cube t = augmented p q C x := by
    funext i
    rw [cube, show t i = r i / d i from rfl, div_pow, hr]
    cases i <;> simp [charges, d, augmented, weight]
  refine ⟨t, ⟨fun i => div_ne_zero (nr i) (nd i), eq.symm ▸ augmented_mem hx level, ?_⟩, eq⟩
  intro w hw
  have term (i) : r i ^ 2 * w i / t i ^ 2 = w i * d i ^ 2 := by
    unfold t
    field_simp [nd, nr]
  simp only [term, Fintype.sum_option, d, Option.elim_none, Option.elim_some,
    Complex.ofReal_one, one_pow, mul_one]
  exact gradient hw x

theorem graph_many (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    {S : Set V} (inf : S.Infinite) (ex : ∀ x ∈ S, Exceptional p q x)
    {a : Option ι → ℂ}
    (sol : ∀ x ∈ S, ∃ t, Solution (complexify (graph p)) a t ∧ cube t = augmented p q C x) :
    Many (complexify (graph p)) (complexify (graph p)) a := by
  obtain ⟨_, j, _⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V span
  obtain ⟨i, hi⟩ := infinite_ratio hq span ex inf j
  refine ⟨some i, some j, (hi.image Complex.ofReal_injective.injOn).mono ?_⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨t, ht, eq⟩ := sol x hx
  exact ⟨t, ht, ht.mem, by rw [eq, Complex.ofReal_div]; rfl⟩

private theorem three (hp : Function.Injective p) {v : ι → ℝ}
    (h : Relation p v) (ne : v ≠ 0) :
    3 ≤ (Finset.univ.filter fun i => v i ≠ 0).card := by
  classical
  let A := Finset.univ.filter fun i => v i ≠ 0
  have nz (i) (hi : i ∈ A) := (Finset.mem_filter.mp hi).2
  have mass : ∑ i ∈ A, v i = 0 := (Finset.sum_filter_of_ne (fun _ _ h => h)).trans h.1
  have moment : ∑ i ∈ A, v i • p i = 0 := by
    refine (Finset.sum_filter_of_ne ?_).trans h.2
    rintro i _ hi eq
    exact hi (by rw [eq, zero_smul])
  change 3 ≤ A.card
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have pos := Finset.card_pos.mpr (show A.Nonempty from
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  by_contra! small
  rcases (show A.card = 1 ∨ A.card = 2 by omega) with one | two
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp one
    rw [hj, Finset.sum_singleton] at mass
    exact nz j (by simp [hj]) mass
  obtain ⟨j, k, jk, eq⟩ := Finset.card_eq_two.mp two
  rw [eq, Finset.sum_pair jk] at mass moment
  rw [eq_neg_of_add_eq_zero_left mass, neg_smul, neg_add_eq_zero] at moment
  exact jk (hp (smul_right_injective V (nz k (by simp [eq])) moment))

/-- A relation containing the site at infinity needs three finite sites.
Without it the zero second moment requires four. -/
theorem graph_support_four (hp : Function.Injective p) {w : Option ι → ℂ}
    (hw : w ∈ complexify (graph p)) (ne : w ≠ 0) :
    4 ≤ (Finset.univ.filter fun i => w i ≠ 0).card := by
  classical
  let A := Finset.univ.filter fun i => w (some i) ≠ 0
  let B := Finset.univ.filter fun i => w i ≠ 0
  have sub : A.image some ⊆ B := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  have nw : w ∘ some ≠ 0 := by
    intro h
    have none := gradient hw 0
    have eq (j) : w (some j) = 0 := congrFun h j
    simp only [eq, zero_mul, Finset.sum_const_zero, add_zero] at none
    exact ne (funext fun i => i.casesOn none eq)
  by_cases z : w none = 0
  · have mem : w ∘ some ∈ relations p := by
      refine ⟨⟨hw.1.1, fun x => ?_⟩, ⟨hw.2.1, fun x => ?_⟩⟩
      · simpa [z, Function.comp_def] using hw.1.2 x
      · simpa [z, Function.comp_def] using hw.2.2 x
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at le
    exact (support_four hp mem nw).trans le
  have count : 3 ≤ A.card := by
    have part : (fun i => (w (some i)).re) ≠ 0 ∨ (fun i => (w (some i)).im) ≠ 0 := by
      by_contra! h
      exact nw (funext fun i => Complex.ext (congrFun h.1 i) (congrFun h.2 i))
    rcases part with re | im
    · apply (three hp (mem_moments.mp hw.1.1) re).trans
      exact Finset.card_le_card (Finset.monotone_filter_right _ fun i _ h e => h (by simp [e]))
    apply (three hp (mem_moments.mp hw.2.1) im).trans
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun i _ h e => h (by simp [e]))
  have le := Finset.card_le_card (Finset.insert_subset (show none ∈ B by simp [B, z]) sub)
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
    (Option.some_injective _)] at le
  exact (Nat.succ_le_succ count).trans le

end
end Max.Hypotheses.Electrostatics.Kelvin
