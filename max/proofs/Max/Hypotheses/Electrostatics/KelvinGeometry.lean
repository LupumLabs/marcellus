import Max.Hypotheses.Electrostatics.KelvinLift
import Mathlib.Geometry.Euclidean.Circumcenter

/-! # Small supports of relations with a Kelvin site

A relation on at most four extended sites either uses at most three
finite sites, or gives both an affine relation and a vanishing second
moment on four finite sites. In the latter case the circle through three
of them also contains the fourth, unless three are already collinear.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

open SevenSystem EuclideanGeometry

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {w : ι → ℝ}

private theorem dependent (h : Relation p w) (ne : w ≠ 0) {A : Finset ι}
    (sub : ∀ i, w i ≠ 0 → i ∈ A) : ¬AffineIndependent ℝ (fun i : A => p i) := by
  intro ind
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have sum : ∑ j ∈ A, w j = 0 := by
    rw [← h.1]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by_contra fun n => hj (sub j n)
  have moment : ∑ j ∈ A, w j • p j = 0 := by
    rw [← h.2]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [show w j = 0 from by_contra fun n => hj (sub j n), zero_smul]
  exact hi ((affineIndependent_iff.mp ind A.attach (fun j => w j)
    ((Finset.sum_attach A w).trans sum)
    ((Finset.sum_attach A (fun j => w j • p j)).trans moment))
    ⟨i, sub i hi⟩ (Finset.mem_attach ..))

private theorem triangle {A : Finset ι} (size : A.card = 3)
    (noLine : ¬Collinear ℝ (p '' (A : Set ι))) : ∃ c R, ∀ i ∈ A, dist c (p i) = R := by
  let e : Fin 3 ≃ A := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  have ind : AffineIndependent ℝ (fun i : A => p i) := by
    by_contra dep
    apply noLine
    rw [Set.image_eq_range, collinear_iff_finrank_le_one]
    exact (finrank_vectorSpan_le_iff_not_affineIndependent _ _
      (by simpa using size : Fintype.card A = 1 + 2)).mpr dep
  let tri : Affine.Simplex ℝ V 2 := ⟨_, ind.comp_embedding e.toEmbedding⟩
  refine ⟨tri.circumcenter, tri.circumradius, fun i hi => ?_⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
  have h : dist tri.circumcenter (p (e j)) = tri.circumradius :=
    tri.dist_circumcenter_eq_circumradius' j
  rwa [hj] at h

private theorem concyclic {A : Finset ι}
    (noLine : ∀ T ⊆ A, T.card = 3 → ¬Collinear ℝ (p '' (T : Set ι)))
    (h : Relation p w) (ne : w ≠ 0) (moment : ∀ x, ∑ i, w i * dist x (p i) ^ 2 = 0)
    (size : A.card = 4) (sub : ∀ i, w i ≠ 0 → i ∈ A) :
    Concyclic (p '' (A : Set ι)) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have card : (A.erase i).card = 3 := by rw [Finset.card_erase_of_mem (sub i hi), size]
  obtain ⟨c, R, sphere⟩ := triangle card (noLine _ (Finset.erase_subset ..) card)
  have gap : ∑ j, w j * (dist c (p j) ^ 2 - R ^ 2) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.1, zero_mul, sub_zero, moment]
  rw [Finset.sum_eq_single i] at gap
  · refine ⟨⟨c, R, ?_⟩, ?_⟩
    · rintro _ ⟨j, hj, rfl⟩
      rw [dist_comm]
      by_cases ji : j = i
      · subst j
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (A.erase i).card by omega)
        have pos : 0 ≤ R := (sphere k hk) ▸ dist_nonneg
        exact (sq_eq_sq₀ dist_nonneg pos).mp (sub_eq_zero.mp ((mul_eq_zero.mp gap).resolve_left hi))
      exact sphere j (Finset.mem_erase.mpr ⟨ji, hj⟩)
    rw [Set.image_eq_range, coplanar_iff_finrank_le_two]
    exact (finrank_vectorSpan_le_iff_not_affineIndependent _ _
      (by simpa using size : Fintype.card A = 2 + 2)).mpr (dependent h ne sub)
  · intro j _ ji
    by_cases hj : w j = 0
    · rw [hj, zero_mul]
    rw [sphere j (Finset.mem_erase.mpr ⟨ji, sub j hj⟩), sub_self, mul_zero]
  · simp

private theorem graph_real_support (size : Fintype.card ι = 7) {D : Finset ι} (large : 3 ≤ D.card)
    (noLine : ∀ A ⊆ D, A.card = 3 → ¬Collinear ℝ (p '' (A : Set ι)))
    (noCircle : ∀ A ⊆ D, A.card = 4 → ¬Concyclic (p '' (A : Set ι)))
    {u : Option ι → ℝ} (hu : u ∈ graph p) (ne : u ≠ 0)
    (support : ∀ i, u (some i) ≠ 0 → i ∈ D) :
    (Finset.univ.filter fun i => u i = 0).card ≤ 3 := by
  classical
  let w := u ∘ some
  have hw : Relation p w := mem_moments.mp hu.1
  have nw : w ≠ 0 := by
    intro hz
    apply ne
    funext i
    cases i with
    | some j => exact congrFun hz j
    | none =>
      have h := hu.2 0
      simp only [show ∀ j, u (some j) = 0 from fun j => congrFun hz j, zero_mul,
        Finset.sum_const_zero, add_zero] at h
      exact h
  let B := Finset.univ.filter fun i => w i ≠ 0
  have incl (i) (hi : w i ≠ 0) : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have subD : B ⊆ D := fun i hi => support i (Finset.mem_filter.mp hi).2
  have lower : 3 < B.card := by
    by_contra! small
    obtain ⟨A, sub, inside, card⟩ := Finset.exists_subsuperset_card_eq subD small large
    apply noLine A inside card
    rw [Set.image_eq_range, collinear_iff_finrank_le_one]
    exact (finrank_vectorSpan_le_iff_not_affineIndependent _ _
      (by simpa using card : Fintype.card A = 1 + 2)).mpr
        (dependent hw nw (fun i hi => sub (incl i hi)))
  have count := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => w i = 0)
  rw [Finset.card_univ, size] at count
  change _ + B.card = 7 at count
  have eq : (Finset.univ.filter fun i => u i = 0).card =
      (if u none = 0 then 1 else 0) + (Finset.univ.filter fun i => w i = 0).card := by
    rw [Finset.card_filter, Fintype.sum_option, Finset.card_filter]
    rfl
  rw [eq]
  split
  · next h =>
      have moment : ∀ x, ∑ i, w i * dist x (p i) ^ 2 = 0 :=
        fun x => by simpa only [w, Function.comp_apply, h, zero_add] using hu.2 x
      have miss : B.card ≠ 4 := fun e => noCircle B subD e
        (concyclic (fun _ sub => noLine _ (sub.trans subD)) hw nw moment e incl)
      omega
  · omega

/-- A short relation forces a collinear triple or concyclic quartet
among the allowed finite sites. -/
theorem graph_sparse_on (size : Fintype.card ι = 7) {D : Finset ι} (large : 3 ≤ D.card)
    (noLine : ∀ A ⊆ D, A.card = 3 → ¬Collinear ℝ (p '' (A : Set ι)))
    (noCircle : ∀ A ⊆ D, A.card = 4 → ¬Concyclic (p '' (A : Set ι)))
    {w : Option ι → ℂ} (hw : w ∈ complexify (graph p)) (ne : w ≠ 0)
    (support : ∀ i, w (some i) ≠ 0 → i ∈ D) : (zeros w).card ≤ 3 := by
  have part : (fun i => (w i).re) ≠ 0 ∨ (fun i => (w i).im) ≠ 0 := by
    by_contra! h
    exact ne (funext fun i => Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  rcases part with re | im
  · refine le_trans (Finset.card_le_card ?_) (graph_real_support size large noLine noCircle
      hw.1 re (fun i h => support i (fun e => h (by simp [e]))))
    exact Finset.monotone_filter_right _ fun i _ h => by simp [h]
  · refine le_trans (Finset.card_le_card ?_) (graph_real_support size large noLine noCircle
      hw.2 im (fun i h => support i (fun e => h (by simp [e]))))
    exact Finset.monotone_filter_right _ fun i _ h => by simp [h]

theorem graph_sparse (size : Fintype.card ι = 7)
    (noLine : ∀ A : Finset ι, A.card = 3 → ¬Collinear ℝ (p '' (A : Set ι)))
    (noCircle : ∀ A : Finset ι, A.card = 4 → ¬Concyclic (p '' (A : Set ι))) :
    Sparse (complexify (graph p)) := by
  intro w hw ne
  exact graph_sparse_on size (D := Finset.univ) (by rw [Finset.card_univ, size]; decide)
    (fun A _ => noLine A) (fun A _ => noCircle A) hw ne (fun i _ => Finset.mem_univ i)

end Max.Hypotheses.Electrostatics.Kelvin
