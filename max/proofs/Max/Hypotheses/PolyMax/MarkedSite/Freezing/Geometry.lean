import Max.Hypotheses.PolyMax.MarkedSite.Cone

/-! # Distance forms restricted to a line or a circle

Three distinct points determine every complex squared-distance form on
either locus. This also controls ratios whose denominators are vanishing.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Module EuclideanGeometry Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {A B : Finset ι}

/-- The two possible real sections at a complex boundary point. -/
def Round (p : ι → Space) (A : Finset ι) : Prop :=
  Collinear ℝ (p '' (A : Set ι)) ∨ Concyclic (p '' (A : Set ι))

theorem Round.subset (round : Round p A) (sub : B ⊆ A) : Round p B :=
  round.imp (fun h => h.subset (image_mono sub)) (fun h => h.subset (image_mono sub))

private theorem plane_of_three (hp : Function.Injective p) (large : 3 ≤ B.card)
    (sphere : Cospherical (p '' (B : Set ι))) :
    2 ≤ finrank ℝ (vectorSpan ℝ (p '' (B : Set ι))) := by
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp large
  have ai := sphere.affineIndependent_of_mem_of_ne (mem_image_of_mem p hi)
    (mem_image_of_mem p hj) (mem_image_of_mem p hk) (hp.ne ij) (hp.ne ik) (hp.ne jk)
  have tri : range ![p i,p j,p k] ⊆ p '' (B : Set ι) := by
    simp [insert_subset_iff,mem_image_of_mem p hi,mem_image_of_mem p hj,mem_image_of_mem p hk]
  have low := Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ tri))
  rwa [direction_affineSpan,direction_affineSpan,
    ai.finrank_vectorSpan (Fintype.card_fin 3)] at low

private theorem recover (sub : B ⊆ A) (large : 3 ≤ B.card)
    (rank : finrank ℝ (vectorSpan ℝ (p '' (A : Set ι))) ≤
      finrank ℝ (vectorSpan ℝ (p '' (B : Set ι))))
    (v : Space) (t : ℝ) (zero : ∀ i ∈ B, t - 2 * ⟪v,p i⟫ = 0) :
    ∀ i ∈ A, t - 2 * ⟪v,p i⟫ = 0 := by
  have span := affineSpan_mono ℝ (image_mono (f := p) (show (B : Set ι) ⊆ A from sub))
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have eq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le span) (by
      rw [direction_affineSpan,direction_affineSpan]
      exact le_antisymm (Submodule.finrank_mono (by
        simpa only [direction_affineSpan] using AffineSubspace.direction_le span)) rank))
    ((show (p '' (B : Set ι)).Nonempty from ⟨_,mem_image_of_mem _ hi⟩).affineSpan ℝ) span
  intro l hl
  have mem := subset_affineSpan ℝ _ (mem_image_of_mem p hl)
  rw [← eq] at mem
  refine affineSpan_induction (p := fun x => t - 2 * ⟪v,x⟫ = 0) mem ?_ ?_
  · rintro _ ⟨k,hk,rfl⟩
    exact zero _ hk
  · intro a x y z hx hy hz
    simp only [vsub_eq_sub,vadd_eq_add,inner_add_right,real_inner_smul_right,inner_sub_right]
    linear_combination a * hx - a * hy + hz

private theorem recover_quad (hp : Function.Injective p) (round : Round p A)
    (sub : B ⊆ A) (large : 3 ≤ B.card) (a t : ℝ) (v : Space)
    (zero : ∀ i ∈ B, a * ‖p i‖^2 + t - 2 * ⟪v,p i⟫ = 0) :
    ∀ i ∈ A, a * ‖p i‖^2 + t - 2 * ⟪v,p i⟫ = 0 := by
  rcases round with line|⟨sphere,plane⟩
  · have small := (line.subset (image_mono sub)).finrank_le_one
    have ha : a = 0 := by
      by_contra ne
      have big : 2 ≤ finrank ℝ (vectorSpan ℝ (p '' (B : Set ι))) := by
        apply plane_of_three hp large
        let c := a⁻¹ • v
        have rad (i) (hi : i ∈ B) : dist (p i) c ^ 2 = ‖c‖^2 - t/a := by
          rw [dist_comm,dist_eq_norm,norm_sub_sq_real,
            show ⟪c,p i⟫ = a⁻¹ * ⟪v,p i⟫ from real_inner_smul_left ..]
          field_simp
          linear_combination zero i hi
        obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
        refine ⟨c,dist (p i) c,?_⟩
        rintro _ ⟨j,hj,rfl⟩
        exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((rad _ hj).trans (rad _ hi).symm)
      omega
    obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
    have pos : 1 ≤ finrank ℝ (vectorSpan ℝ (p '' (B : Set ι))) := by
      by_contra small
      have ss := (vectorSpan_eq_bot_iff_subsingleton ℝ).mp
        (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega :
          finrank ℝ (vectorSpan ℝ (p '' (B : Set ι))) ≤ 0)))
      exact hp.ne ij (ss (mem_image_of_mem p hi) (mem_image_of_mem p hj))
    simp only [ha,zero_mul,zero_add] at zero ⊢
    exact recover sub large (line.finrank_le_one.trans pos) v t zero
  · have high := plane_of_three hp large (sphere.subset (image_mono sub))
    obtain ⟨c,R,hc⟩ := sphere
    have eq (i) (hi : i ∈ A) :
        a * ‖p i‖^2 + t - 2 * ⟪v,p i⟫ =
          t + a * (R^2 - ‖c‖^2) - 2 * ⟪v - a • c,p i⟫ := by
      have sq := congrArg (· ^ 2) (hc _ (mem_image_of_mem p hi))
      rw [dist_comm,dist_eq_norm,norm_sub_sq_real] at sq
      rw [inner_sub_left,real_inner_smul_left]
      linear_combination a * sq
    intro i hi
    rw [eq _ hi]
    exact recover sub large (plane.finrank_le_two.trans high) _ _
      (fun j hj => (eq j (sub hj)).symm.trans (zero j hj)) i hi
variable {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ Space)

/-- A complex distance form vanishing on three points of a section
vanishes throughout the section. -/
theorem Round.determine (round : Round p A) (hp : Function.Injective p)
    (sub : B ⊆ A) (large : 3 ≤ B.card) {r : Key κ → ℂ}
    (zero : ∀ i ∈ B, gap e r (p i) = 0) : ∀ i ∈ A, gap e r (p i) = 0 := by
  let v (f : ℂ → ℝ) := ∑ s, f (r (some (some s))) • e s
  intro i hi
  apply Complex.ext
  · have h (k) (hk : k ∈ B) :=
      congrArg Complex.re (zero k hk)
    simpa [gap,v,sum_inner,real_inner_smul_left,Complex.re_sum,-Complex.ofReal_pow]
      using recover_quad hp round sub large (r none).re (r (some none)).re (v Complex.re)
        (by simpa [gap,v,sum_inner,real_inner_smul_left,Complex.re_sum,-Complex.ofReal_pow] using h)
        i hi
  · have h (k) (hk : k ∈ B) :=
      congrArg Complex.im (zero k hk)
    simpa [gap,v,sum_inner,real_inner_smul_left,Complex.im_sum,-Complex.ofReal_pow]
      using recover_quad hp round sub large (r none).im (r (some none)).im (v Complex.im)
        (by simpa [gap,v,sum_inner,real_inner_smul_left,Complex.im_sum,-Complex.ofReal_pow] using h)
        i hi

private def traces (p : ι → Space) (B : Finset ι) :
    (Key κ → ℂ) →ₗ[ℂ] (B → ℂ) where
  toFun r i := gap e r (p i)
  map_add' r s := by
    funext i
    simp only [gap,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' a r := by funext i; exact gap_smul e r (p i) a

/-- One gap on a section cannot dominate three others without bound. -/
theorem Round.no_escape (round : Round p A) (hp : Function.Injective p)
    (sub : B ⊆ A) (large : 3 ≤ B.card) {i : ι} (hi : i ∈ A)
    {r : ℕ → Key κ → ℂ} (ne : ∀ n, gap e (r n) (p i) ≠ 0)
    (lim : ∀ j ∈ B, Tendsto (fun n => gap e (r n) (p j) / gap e (r n) (p i))
      atTop (𝓝 0)) : False := by
  classical
  have out : i ∉ B := by
    intro mem
    have h := lim _ mem
    simp only [div_self (ne _)] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  let C := insert i B
  let f (j : C) : ℂ := if j.val = i then 1 else 0
  let R := LinearMap.range (traces e p C)
  have hit : f ∈ R := by
    apply R.closed_of_finiteDimensional.mem_of_tendsto
      (f := fun n (j : C) => gap e (r n) (p j) / gap e (r n) (p i)) (x := f) (b := atTop)
    · rw [tendsto_pi_nhds]
      intro j
      by_cases eq : j.val = i
      · simp only [f,eq,if_true,div_self (ne _)]
        exact tendsto_const_nhds
      simp only [f,if_neg eq]
      exact lim _ ((Finset.mem_insert.mp j.property).resolve_left eq)
    · refine Eventually.of_forall fun n => ⟨(gap e (r n) (p i))⁻¹ • r n,?_⟩
      funext j
      exact (gap_smul e (r n) (p j) _).trans (inv_mul_eq_div _ _)
  obtain ⟨d,hd⟩ := hit
  have van : ∀ j ∈ B, gap e d (p j) = 0 := by
    intro j hj
    have eq : j ≠ i := fun h => out (h ▸ hj)
    exact (congrFun hd ⟨j,Finset.mem_insert_of_mem hj⟩).trans (if_neg eq)
  have one : gap e d (p i) = 1 :=
    (congrFun hd ⟨i,Finset.mem_insert_self ..⟩).trans (if_pos rfl)
  exact one_ne_zero (one.symm.trans (round.determine e hp sub large van i hi))

end
end Max.Hypotheses.PolyMax.MarkedSite
