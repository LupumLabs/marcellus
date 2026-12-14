import Max.Hypotheses.Electrostatics.CriticalValues
import Max.Hypotheses.Electrostatics.KelvinGeometry
import Max.Hypotheses.Electrostatics.SevenZero
import Max.Hypotheses.Electrostatics.WeightLine

/-! # A geometric obstruction for seven charges at arbitrary potential

A nonzero level fixes a nonzero coordinate at infinity. An independent
ratio then restricts the original weights to a real affine line. Such a
line has only finitely many physical realizations. Thus infinite variation
requires a short relation, hence three collinear or four concyclic sites.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem EuclideanGeometry

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {C : ℝ}

namespace Kelvin

/-- Intersect a complex plane of weights with a nonzero physical level. -/
theorem finite_augmented_plane (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (nz : C ≠ 0) {L : Submodule ℂ (Option ι → ℂ)} (dim : Module.finrank ℂ L ≤ 2) :
    Set.Finite {x | (∀ i, x ≠ p i) ∧ augmented p q C x ∈ L} := by
  let S := {x | (∀ i, x ≠ p i) ∧ augmented p q C x ∈ L}
  let f := augmented p q C
  suffices ¬S.Infinite from by simpa using this
  intro inf
  obtain ⟨x, hx⟩ := inf.nonempty
  let K := L ⊓ LinearMap.ker (LinearMap.proj none : (Option ι → ℂ) →ₗ[ℂ] ℂ)
  have lt : K < L := by
    refine lt_of_le_not_ge inf_le_left fun le => ?_
    have h : f x none = 0 := (le hx.2).2
    exact (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr nz)) h
  have diff (z) (hz : z ∈ S) : f z - f x ∈ K :=
    ⟨L.sub_mem hz.2 hx.2, show f z none - f x none = 0 from sub_self _⟩
  obtain ⟨y, hy, ne⟩ : ∃ y ∈ S, f y ≠ f x := by
    by_contra! same
    apply inf
    apply (finite_weight_line hq span (weight p q x) 0).subset
    intro y hy
    refine ⟨hy.1, 0, ?_⟩
    rw [zero_smul, add_zero]
    exact funext fun i => Complex.ofReal_injective (congrFun (same y hy) (some i))
  have eq : ℂ ∙ (f y - f x) = K := by
    apply Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem ..).mpr (diff y hy))
    rw [finrank_span_singleton (sub_ne_zero.mpr ne)]
    have bound := Submodule.finrank_lt_finrank_of_lt lt
    omega
  apply inf
  apply (finite_weight_line hq span (weight p q x) (weight p q y - weight p q x)).subset
  intro z hz
  have mem := diff z hz
  rw [← eq, Submodule.mem_span_singleton] at mem
  obtain ⟨t, ht⟩ := mem
  refine ⟨hz.1, t.re, ?_⟩
  funext i
  have he := congrArg Complex.re (congrFun ht (some i))
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, f, augmented, Option.elim_some,
    Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, mul_zero] at he
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  linarith

/-- A ratio independent on the graph has finite fibers on a nonzero level. -/
theorem finite_ratio_fiber (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (nz : C ≠ 0) (dim : Module.finrank ℂ (complexify (graph p)) = 3)
    {i j : Option ι} (ind : ∃ w ∈ complexify (graph p), w j = 0 ∧ w i ≠ 0) (r : ℂ) :
    {x | (Exceptional p q x ∧ potential p q x = C) ∧
      augmented p q C x i / augmented p q C x j = r}.Finite := by
  let W := complexify (graph p)
  obtain ⟨a, _, lift⟩ := graph_lift (p := p) hq nz
  obtain ⟨w, hw, wj, wi⟩ := ind
  let g : (Option ι → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i - r • LinearMap.proj j
  let L := W ⊓ LinearMap.ker g
  have lt : L < W := by
    refine lt_of_le_not_ge inf_le_left fun le => ?_
    have h := LinearMap.mem_ker.mp (show w ∈ LinearMap.ker g from (le hw).2)
    simp [g, wj, wi] at h
  have bound : Module.finrank ℂ L ≤ 2 := by
    have small := Submodule.finrank_lt_finrank_of_lt lt
    change Module.finrank ℂ W = 3 at dim
    omega
  apply (finite_augmented_plane hq span nz bound).subset
  rintro x ⟨hx, ratio⟩
  obtain ⟨t, ht, eq⟩ := lift x hx.1 hx.2
  refine ⟨hx.1.1.1, augmented_mem hx.1 hx.2, LinearMap.mem_ker.mpr ?_⟩
  have ne : augmented p q C x j ≠ 0 := by rw [← eq]; exact pow_ne_zero _ (ht.ne j)
  exact sub_eq_zero.mpr ((div_eq_iff ne).mp ratio)

/-- An unpaired coordinate must vanish on a short relation. -/
theorem short_at (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (nz : C ≠ 0) (dim : Module.finrank ℂ (complexify (graph p)) = 3)
    (inf : Set.Infinite {x | Exceptional p q x ∧ potential p q x = C}) {i : Option ι}
    (free : ∀ j, j ≠ i → ∃ w ∈ complexify (graph p), w j = 0 ∧ w i ≠ 0) :
    ∃ w ∈ complexify (graph p), w ≠ 0 ∧ w i = 0 ∧ 4 ≤ (zeros w).card := by
  let S := {x | Exceptional p q x ∧ potential p q x = C}
  obtain ⟨a, ha, lift⟩ := graph_lift (p := p) hq nz
  have sol (x) (hx : x ∈ S) := lift x hx.1 hx.2
  have hm := graph_many hq span inf (fun _ h => h.1) sol
  rcases contact_or_ratio dim ha hm sol inf free with short | ⟨j, hj, r, many⟩
  · exact short
  exact (many (finite_ratio_fiber hq span nz dim (free j hj) r)).elim

/-- If three coordinates are marked, some short relation vanishes at
one of them. Otherwise all three have partners. Two independent zero
conditions then force four coordinates to vanish together. -/
private theorem short_among (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (nz : C ≠ 0) (dim : Module.finrank ℂ (complexify (graph p)) = 3)
    (inf : Set.Infinite {x | Exceptional p q x ∧ potential p q x = C})
    (size : Fintype.card ι = 7) (A : Finset ι) (card : 3 ≤ A.card) :
    ∃ i ∈ A, ∃ w ∈ complexify (graph p), w ≠ 0 ∧ w (some i) = 0 ∧ 4 ≤ (zeros w).card := by
  classical
  let W := complexify (graph p)
  by_contra! small
  have paired (i) (hi : i ∈ A) :
      ∃ j ≠ some i, ∀ w ∈ W, w j = 0 → w (some i) = 0 := by
    by_contra! free
    obtain ⟨w, hw, ne, wi, large⟩ := short_at hq span nz dim inf free
    exact (small i hi w hw ne wi).not_ge large
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j, ji, pair⟩ := paired i hi
  obtain ⟨u, hu, out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({some i, j} : Finset (Option ι)).card < (A.image some).card by
      rw [Finset.card_pair ji.symm, Finset.card_image_of_injective _ (Option.some_injective _)]
      omega)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out
  have three : ({some i, j, some k} : Finset (Option ι)).card = 3 := by
    have miss : some i ∉ ({j, some k} : Finset (Option ι)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ji.symm, Ne.symm out.1⟩
    rw [Finset.card_insert_of_notMem miss, Finset.card_pair (Ne.symm out.2)]
  obtain ⟨l, lk, other⟩ := paired k hk
  obtain ⟨m, outside, kill⟩ : ∃ m ∉ ({some i, j, some k} : Finset (Option ι)),
      ∀ w ∈ W, w j = 0 → w m = 0 → w (some k) = 0 := by
    by_cases h : l ∈ ({some i, j, some k} : Finset (Option ι))
    · obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({some i, j, some k} : Finset (Option ι)).card < Finset.univ.card by
          rw [Finset.card_univ, Fintype.card_option, size, three]
          decide)
      refine ⟨m, hm, fun w hw wj _ => other w hw ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | h
      · exact pair w hw wj
      · exact wj
      exact (lk h).elim
    exact ⟨l, h, fun w hw _ => other w hw⟩
  obtain ⟨w, hw, ne, wj, wm⟩ := common_zero dim j m
  have wi := pair w hw wj
  have wk := kill w hw wj wm
  have sub : insert m ({some i, j, some k} : Finset (Option ι)) ⊆ zeros w := by
    exact Finset.insert_subset (mem_zeros.mpr wm) (Finset.insert_subset (mem_zeros.mpr wi)
      (Finset.insert_subset (mem_zeros.mpr wj) (Finset.singleton_subset_iff.mpr (mem_zeros.mpr wk))))
  have bound := (Finset.card_le_card sub).trans_lt (small i hi w hw ne wi)
  rw [Finset.card_insert_of_notMem outside, three] at bound
  contradiction

end Kelvin

/-- For any three marked sites, some collinear triple or concyclic quartet
omits at least one of them. In particular, a single such incidence cannot
suffice for infinitude. -/
theorem seven_incidence_avoiding [FiniteDimensional ℝ V] (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (inf : {x | Exceptional p q x}.Infinite)
    (A : Finset ι) (card : 3 ≤ A.card) :
    ∃ i ∈ A, (∃ T : Finset ι, i ∉ T ∧ T.card = 3 ∧ Collinear ℝ (p '' (T : Set ι))) ∨
      (∃ T : Finset ι, i ∉ T ∧ T.card = 4 ∧ Concyclic (p '' (T : Set ι))) := by
  classical
  obtain ⟨C, many⟩ := infinite_exceptional_level inf
  by_cases nz : C = 0
  · subst C
    exact (many (seven_zero_finite size dim hp hq span)).elim
  obtain ⟨i, hi, w, hw, nw, wi, large⟩ :=
    Kelvin.short_among hq span nz (Kelvin.graph_finrank size dim span) many size A card
  refine ⟨i, hi, ?_⟩
  by_contra! none
  let D := Finset.univ.erase i
  have sub (T : Finset ι) (h : T ⊆ D) : i ∉ T := fun e => Finset.notMem_erase i _ (h e)
  have enough : 3 ≤ D.card := by
    rw [show D = Finset.univ.erase i from rfl, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, size]
    decide
  have small := Kelvin.graph_sparse_on size enough
    (fun T ht => none.1 T (sub T ht)) (fun T ht => none.2 T (sub T ht)) hw nw
    (fun j hj => Finset.mem_erase.mpr ⟨fun e => hj (e.symm ▸ wi), Finset.mem_univ _⟩)
  omega

/-- Every infinite seven-site exceptional set forces a collinear triple
or a concyclic quartet among the sites themselves. -/
theorem seven_incidence [FiniteDimensional ℝ V] (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (inf : {x | Exceptional p q x}.Infinite) :
    (∃ A : Finset ι, A.card = 3 ∧ Collinear ℝ (p '' (A : Set ι))) ∨
    (∃ A : Finset ι, A.card = 4 ∧ Concyclic (p '' (A : Set ι))) := by
  obtain ⟨_, _, ⟨T, _, n, h⟩ | ⟨T, _, n, h⟩⟩ :=
    seven_incidence_avoiding size dim hp hq span inf Finset.univ (by rw [Finset.card_univ, size]; decide)
  · exact .inl ⟨T, n, h⟩
  exact .inr ⟨T, n, h⟩

end Max.Hypotheses.Electrostatics
