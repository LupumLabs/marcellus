import Max.Arithmetic.DyadicStableLattice

/-!
# Recognizing filters by one index-two lattice

Keep all quadratic columns and take one forward difference on the linear
column. At positive common cost, this lattice contains every nonfilter
at that cost and contains no filter.
-/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial Submodule

set_option autoImplicit false

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module Binary E]
    {s : End Binary E} {a : E} {P R : Submodule Binary E}

private theorem sum_stable (hP : P ≤ P.comap s) (hR : R ≤ R.comap s) :
    P ⊔ R ≤ (P ⊔ R).comap s :=
  sup_le (hP.trans (comap_mono le_sup_left)) (hR.trans (comap_mono le_sup_right))

private theorem include_orbit (hP : P ≤ P.comap s) (ha : a ∈ P) : orbit s a ≤ P := by
  rw [orbit_le]
  intro j
  induction j with
  | zero => simpa using ha
  | succ j ih => rw [pow_succ', End.mul_apply]; exact hP ih

/-- A relation expressing the generator by higher differences can be
solved inside any invariant subspace. -/
private theorem descend (hP : P ≤ P.comap s) (ha : Dies s a)
    (hm : a ∈ P ⊔ orbit s (s a)) : a ∈ P := by
  obtain ⟨x, hx, y, hy, he⟩ := mem_sup.mp hm
  obtain ⟨j, hj⟩ := ha
  replace hj : (s ^ j) a ∈ P := by rw [hj]; exact P.zero_mem
  induction j with
  | zero => simpa using hj
  | succ j ih =>
    apply ih
    have hi : (s ^ j) (s a) ∈ P := by
      rw [← End.mul_apply, ← pow_succ]
      exact hj
    have hs : P.comap (s ^ j) ≤ (P.comap (s ^ j)).comap s := by
      intro z hz
      rw [mem_comap, mem_comap, ← End.mul_apply, ← pow_succ, pow_succ', End.mul_apply]
      exact hP hz
    rw [← he, map_add]
    exact P.add_mem (include_orbit hP hx (pow_mem _ _ _)) (include_orbit hs hi hy)

private theorem polynomial_orbit (x : E) :
    x ∈ orbit s a ↔ ∃ F : Binary[X], aeval s F a = x := by
  constructor
  · intro hx
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨X ^ j, by rw [map_pow, aeval_X]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨F, rfl⟩ := hx
      obtain ⟨G, rfl⟩ := hy
      exact ⟨F + G, by rw [map_add, LinearMap.add_apply]⟩
    | smul c x _ hx =>
      obtain ⟨F, rfl⟩ := hx
      exact ⟨C c * F, by rw [map_mul, aeval_C, End.mul_apply, algebraMap_end_apply]⟩
  rintro ⟨F, rfl⟩
  induction F using Polynomial.induction_on' with
  | add F G hf hg => rw [map_add, LinearMap.add_apply]; exact add_mem hf hg
  | monomial j c =>
    rw [aeval_monomial, End.mul_apply, algebraMap_end_apply]
    exact (orbit s a).smul_mem c (pow_mem _ _ _)

variable {n V : ℕ} {h : ℤ} {N : Submodule ℤ (Space n)}

def filterPlane (n : ℕ) (h : ℤ) :=
  orbit (delta n h) (beta n h) ⊔ orbit (delta n h) (delta n h (alpha n h))

def filterHyperplane (n : ℕ) (h : ℤ) := preimage n h (filterPlane n h)

private theorem plane_stable : filterPlane n h ≤ (filterPlane n h).comap (delta n h) :=
  sum_stable (orbit_stable _) (orbit_stable _)

private theorem plane_codim (hq : q n h < finrank Binary (Q n h)) :
    finrank Binary (Q n h ⧸ filterPlane n h) = 1 := by
  have hg : filterPlane n h ⊔ orbit (delta n h) (alpha n h) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← generated]
    exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
  have he (i : ℕ) := quotient_length_iff (k := i) hg ⟨_, kill_alpha n h⟩ plane_stable
  have h₁ : finrank Binary (Q n h ⧸ filterPlane n h) ≤ 1 := by
    rw [he, pow_one]
    exact (show orbit (delta n h) (delta n h (alpha n h)) ≤ filterPlane n h from le_sup_right)
      (self_mem _ _)
  have h₀ : ¬ finrank Binary (Q n h ⧸ filterPlane n h) ≤ 0 := by
    rw [he, pow_zero, End.one_apply]
    intro hm
    have ha := descend (orbit_stable _) ⟨_, kill_alpha n h⟩ hm
    have ht := generated n h
    rw [sup_of_le_right (include_orbit (orbit_stable _) ha)] at ht
    unfold q length at hq
    rw [ht, finrank_top] at hq
    omega
  omega

private theorem plane_test {P : Submodule Binary (Q n h)}
    (hq : q n h < finrank Binary (Q n h)) (hs : P ≤ P.comap (delta n h)) :
    ¬ P ≤ filterPlane n h ↔ ∃ F : Binary[X], channel n h F ≤ P := by
  let A := alpha n h
  let B := orbit (delta n h) (beta n h)
  let H := filterPlane n h
  constructor
  · intro hp
    have ht : P ⊔ H = ⊤ := by
      have hl := Submodule.finrank_mono (show H ≤ P ⊔ H from le_sup_right)
      have hu := (P ⊔ H).finrank_le
      have he : finrank Binary (Q n h ⧸ H) = 1 := plane_codim hq
      have hd := H.finrank_quotient_add_finrank
      have hn : finrank Binary H ≠ finrank Binary (P ⊔ H : Submodule Binary (Q n h)) :=
        fun e => hp (le_sup_left.trans (eq_of_le_of_finrank_eq le_sup_right e).ge)
      apply eq_of_le_of_finrank_eq le_top
      rw [finrank_top]
      omega
    have hm : A ∈ P ⊔ B := by
      apply descend (sum_stable hs (orbit_stable _)) ⟨_, kill_alpha n h⟩
      rw [sup_assoc]
      exact (show A ∈ P ⊔ H by rw [ht]; exact mem_top)
    obtain ⟨x, hx, y, hy, he⟩ := mem_sup.mp hm
    obtain ⟨F, hf⟩ := (polynomial_orbit _).mp (show -y ∈ B from B.neg_mem hy)
    refine ⟨F, include_orbit hs ?_⟩
    change A + _ ∈ P
    rwa [hf, ← he, add_assoc, add_neg_cancel, add_zero]
  rintro ⟨F, hf⟩ hp
  have hm : filtered n h F ∈ H := hp (hf (self_mem _ _))
  have hb : aeval (delta n h) F (beta n h) ∈ B := (polynomial_orbit _).mpr ⟨F, rfl⟩
  have ha : alpha n h ∈ H := by
    rw [filtered, H.add_mem_iff_left ((show B ≤ H from le_sup_left) hb)] at hm
    exact hm
  have ht : H = ⊤ := eq_top_iff.mpr ((generated n h).symm.le.trans
    (sup_le (include_orbit plane_stable ha) le_sup_left))
  have hd := H.finrank_quotient_add_finrank
  have he : finrank Binary (Q n h ⧸ H) = 1 := plane_codim hq
  rw [he, ht, finrank_top] at hd
  omega

theorem preimage_le_iff {P R : Submodule Binary (Q n h)} :
    preimage n h P ≤ preimage n h R ↔ P ≤ R := by
  constructor
  · intro hl y hy
    obtain ⟨v, rfl⟩ := (relations n h).mkQ_surjective y
    exact (mem_lattice_preimage _ _).mp (hl ((mem_lattice_preimage _ _).mpr hy))
  rintro hl _ ⟨v, hv, rfl⟩
  exact ⟨v, hl hv, rfl⟩

/-- For any intermediate lattice, a single containment test detects
whether it contains at least one filtered lattice. -/
theorem contains_filter_iff (hq : q n h < finrank Binary (Q n h)) (hN : Intermediate n h N) :
    (∃ F : Binary[X], filteredSpan n h F ≤ N) ↔ ¬ N ≤ filterHyperplane n h := by
  obtain ⟨P, rfl⟩ := hN.exists_preimage
  simp only [filteredSpan, filterHyperplane, preimage_le_iff]
  exact (plane_test hq ((intermediate_preimage _).mp hN)).symm

theorem filterHyperplane_cost (hn : 1 ≤ n) (hv : 3 ≤ V)
    (hq : q n (2 ^ V) < finrank Binary (Q n (2 ^ V))) :
    filterHyperplane n (2 ^ V) ∈ stableLattices n V 1 :=
  ⟨(intermediate_preimage _).mpr plane_stable,
    (atCost_preimage hn hv _).mpr (plane_codim hq)⟩

/-- At fixed cost, an inclusion of intermediate lattices is an equality. -/
theorem stable_antichain {k : ℕ} {M : Submodule ℤ (Space n)} (hn : 1 ≤ n) (hv : 3 ≤ V)
    (hM : M ∈ stableLattices n V k) (hN : N ∈ stableLattices n V k) (hl : M ≤ N) : M = N := by
  obtain ⟨P, rfl⟩ := hM.1.exists_preimage
  obtain ⟨R, rfl⟩ := hN.1.exists_preimage
  have h₁ := (atCost_preimage hn hv P).mp hM.2
  have h₂ := (atCost_preimage hn hv R).mp hN.2
  have := P.finrank_quotient_add_finrank
  have := R.finrank_quotient_add_finrank
  exact congrArg _ (eq_of_le_of_finrank_eq (preimage_le_iff.mp hl) (by omega))

/-- The extra stable lattices all lie on the same side of a single
index-two test. The common cost must be positive. -/
theorem filter_iff (hn : 1 ≤ n) (hv : 3 ≤ V) (ok : 4 ≤ V ∨ Even n)
    (hs : 0 < simplified n (2 ^ V)) (hN : N ∈ stableLattices n V (simplified n (2 ^ V))) :
    N ∈ Set.range (filteredSpan n (2 ^ V)) ↔ ¬ N ≤ filterHyperplane n (2 ^ V) := by
  have hq : q n (2 ^ V) < finrank Binary (Q n (2 ^ V)) := by
    have hp := simplified_add n (2 ^ V)
    have hl : q n (2 ^ V) ≤ p n (2 ^ V) := by
      rcases hv.eq_or_lt with rfl | ht
      · change q n 8 ≤ p n 8
        rw [(three_axes hn).1, (three_axes hn).2]
      exact ((deletion_iff _ _).mp (deletion_cost hn ht)).1
    omega
  rw [← contains_filter_iff hq hN.1]
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F, le_rfl⟩
  rintro ⟨F, hf⟩
  exact ⟨F, stable_antichain hn hv (filtered_subset hn hv ok ⟨F, rfl⟩) hN hf⟩


theorem preimage_sup (P R : Submodule Binary (Q n h)) :
    preimage n h (P ⊔ R) = preimage n h P ⊔ preimage n h R := by
  refine le_antisymm ?_ (sup_le (preimage_le_iff.mpr le_sup_left)
    (preimage_le_iff.mpr le_sup_right))
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨x, hx, y, hy, he⟩ := mem_sup.mp (show reduce n h v ∈ P ⊔ R from hv)
  obtain ⟨u, hu⟩ := (relations n h).mkQ_surjective x
  change reduce n h u = x at hu
  have hm : reduce n h (v - u) ∈ R := by
    rw [map_sub, hu, ← he, add_sub_cancel_left]
    exact hy
  exact mem_sup.mpr ⟨u.val, (mem_lattice_preimage P u).mpr (hu.symm ▸ hx),
    (v - u).val, (mem_lattice_preimage R _).mpr hm, by simp⟩

/-- Once a filter lies inside a stable space of cost k, flipping just
its kth tap produces a second filter that completes the space. -/
private theorem complete_channel {P : Submodule Binary (Q n h)} {F : Binary[X]} {k : ℕ}
    (hs : P ≤ P.comap (delta n h)) (hk : finrank Binary (Q n h ⧸ P) = k)
    (hf : channel n h F ≤ P) :
    P = channel n h F ⊔ channel n h (F + X ^ k) := by
  let B := orbit (delta n h) (beta n h)
  have hg : P ⊔ B = ⊤ := by
    apply eq_top_iff.mpr
    rw [← generated]
    refine sup_le (include_orbit (sum_stable hs (orbit_stable _)) ?_) le_sup_right
    have hb : aeval (delta n h) F (beta n h) ∈ B := (polynomial_orbit _).mpr ⟨F, rfl⟩
    exact mem_sup.mpr ⟨_, hf (self_mem _ _), _, B.neg_mem hb, by simp [filtered]⟩
  have hm : (delta n h ^ k) (beta n h) ∈ P :=
    (quotient_length_iff hg (dies_all _) hs).mp hk.le
  have sub : channel n h F ⊔ channel n h (F + X ^ k) ≤ P := by
    refine sup_le hf (include_orbit hs ?_)
    rw [filtered, map_add, map_pow, aeval_X, LinearMap.add_apply, ← add_assoc]
    exact P.add_mem (hf (self_mem _ _)) hm
  let f : Bool → Binary[X] := fun b => if b then F else F + X ^ k
  have hl : ¬ k + 1 ≤ finrank Binary (Q n h ⧸ ⨆ b, channel n h (f b)) := by
    rw [pool_cost f true]
    intro hh
    have := hh.2 false k (by omega)
    simp [f] at this
  rw [iSup_bool_eq] at hl
  change ¬ k + 1 ≤ finrank Binary (Q n h ⧸ (channel n h F ⊔ channel n h (F + X ^ k))) at hl
  apply (eq_of_le_of_finrank_eq sub _).symm
  have := Submodule.finrank_mono sub
  have := P.finrank_quotient_add_finrank
  have := (channel n h F ⊔ channel n h (F + X ^ k)).finrank_quotient_add_finrank
  omega

/-- Every stable lattice outside the hyperplane is a pool of at most
two filters. Any filter it contains may serve as the first one. -/
theorem two_filters {k : ℕ} {F : Binary[X]} (hn : 1 ≤ n) (hv : 3 ≤ V)
    (hN : N ∈ stableLattices n V k) (hf : filteredSpan n (2 ^ V) F ≤ N) :
    N = filteredSpan n (2 ^ V) F ⊔ filteredSpan n (2 ^ V) (F + X ^ k) := by
  obtain ⟨P, rfl⟩ := hN.1.exists_preimage
  have he := complete_channel ((intermediate_preimage _).mp hN.1)
    ((atCost_preimage hn hv _).mp hN.2) (preimage_le_iff.mp hf)
  rw [he, preimage_sup]
  rfl

theorem two_filters_iff {k : ℕ} (hn : 1 ≤ n) (hv : 3 ≤ V)
    (hq : q n (2 ^ V) < finrank Binary (Q n (2 ^ V))) (hN : N ∈ stableLattices n V k) :
    ¬ N ≤ filterHyperplane n (2 ^ V) ↔
      ∃ F : Binary[X], N = filteredSpan n (2 ^ V) F ⊔ filteredSpan n (2 ^ V) (F + X ^ k) := by
  rw [← contains_filter_iff hq hN.1]
  constructor
  · rintro ⟨F, hf⟩
    exact ⟨F, two_filters hn hv hN hf⟩
  rintro ⟨F, rfl⟩
  exact ⟨F, le_sup_left⟩

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
