import Max.Hypotheses.Electrostatics.EightSections
import Max.Hypotheses.Electrostatics.OrdinaryConsequences

/-! # Sparse plane incidences force lines and circles

Assume distinct spanning sites on a sphere in dimension three and
nonzero charges. If a site lies in a unique charge-compatible section,
two ratios with that denominator have finite image. Their joint fibers give a
finite cover by whole exceptional lines and circles, up to finitely
many points. Three sections cannot cover seven sites twice.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ} {c : V}

namespace ChargedSection

omit [FiniteDimensional ℝ V] in
private theorem ratio_sq (hq : ∀ i, q i ≠ 0) {x y : V}
    (hx : Exceptional p q x) (hy : Exceptional p q y) {i j : ι}
    (eq : weight p q y i / weight p q y j = weight p q x i / weight p q x j) :
    dist y (p i) ^ 2 = (dist x (p i) / dist x (p j)) ^ 2 * dist y (p j) ^ 2 := by
  have h := distance_ratio hq hx hy eq
  have dx (l) := dist_ne_zero.mpr (hx.1.1 l)
  rw [← mul_pow]
  congr 1
  field_simp [dx] at h ⊢
  exact h

/-- Two fixed ratios with a common denominator place an infinite
exceptional family on a whole exceptional line or circle. -/
theorem whole_of_fixed (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {S : Set V} (inf : S.Infinite) (ex : ∀ x ∈ S, Exceptional p q x)
    (fj : ∀ x ∈ S, ∀ y ∈ S, weight p q y j / weight p q y i = weight p q x j / weight p q x i)
    (fk : ∀ x ∈ S, ∀ y ∈ S, weight p q y k / weight p q y i = weight p q x k / weight p q x i) :
    ∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T) ∧ ∀ x ∈ T, Exceptional p q x := by
  obtain ⟨x, hx⟩ := inf.nonempty
  obtain ⟨T, sub, shape⟩ := triple_locus dim (hp.ne ij) (hp.ne ik) (hp.ne jk) inf
    (fun y hy => ratio_sq hq (ex x hx) (ex y hy) (fj x hx y hy))
    (fun y hy => ratio_sq hq (ex x hx) (ex y hy) (fk x hx y hy))
  have hits : {x | x ∈ T ∧ Exceptional p q x}.Infinite :=
    inf.mono fun _ h => ⟨sub h, ex _ h⟩
  exact ⟨T, sub, shape, shape.elim (fun l x h => (l.whole hp hq hits x h).1)
    (fun s => s.whole hp hq hits)⟩

private theorem cover_of_ratios (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (fj : ((fun x => weight p q x j / weight p q x i) '' {x | Exceptional p q x}).Finite)
    (fk : ((fun x => weight p q x k / weight p q x i) '' {x | Exceptional p q x}).Finite) :
    ∃ F : Set (Set V), F.Finite ∧ (∀ T ∈ F, (IsLine T ∨ IsCircle T) ∧
      ∀ x ∈ T, Exceptional p q x) ∧ ({x | Exceptional p q x} \ ⋃₀ F).Finite := by
  classical
  let E := {x | Exceptional p q x}
  let f (x : V) := (weight p q x j / weight p q x i, weight p q x k / weight p q x i)
  have fin : (f '' E).Finite := (fj.prod fk).subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩)
  let B (u : ℝ × ℝ) := E ∩ f ⁻¹' {u}
  let U := {u ∈ f '' E | (B u).Infinite}
  have each (u) (hu : u ∈ U) :
      ∃ T, B u ⊆ T ∧ (IsLine T ∨ IsCircle T) ∧ ∀ x ∈ T, Exceptional p q x := by
    have eq (x) (hx : x ∈ B u) : f x = u := hx.2
    exact whole_of_fixed dim hp hq ij ik jk hu.2 (fun _ h => h.1)
      (fun x hx y hy => congrArg Prod.fst ((eq y hy).trans (eq x hx).symm))
      (fun x hx y hy => congrArg Prod.snd ((eq y hy).trans (eq x hx).symm))
  choose! T sub shape whole using each
  refine ⟨T '' U, (fin.subset (show U ⊆ f '' E from fun _ h => h.1)).image _, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨shape u hu, whole u hu⟩
  apply Set.Finite.of_finite_fibers f (fin.subset (Set.image_mono Set.sdiff_subset))
  rintro u ⟨x, ⟨hx, out⟩, rfl⟩
  have small : (B (f x)).Finite := by
    by_contra inf
    have hu : f x ∈ U := ⟨⟨x, hx, rfl⟩, inf⟩
    exact out (Set.mem_sUnion.mpr ⟨_, Set.mem_image_of_mem T hu, sub _ hu ⟨hx, rfl⟩⟩)
  exact small.subset fun _ h => ⟨h.1.1, h.2⟩

/-- The residual finite set includes all nonexceptional field zeros.
No restriction on the number of sites is needed. -/
theorem cover (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p)
    (hq : ∀ k, q k ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤) (hc : Center p c) (i : ι)
    (few : ∀ A B, ChargedSection p q A → ChargedSection p q B → i ∈ A → i ∈ B → A = B) :
    ∃ F : Set (Set V), F.Finite ∧ (∀ T ∈ F, (IsLine T ∨ IsCircle T) ∧
      ∀ x ∈ T, Exceptional p q x) ∧ ({x | Equilibrium p q x} \ ⋃₀ F).Finite := by
  classical
  by_cases inf : {x | Equilibrium p q x}.Infinite
  swap
  · exact ⟨∅, Set.finite_empty, by simp, by simpa using inf⟩
  obtain ⟨l, vl⟩ := infinite_ratio hq span (fun _ h => h) ((Ordinary.infinite_all_iff hp hq).mp inf) i
  obtain ⟨A, hA, hi, _⟩ := separate dim hp hq hc vl
  have bound := hA.four
  obtain ⟨j, hj, k, hk, jk⟩ := Finset.one_lt_card.mp
    (show 1 < (A.erase i).card by rw [Finset.card_erase_of_mem hi]; omega)
  have small (a) (ha : a ∈ A.erase i) :
      ((fun x => weight p q x a / weight p q x i) '' {x | Exceptional p q x}).Finite := by
    by_contra v
    obtain ⟨B, hB, ib, ab⟩ := separate dim hp hq hc v
    rw [← few A B hA hB hi ib] at ab
    exact ab (Finset.mem_of_mem_erase ha)
  obtain ⟨F, fin, whole, rest⟩ := cover_of_ratios dim hp hq
    (Finset.mem_erase.mp hj).1.symm (Finset.mem_erase.mp hk).1.symm jk (small j hj) (small k hk)
  refine ⟨F, fin, whole, (rest.union (finite_nonexceptional hp hq)).subset ?_⟩
  rintro x ⟨hx, out⟩
  by_cases z : ∑ l, weight p q x l = 0
  · exact .inl ⟨⟨hx, z⟩, out⟩
  exact .inr ⟨hx, z⟩

/-- Two different full sections cannot contain the same triangle. -/
theorem intersection [DecidableEq ι] (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hc : Center p c) {A B : Finset ι}
    (hA : ChargedSection p q A) (hB : ChargedSection p q B) (ne : A ≠ B) :
    (A ∩ B).card ≤ 2 := by
  by_contra! many
  have sub (D : Finset ι) (h : A ∩ B ⊆ D) :
      p '' ((A ∩ B : Finset ι) : Set ι) ⊆ affineSpan ℝ (p '' (D : Set ι)) :=
    (Set.image_mono (show ((A ∩ B : Finset ι) : Set ι) ⊆ D from h)).trans (subset_affineSpan ..)
  have eq := (plane_eq dim hp hc many hA.proper (sub _ Finset.inter_subset_left)).symm.trans
    (plane_eq dim hp hc many hB.proper (sub _ Finset.inter_subset_right))
  apply ne
  ext i
  constructor
  · intro hi
    apply hB.closed
    rw [← eq]
    exact subset_affineSpan _ _ (Set.mem_image_of_mem p hi)
  intro hi
  apply hA.closed
  rw [eq]
  exact subset_affineSpan _ _ (Set.mem_image_of_mem p hi)

/-- Count all pairwise intersections. F need only be a list of possible
sections, so geometry alone can certify the bound. -/
theorem sparse [DecidableEq ι] (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hc : Center p c) (F : Finset (Finset ι))
    (incl : ∀ A, ChargedSection p q A → A ∈ F)
    (few : 2 * F.card.choose 2 < Fintype.card ι) :
    ∃ j, ∀ A B, ChargedSection p q A → ChargedSection p q B → j ∈ A → j ∈ B → A = B := by
  classical
  let G := F.filter (ChargedSection p q)
  let shared (P : Finset (Finset ι)) := Finset.univ.filter (fun i => ∀ A ∈ P, i ∈ A)
  have bound (P) (hP : P ∈ G.powersetCard 2) : (shared P).card ≤ 2 := by
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨A, B, ne, rfl⟩ := Finset.card_eq_two.mp card
    have a := (Finset.mem_filter.mp (sub (Finset.mem_insert_self ..))).2
    have b := (Finset.mem_filter.mp (sub (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self B)))).2
    apply le_trans _ (intersection dim hp hc a b ne)
    apply Finset.card_le_card
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_inter.mpr ⟨h A (by simp), h B (by simp)⟩
  have total : ((G.powersetCard 2).biUnion shared).card < Finset.univ.card (α := ι) := by
    apply lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound))
    rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (Nat.choose_le_choose 2 (Finset.card_filter_le _ _))) few
  obtain ⟨j, _, out⟩ := Finset.exists_mem_notMem_of_card_lt_card total
  refine ⟨j, fun A B a b ha hb => ?_⟩
  by_contra ne
  have mem (D) (h : ChargedSection p q D) : D ∈ G := Finset.mem_filter.mpr ⟨incl D h, h⟩
  apply out
  refine Finset.mem_biUnion.mpr ⟨{A, B}, Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset (mem A a) (Finset.singleton_subset_iff.mpr (mem B b)),
      Finset.card_pair ne⟩, ?_⟩
  simp [shared, ha, hb]

end ChargedSection
end Max.Hypotheses.Electrostatics
