import Max.Hypotheses.Electrostatics.ChargedSection
import Max.Hypotheses.Electrostatics.TwoSample

/-! # A two-point criterion for eight spherical sites

If a site belongs to at most one charge-compatible plane section,
infinitude forces complementary sections of four. Two exceptional
points witness the split by two distinct distance scales. Conversely
those two samples suffice, even without the incidence restriction.
-/

namespace Max.Hypotheses.Electrostatics

open SevenSystem

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {c : V} {A : Finset ι} {S : Set V}

namespace ChargedSection

omit [InnerProductSpace ℝ V] in
/-- Freeze a finite family of finite-valued weight ratios on an
infinite subset, retaining the physical points. -/
theorem freeze (inf : S.Infinite) (A : Finset ι) (j : ι)
    (small : ∀ i ∈ A, ((fun x => weight p q x i / weight p q x j) '' S).Finite) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ i ∈ A, ∀ x ∈ T, ∀ y ∈ T,
      weight p q y i / weight p q y j = weight p q x i / weight p q x j := by
  let f (x : V) (i : A) := weight p q x i / weight p q x j
  have fin : (f '' S).Finite := by
    apply (Set.Finite.pi' fun i : A => small i i.property).subset
    rintro _ ⟨x, hx, rfl⟩ i
    exact ⟨x, hx, rfl⟩
  by_contra! none
  apply inf
  apply Set.Finite.of_finite_fibers f fin
  intro u _
  by_contra many
  obtain ⟨i, hi, x, hx, y, hy, ne⟩ := none _ (fun _ h => h.1) many
  exact ne (congrFun (hy.2.trans hx.2.symm) ⟨i, hi⟩)

variable [FiniteDimensional ℝ V]

/-- The separating section obtained while retaining the frozen linear
constraints avoids the entire block. At eight sites this forces the
complementary quartet. Other sections can intersect the block. -/
theorem complement [DecidableEq ι] (size : Fintype.card ι = 8) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ k, q k ≠ 0) (hc : Center p c)
    (hA : ChargedSection p q A) {j : ι}
    (ex : ∀ x ∈ S, Exceptional p q x)
    (fixed : ∀ i ∈ A, ∀ x ∈ S, ∀ y ∈ S,
      weight p q y i / weight p q y j = weight p q x i / weight p q x j)
    {i k : ι} (hk : k ∉ A)
    (vary : ((fun x => weight p q x i / weight p q x k) '' S).Infinite) :
    ChargedSection p q Aᶜ ∧ A.card = 4 ∧ i ∈ A := by
  obtain ⟨_, x, hx, rfl⟩ := vary.nonempty
  let r (l) := (weight p q x l / weight p q x j : ℝ)
  let L : Submodule ℂ (ι → ℂ) :=
    { carrier := {w | ∀ l ∈ A, w l = (r l : ℂ) * w j}
      zero_mem' := by simp
      add_mem' := fun hu hv l hl => by simp [hu l hl, hv l hl, mul_add]
      smul_mem' := fun z _ hu l hl => by simp [hu l hl, mul_left_comm] }
  have nz (y) (hy : y ∈ S) (l) : weight p q y l ≠ 0 :=
    div_ne_zero (hq _) (pow_ne_zero _ (dist_ne_zero.mpr ((ex y hy).1.1 l)))
  have sub (y) (hy : y ∈ S) : (fun l => (weight p q y l : ℂ)) ∈ L := by
    intro l hl
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal ((div_eq_iff (nz y hy j)).mp (fixed l hl x hx y hy))
  obtain ⟨B, hB, kb, ib, w, hw, supp⟩ := separate_on dim hp hq hc ex sub vary
  have out : j ∉ B := by
    intro jb
    have incl : A ⊆ B := by
      intro l hl
      apply (supp l).mp
      rw [hw l hl]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (nz x hx l) (nz x hx j)))
        ((supp j).mpr jb)
    have four := hA.four
    have eq := plane_eq dim hp hc (A := A) (by omega) hB.proper
      ((Set.image_mono (show (A : Set ι) ⊆ B from incl)).trans (subset_affineSpan ..))
    apply hk
    apply hA.closed
    rw [eq]
    exact subset_affineSpan _ _ (Set.mem_image_of_mem _ kb)
  have incl : B ⊆ Aᶜ := by
    intro l hl
    apply Finset.mem_compl.mpr
    intro la
    have z : w j = 0 := by_contra fun h => out ((supp j).mp h)
    exact (supp l).mpr hl (by rw [hw l la, z, mul_zero])
  have count := Finset.card_le_card incl
  have fa := hA.four
  have fb := hB.four
  rw [Finset.card_compl, size] at count
  have eq := Finset.eq_of_subset_of_card_le incl (by rw [Finset.card_compl, size]; omega)
  subst B
  exact ⟨hB, by omega, by simpa using ib⟩

end ChargedSection

/-- Two pole-free exceptional samples with a different distance scale
on each of two nonempty blocks. -/
def TwoScales (p : ι → V) (q : ι → ℝ) (A : Finset ι) : Prop :=
  A.Nonempty ∧ (∃ k, k ∉ A) ∧
  ∃ x y, Exceptional p q x ∧ Exceptional p q y ∧ ∃ a b : ℝ, a ≠ b ∧
    (∀ i ∈ A, dist y (p i) / dist x (p i) = a) ∧
    ∀ i ∉ A, dist y (p i) / dist x (p i) = b

theorem TwoScales.infinite (h : TwoScales p q A) (hc : Center p c) :
    {x | Exceptional p q x}.Infinite := by
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩, x, y, hx, hy, a, b, ne, left, right⟩ := h
  exact infinite_of_two_scales hc hx hy ne ⟨j, left j hj⟩ ⟨k, right k hk⟩
    fun i => (em (i ∈ A)).imp (left i) (right i)

theorem TwoScales.of_fixed_ratios (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    {j k : ι} (hj : j ∈ A) (hk : k ∉ A)
    (ex : ∀ x ∈ S, Exceptional p q x) (inf : S.Infinite)
    (left : ∀ i ∈ A, ∀ x ∈ S, ∀ y ∈ S,
      weight p q y i / weight p q y j = weight p q x i / weight p q x j)
    (right : ∀ i ∉ A, ∀ x ∈ S, ∀ y ∈ S,
      weight p q y i / weight p q y k = weight p q x i / weight p q x k) :
    TwoScales p q A := by
  obtain ⟨x, hx⟩ := inf.nonempty
  obtain ⟨y, hy, ne⟩ : ∃ y ∈ S, dist y (p j) / dist x (p j) ≠ dist y (p k) / dist x (p k) := by
    by_contra! same
    obtain ⟨i, vary⟩ := infinite_ratio hq span ex inf j
    apply vary
    apply (Set.finite_singleton (weight p q x i / weight p q x j)).subset
    rintro _ ⟨y, hy, rfl⟩
    by_cases h : i ∈ A
    · exact left i h x hx y hy
    have ratio := (distance_ratio hq (ex x hx) (ex y hy) (right i h x hx y hy)).trans
      (same y hy).symm
    have dx (l) := dist_ne_zero.mpr ((ex x hx).1.1 l)
    have dy (l) := dist_ne_zero.mpr ((ex y hy).1.1 l)
    simp only [Set.mem_singleton_iff, weight]
    have h := congrArg (fun z : ℝ => z ^ 3) ratio
    field_simp [dx, dy, hq] at h ⊢
    linear_combination -h
  exact ⟨⟨j, hj⟩, ⟨k, hk⟩, x, y, ex x hx, ex y hy, _, _, ne,
    fun i hi => distance_ratio hq (ex x hx) (ex y hy) (left i hi x hx y hy),
    fun i hi => distance_ratio hq (ex x hx) (ex y hy) (right i hi x hx y hy)⟩

/-- A site in at most one admissible plane section makes the two-sample
test complete. The necessary split consists of complementary quartets. -/
theorem eight_section_iff [FiniteDimensional ℝ V] [DecidableEq ι]
    (size : Fintype.card ι = 8) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ k, q k ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (hc : Center p c) (j : ι)
    (few : ∀ A B, ChargedSection p q A → ChargedSection p q B → j ∈ A → j ∈ B → A = B) :
    {x | Exceptional p q x}.Infinite ↔ ∃ A, j ∈ A ∧ A.card = 4 ∧
      ChargedSection p q A ∧ ChargedSection p q Aᶜ ∧ TwoScales p q A := by
  constructor
  · intro inf
    obtain ⟨k, vary⟩ := infinite_ratio hq span (fun _ h => h) inf j
    obtain ⟨A, hA, hj, hk⟩ := ChargedSection.separate dim hp hq hc vary
    have small (i) (hi : i ∈ A) :
        ((fun x => weight p q x i / weight p q x j) '' {x | Exceptional p q x}).Finite := by
      by_contra many
      obtain ⟨B, hB, jb, ib⟩ := ChargedSection.separate dim hp hq hc many
      exact ib (few A B hA hB hj jb ▸ hi)
    obtain ⟨S, sub, many, left⟩ := ChargedSection.freeze inf A j small
    have ex (x) (hx : x ∈ S) : Exceptional p q x := sub hx
    obtain ⟨i, vi⟩ := infinite_ratio hq span ex many k
    obtain ⟨hB, card, _⟩ := hA.complement size dim hp hq hc ex left hk vi
    have rest (l) (hl : l ∈ Aᶜ) : ((fun x => weight p q x l / weight p q x k) '' S).Finite := by
      by_contra v
      exact (Finset.mem_compl.mp hl) (hA.complement size dim hp hq hc ex left hk v).2.2
    obtain ⟨T, st, mt, right⟩ := ChargedSection.freeze many Aᶜ k rest
    exact ⟨A, hj, card, hA, hB, TwoScales.of_fixed_ratios hq span hj hk (fun x h => ex x (st h)) mt
      (fun l hl x hx y hy => left l hl x (st hx) y (st hy))
      (fun l hl => right l (Finset.mem_compl.mpr hl))⟩
  rintro ⟨_, _, _, _, _, samples⟩
  exact samples.infinite hc

end Max.Hypotheses.Electrostatics
