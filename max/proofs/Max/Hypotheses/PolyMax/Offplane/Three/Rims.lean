import Max.Hypotheses.PolyMax.Offplane.Three.Line.Card
import Max.Hypotheses.PolyMax.Offplane.Three.Phase

/-!
# A region with several frontier loops: the points sent to one point, counted twice

`Rims K F x γ'` collects the setting. K is an open set of the plane with compact closure; F
is continuous on the closure of K and agrees near each point of K with a homeomorphism. The
frontier of K is the union of a family of loops x i of period 2π, and the image loops
F ∘ x i have derivatives γ' i.

`Rims.card_le`: for finitely many loops, fix a vector n ≠ 0 and a point P. Suppose that
each frontier point that F sends into the line through P across n is isolated in the fibre
(the points of the closure of K sent into that line) or has the position along the line
injective near it on the fibre. Then twice the number of points of K sent to P, plus the
number of parameters of a period whose point is on the line and isolated in the fibre, plus
the number of those on the line where the image loop is along the line, is at most the
number of parameters of a period where the image loop is along the lines across n. Counts
are in ℕ∞.

`Rims.encard_le`: if moreover the image loops are along the lines across n at most 2k + 1
times in a period, then at most k points of K are sent to P.

Proof. On each loop the product of n with F, less that of P, has period 2π and derivative
the product of n with γ' i, so Rolle's theorem on the circle (`Phase.rolle`) bounds its
zeros plus its double zeros by the zeros of its derivative; sum over the loops. Let Y be
the frontier points on the line that are not isolated in the fibre. The position is
injective near them, so `Line.card_le` bounds the points of K sent to P by the points of Y
beyond P, and `Line.card_le'` by those short of P. Each is the point of a parameter of a
period on the line that is not isolated. Adding, twice the points sent to P plus the
isolated parameters is at most the parameters on the line.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Set Filter Topology Line
open scoped Real

set_option autoImplicit false

/-- A map F of an open planar set K with compact closure that agrees near each point of K
with a homeomorphism, whose frontier is the union of a family of loops x i of period 2π,
and whose images F ∘ x i have derivatives γ' i. -/
structure Rims {ι : Type*} (K : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ × ℝ) (x γ' : ι → ℝ → ℝ × ℝ) :
    Prop where
  /-- K is open. -/
  opn : IsOpen K
  /-- The closure of K is compact. -/
  compact : IsCompact (closure K)
  /-- F is continuous on the closure of K. -/
  cont : ContinuousOn F (closure K)
  /-- F agrees near each point of K with a homeomorphism. -/
  loc : ∀ z ∈ K, ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), z ∈ φ.source ∧ EqOn φ F φ.source
  /-- The frontier of K is the union of the ranges of the loops. -/
  rim : frontier K = ⋃ i, range (x i)
  /-- Each loop has period 2π. -/
  period : ∀ i ψ, x i (ψ + 2 * π) = x i ψ
  /-- The image of each loop has derivative γ' i. -/
  image : ∀ i ψ, HasDerivAt (fun ψ => F (x i ψ)) (γ' i ψ) ψ

namespace Rims

/-- A set of pairs (i, ψ) over finitely many indices has as many points as its slices
together. -/
private lemma encard_pairs {ι : Type*} [Fintype ι] (A : ι → Set ℝ) :
    {q : ι × ℝ | q.2 ∈ A q.1}.encard = ∑ i, (A i).encard := by
  classical
  have key : ∀ s : Finset ι,
      {q : ι × ℝ | q.1 ∈ s ∧ q.2 ∈ A q.1}.encard = ∑ i ∈ s, (A i).encard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have e : {q : ι × ℝ | q.1 ∈ insert a s ∧ q.2 ∈ A q.1} =
          Prod.mk a '' A a ∪ {q : ι × ℝ | q.1 ∈ s ∧ q.2 ∈ A q.1} := by
        ext ⟨i, ψ⟩
        simp only [Finset.mem_insert, mem_setOf_eq, mem_union, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl | h, hψ⟩
          · exact Or.inl ⟨ψ, hψ, rfl, rfl⟩
          · exact Or.inr ⟨h, hψ⟩
        · rintro (⟨t, ht, rfl, rfl⟩ | ⟨h, hψ⟩)
          · exact ⟨Or.inl rfl, ht⟩
          · exact ⟨Or.inr h, hψ⟩
      have d : Disjoint (Prod.mk a '' A a) {q : ι × ℝ | q.1 ∈ s ∧ q.2 ∈ A q.1} := by
        rw [disjoint_left]
        rintro _ ⟨t, -, rfl⟩ ⟨h, -⟩
        exact ha h
      rw [e, encard_union_eq d, (Prod.mk_right_injective a).encard_image, ih,
        Finset.sum_insert ha]
  simpa using key Finset.univ

/-- Rolle on one loop: the parameters of a period on the line through P across n plus those
on the line where the image loop is along the line number at most those where it is along
the lines across n. -/
private lemma rolle_loop {ι : Type*} {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {x γ' : ι → ℝ → ℝ × ℝ} (R : Rims K F x γ') (n P : ℝ × ℝ) (i : ι) :
    {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x i ψ)) = dot n P}.encard +
        {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x i ψ)) = dot n P ∧ dot n (γ' i ψ) = 0}.encard ≤
      {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (γ' i ψ) = 0}.encard := by
  have hd : ∀ ψ, HasDerivAt (fun ψ => dot n (F (x i ψ)) - dot n P) (dot n (γ' i ψ)) ψ := by
    intro ψ
    have h := (dotL n).hasFDerivAt.comp_hasDerivAt ψ (R.image i ψ)
    simp only [Function.comp_def, dotL_apply] at h
    exact h.sub_const _
  have per : ∀ ψ, (fun ψ => dot n (F (x i ψ)) - dot n P) (ψ + 2 * π) =
      (fun ψ => dot n (F (x i ψ)) - dot n P) ψ := fun ψ => by
    simp only [R.period]
  have h := Phase.rolle hd per 0
  simp only [zero_add, sub_eq_zero] at h
  exact h

/-- Rolle on all loops: the same count for the parameters of all loops. -/
private lemma rolle_all {ι : Type*} [Fintype ι] {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {x γ' : ι → ℝ → ℝ × ℝ} (R : Rims K F x γ') (n P : ℝ × ℝ) :
    {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P}.encard +
        {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P ∧
          dot n (γ' q.1 q.2) = 0}.encard ≤
      {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (γ' q.1 q.2) = 0}.encard := by
  have e₁ : {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P}.encard =
      ∑ i, {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x i ψ)) = dot n P}.encard :=
    encard_pairs fun i => {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x i ψ)) = dot n P}
  have e₂ : {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P ∧
      dot n (γ' q.1 q.2) = 0}.encard = ∑ i, {ψ | ψ ∈ Ico 0 (2 * π) ∧
        dot n (F (x i ψ)) = dot n P ∧ dot n (γ' i ψ) = 0}.encard :=
    encard_pairs fun i => {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (F (x i ψ)) = dot n P ∧
      dot n (γ' i ψ) = 0}
  have e₃ : {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (γ' q.1 q.2) = 0}.encard =
      ∑ i, {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (γ' i ψ) = 0}.encard :=
    encard_pairs fun i => {ψ | ψ ∈ Ico 0 (2 * π) ∧ dot n (γ' i ψ) = 0}
  rw [e₁, e₂, e₃, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => R.rolle_loop n P i

/-- Let F map K as in `Rims` with finitely many loops, let n ≠ 0, and let P be a point.
Suppose that each frontier point that F sends into the line through P across n is isolated
in the fibre or has the position along the line injective near it on the fibre. Then twice
the points of K sent to P, plus the parameters of a period whose frontier point is on the
line and isolated in the fibre, plus those on the line where the image loop is along the
line, number at most the parameters of a period where the image loop is along the lines
across n. -/
theorem card_le {ι : Type*} [Fintype ι] {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {x γ' : ι → ℝ → ℝ × ℝ} (R : Rims K F x γ') {n P : ℝ × ℝ} (hn : n ≠ 0)
    (good : ∀ z ∈ frontier K, dot n (F z) = dot n P →
      (∃ W ∈ 𝓝 z, W ∩ fibre K F n P ⊆ {z}) ∨
        ∃ W ∈ 𝓝[fibre K F n P] z, InjOn (fun z => dot (turn n) (F z)) W) :
    2 * {z | z ∈ K ∧ F z = P}.encard +
        {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P ∧
          ∃ W ∈ 𝓝 (x q.1 q.2), W ∩ fibre K F n P ⊆ {x q.1 q.2}}.encard +
        {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P ∧
          dot n (γ' q.1 q.2) = 0}.encard ≤
      {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (γ' q.1 q.2) = 0}.encard := by
  classical
  -- the frontier points on the line that are not isolated in the fibre
  set Y : Set (ℝ × ℝ) := {z | z ∈ frontier K ∧ dot n (F z) = dot n P ∧
    ¬∃ W ∈ 𝓝 z, W ∩ fibre K F n P ⊆ {z}}
  have injY : ∀ y ∈ Y, ∃ W ∈ 𝓝[fibre K F n P] y, InjOn (fun z => dot (turn n) (F z)) W :=
    fun y ⟨hy, on, ni⟩ => (good y hy on).resolve_left ni
  -- the parameters on the line, those isolated, those beyond P
  set Z := {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P} with hZ
  set I := {q : ι × ℝ | ∃ W ∈ 𝓝 (x q.1 q.2), W ∩ fibre K F n P ⊆ {x q.1 q.2}} with hI
  set B := {q : ι × ℝ | dot (turn n) P < dot (turn n) (F (x q.1 q.2))}
  have param : ∀ y ∈ Y, ∃ q ∈ Z \ I, x q.1 q.2 = y := by
    rintro y ⟨hy, on, ni⟩
    rw [R.rim, mem_iUnion] at hy
    obtain ⟨i, ψ₀, rfl⟩ := hy
    obtain ⟨ψ, ψI, eq⟩ := (show Function.Periodic (x i) (2 * π) from R.period i).exists_mem_Ico₀
      Real.two_pi_pos ψ₀
    refine ⟨(i, ψ), ⟨⟨ψI, ?_⟩, ?_⟩, eq.symm⟩
    · show dot n (F (x i ψ)) = dot n P
      rw [← eq]
      exact on
    · show ¬∃ W ∈ 𝓝 (x i ψ), W ∩ fibre K F n P ⊆ {x i ψ}
      rw [← eq]
      exact ni
  have far : {z | z ∈ K ∧ F z = P}.encard ≤ ((Z \ I) ∩ B).encard := by
    refine (Line.card_le R.opn R.compact R.cont R.loc hn injY ?_).trans ?_
    · intro z hz on _ zY
      by_contra h
      exact zY ⟨hz, on, h⟩
    · refine (encard_le_encard ?_).trans (encard_image_le (fun q : ι × ℝ => x q.1 q.2) _)
      rintro y ⟨yY, -, lt⟩
      obtain ⟨q, hq, rfl⟩ := param y yY
      exact ⟨q, ⟨hq, lt⟩, rfl⟩
  have near : {z | z ∈ K ∧ F z = P}.encard ≤ ((Z \ I) \ B).encard := by
    refine (Line.card_le' R.opn R.compact R.cont R.loc hn injY ?_).trans ?_
    · intro z hz on _ zY
      by_contra h
      exact zY ⟨hz, on, h⟩
    · refine (encard_le_encard ?_).trans (encard_image_le (fun q : ι × ℝ => x q.1 q.2) _)
      rintro y ⟨yY, -, lt⟩
      obtain ⟨q, hq, rfl⟩ := param y yY
      exact ⟨q, ⟨hq, fun h => lt_asymm lt h⟩, rfl⟩
  have iso : {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P ∧
      ∃ W ∈ 𝓝 (x q.1 q.2), W ∩ fibre K F n P ⊆ {x q.1 q.2}} = Z ∩ I := by
    ext q
    simp only [hZ, hI, mem_setOf_eq, mem_inter_iff, and_assoc]
  rw [iso, two_mul]
  calc _ ≤ ((Z \ I) \ B).encard + ((Z \ I) ∩ B).encard + (Z ∩ I).encard +
        {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P ∧
          dot n (γ' q.1 q.2) = 0}.encard := by gcongr
    _ = Z.encard + {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (F (x q.1 q.2)) = dot n P ∧
          dot n (γ' q.1 q.2) = 0}.encard := by
      rw [encard_sdiff_add_encard_inter, encard_sdiff_add_encard_inter]
    _ ≤ _ := R.rolle_all n P

/-- Let F map K as in `Rims` with finitely many loops, let n ≠ 0, let P be a point, and
suppose that each frontier point that F sends into the line through P across n is isolated
in the fibre or has the position along the line injective near it on the fibre. If the
image loops are along the lines across n at most 2k + 1 times in a period, then at most k
points of K are sent to P. -/
theorem encard_le {ι : Type*} [Fintype ι] {K : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ}
    {x γ' : ι → ℝ → ℝ × ℝ} (R : Rims K F x γ') {n P : ℝ × ℝ} (hn : n ≠ 0)
    (good : ∀ z ∈ frontier K, dot n (F z) = dot n P →
      (∃ W ∈ 𝓝 z, W ∩ fibre K F n P ⊆ {z}) ∨
        ∃ W ∈ 𝓝[fibre K F n P] z, InjOn (fun z => dot (turn n) (F z)) W)
    {k : ℕ} (few : {q : ι × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ dot n (γ' q.1 q.2) = 0}.encard ≤ 2 * k + 1) :
    {z | z ∈ K ∧ F z = P}.encard ≤ k := by
  have h : 2 * {z | z ∈ K ∧ F z = P}.encard ≤ 2 * k + 1 :=
    (le_self_add.trans le_self_add).trans ((R.card_le hn good).trans few)
  generalize {z | z ∈ K ∧ F z = P}.encard = a at h ⊢
  cases a with
  | top =>
    refine (ENat.coe_ne_top (2 * k + 1) ?_).elim
    push_cast
    exact top_le_iff.1 (by simpa using h)
  | coe m =>
    norm_cast at h ⊢
    omega

end Rims

end Max.Hypotheses.PolyMax.Offplane
