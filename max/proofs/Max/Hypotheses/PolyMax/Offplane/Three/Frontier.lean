import Max.Hypotheses.PolyMax.Lone.Dual.Piece
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Rigidity from the frontier of the convex region

Rigidity (`Dual.Rigid`) compares two points of the region K where the
potential of the normalised charges c is convex. Fix y in K and let x
move: the function x ↦ U_{c x}(y) is 1 at x = y. If y is its only local
minimum in K and it is at least 1 on the frontier of K, it is greater
than 1 on the rest of K (`Frontier.pos`, `Frontier.pos_of_fderiv`). So
rigidity follows from the inequality on the frontier
(`Frontier.rigid`), and so does rigidity for the charges of a set and
the points of a set, when K covers their minima only
(`Frontier.rigid_on`).

The absence of other local minima rests on two facts, proved here in
abstract form. Let q and u map a space of dimension n to one of
dimension n + 1, with ⟪q x, u x⟫ = 1 and q x orthogonal to the range of
the derivative of u at x, as for normalised charges and inverse
distances. Where the form ⟪q x, u'' a b⟫ is nondegenerate, a local
minimum of x ↦ ⟪q x, w⟫ forces w to be a multiple of u x
(`Frontier.critical_of_min`, from `Frontier.critical` and
`Frontier.mem_span`). And points z and y with positive power, in the
sense of barycentric weights, whose distances to the sites are
proportional are equal (`Frontier.eq_of_proportional`), by the
identity of Leibniz (`Frontier.leibniz`).

`Triangle.rigid` applies these to the charges of a triangle. The library
proves the inequality on the frontier for no triangle.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Frontier

open Electrostatics Electrostatics.Kelvin Challenge Lone Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A function on the closure of an open set K with compact closure, zero at y in K, with no
other local minimum in K and nonnegative on the frontier, is positive on the rest of K. -/
theorem pos {X : Type*} [TopologicalSpace X] {K : Set X} {g : X → ℝ} {y z : X}
    (hK : IsOpen K) (cpt : IsCompact (closure K)) (cont : ContinuousOn g (closure K))
    (hy : y ∈ K) (zero : g y = 0) (crit : ∀ x ∈ K, IsLocalMin g x → x = y)
    (edge : ∀ x ∈ frontier K, 0 ≤ g x) (hz : z ∈ K) (ne : z ≠ y) : 0 < g z := by
  obtain ⟨m,hm,least⟩ := cpt.exists_isMinOn ⟨y,subset_closure hy⟩ cont
  have low : 0 ≤ g m := by
    by_cases mK : m ∈ K
    · have loc : IsLocalMin g m :=
        Filter.mem_of_superset (hK.mem_nhds mK) fun x hx =>
          isMinOn_iff.mp least x (subset_closure hx)
      rw [crit m mK loc,zero]
    · exact edge m ⟨hm,by rwa [hK.interior_eq]⟩
  by_contra h
  have loc : IsLocalMin g z :=
    Filter.mem_of_superset (hK.mem_nhds hz) fun x hx =>
      (not_lt.mp h).trans (low.trans (isMinOn_iff.mp least x (subset_closure hx)))
  exact ne (crit z hz loc)

/-- The same when y is the only point of K at which the derivative vanishes. -/
theorem pos_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {y z : E}
    (hK : IsOpen K) (cpt : IsCompact (closure K)) (cont : ContinuousOn g (closure K))
    (hy : y ∈ K) (zero : g y = 0) (diff : ∀ x ∈ K, HasFDerivAt g (g' x) x)
    (crit : ∀ x ∈ K, g' x = 0 → x = y) (edge : ∀ x ∈ frontier K, 0 ≤ g x)
    (hz : z ∈ K) (ne : z ≠ y) : 0 < g z :=
  pos hK cpt cont hy zero
    (fun x hx loc => crit x hx (IsLocalMin.hasFDerivAt_eq_zero loc (diff x hx))) edge hz ne

variable {κ : Type*} [Fintype κ]

/-- Scaling the charges scales the potential. -/
theorem potential_smul (s : κ → Space) (k : ℝ) (t : κ → ℝ) (y : Space) :
    Kelvin.potential s (k • t) y = k * Kelvin.potential s t y := by
  simp [Kelvin.potential,Finset.mul_sum,mul_div_assoc]

/-- Let e place a space X in space, K be open in X with compact closure, and c x be charges
with potential 1 at e x. Suppose every equilibrium in L of positive charges of V at which the
second derivative of the potential is positive on the nonzero directions of S is e x for
some x in K, with charges a positive multiple of c x. If, for each y in K, the function
x ↦ U_{c x}(e y) is continuous on the closure of K, has no local minimum in K other than y,
and is at least 1 on the frontier of K, then the sites are rigid on S for the charges of V
and the points of L. -/
theorem rigid_on {X : Type*} [TopologicalSpace X] {s : κ → Space} {S : Submodule ℝ Space}
    {V : Set (κ → ℝ)} {L : Set Space} {e : X → Space} {K : Set X} {c : X → κ → ℝ}
    (hK : IsOpen K) (cpt : IsCompact (closure K))
    (cover : ∀ (t : κ → ℝ) (z : Space), t ∈ V → z ∈ L → (∀ i, 0 < t i) → Equilibrium s t z →
      (∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]) →
      ∃ x ∈ K, e x = z ∧ ∃ k : ℝ, 0 < k ∧ t = k • c x)
    (unit : ∀ x ∈ K, Kelvin.potential s (c x) (e x) = 1)
    (cont : ∀ y ∈ K, ContinuousOn (fun x => Kelvin.potential s (c x) (e y)) (closure K))
    (crit : ∀ y ∈ K, ∀ x ∈ K,
      IsLocalMin (fun x => Kelvin.potential s (c x) (e y)) x → x = y)
    (edge : ∀ y ∈ K, ∀ x ∈ frontier K, 1 ≤ Kelvin.potential s (c x) (e y)) :
    Dual.RigidOn s S V L := by
  intro t t' z y mt mt' mz my pt pt' ez ey hz hy ne
  obtain ⟨x,hx,rfl,k,kpos,rfl⟩ := cover t z mt mz pt ez hz
  obtain ⟨x',hx',rfl,-⟩ := cover t' y mt' my pt' ey hy
  have ne' : x ≠ x' := fun h => ne (congrArg e h)
  have lt : 0 < Kelvin.potential s (c x) (e x') - 1 :=
    pos (g := fun x => Kelvin.potential s (c x) (e x') - 1) hK cpt
      ((cont x' hx').sub continuousOn_const) hx' (sub_eq_zero.mpr (unit x' hx'))
      (fun w hw loc => crit x' hx' w hw (by
        have h := loc.add (isLocalMin_const (b := (1 : ℝ)))
        simpa using h))
      (fun w hw => sub_nonneg.mpr (edge x' hx' w hw)) hx ne'
  rw [potential_smul,potential_smul,unit x hx]
  nlinarith

/-- The same for all positive charges and all points: if K covers every equilibrium of
positive charges at which the second derivative of the potential is positive on the nonzero
directions of S, the sites are rigid on S. -/
theorem rigid {X : Type*} [TopologicalSpace X] {s : κ → Space} {S : Submodule ℝ Space}
    {e : X → Space} {K : Set X} {c : X → κ → ℝ} (hK : IsOpen K) (cpt : IsCompact (closure K))
    (cover : ∀ (t : κ → ℝ) (z : Space), (∀ i, 0 < t i) → Equilibrium s t z →
      (∀ a ∈ S, a ≠ 0 → 0 < iteratedFDeriv ℝ 2 (Kelvin.potential s t) z ![a, a]) →
      ∃ x ∈ K, e x = z ∧ ∃ k : ℝ, 0 < k ∧ t = k • c x)
    (unit : ∀ x ∈ K, Kelvin.potential s (c x) (e x) = 1)
    (cont : ∀ y ∈ K, ContinuousOn (fun x => Kelvin.potential s (c x) (e y)) (closure K))
    (crit : ∀ y ∈ K, ∀ x ∈ K,
      IsLocalMin (fun x => Kelvin.potential s (c x) (e y)) x → x = y)
    (edge : ∀ y ∈ K, ∀ x ∈ frontier K, 1 ≤ Kelvin.potential s (c x) (e y)) :
    Dual.Rigid s S :=
  Dual.rigidOn_univ.mp (rigid_on hK cpt (fun t z _ _ => cover t z) unit cont crit edge)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A vector orthogonal to the range of an injective linear map into a space of one more
dimension is a multiple of any nonzero vector orthogonal to that range. -/
theorem mem_span {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ V] {A : E →ₗ[ℝ] V} (inj : Function.Injective A)
    (dim : finrank ℝ V = finrank ℝ E + 1) {u w : V} (u0 : u ≠ 0)
    (hu : ∀ a, ⟪A a, u⟫ = 0) (hw : ∀ a, ⟪A a, w⟫ = 0) : ∃ k : ℝ, w = k • u := by
  haveI : Fact (finrank ℝ V = finrank ℝ E + 1) := ⟨dim⟩
  have le : LinearMap.range A ≤ (ℝ ∙ u)ᗮ := by
    rintro _ ⟨a,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hu a)
  have eq : LinearMap.range A = (ℝ ∙ u)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq le
      ((LinearMap.finrank_range_of_inj inj).trans
        (Submodule.finrank_orthogonal_span_singleton u0).symm)
  have mem : w ∈ (ℝ ∙ u)ᗮᗮ := by
    rw [← eq]
    intro b hb
    obtain ⟨a,rfl⟩ := hb
    exact hw a
  rw [Submodule.orthogonal_orthogonal] at mem
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp mem
  exact ⟨k,rfl⟩

section Critical

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] {q u : E → V} {Q : E →L[ℝ] V} {U : E → E →L[ℝ] V}
  {U2 : E →L[ℝ] E →L[ℝ] V} {z : E} {w : V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Let ⟪q x, u x⟫ = 1 and ⟪q x, u' x a⟫ = 0 for all a, near z, with u' the derivative of u.
The derivative of q at z along a is orthogonal to u z, and its inner product with u' z b is
minus ⟪q z, u'' a b⟫. -/
theorem pairings (hq : HasFDerivAt q Q z) (hu : ∀ᶠ x in 𝓝 z, HasFDerivAt u (U x) x)
    (hU : HasFDerivAt U U2 z) (one : ∀ᶠ x in 𝓝 z, ⟪q x, u x⟫ = 1)
    (flat : ∀ᶠ x in 𝓝 z, ∀ a, ⟪q x, U x a⟫ = 0) (a : E) :
    ⟪Q a, u z⟫ = 0 ∧ ∀ b, ⟪Q a, U z b⟫ = -⟪q z, U2 a b⟫ := by
  have huz : HasFDerivAt u (U z) z := hu.self_of_nhds
  refine ⟨?_,fun b => ?_⟩
  · have h := (hq.inner ℝ huz).unique
      ((hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq one)
    have ha := congrArg (fun f : E →L[ℝ] ℝ => f a) h
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply,zero_apply] at ha
    linarith [flat.self_of_nhds a]
  · have hb : HasFDerivAt (fun x => U x b) (U2.flip b) z := by
      simpa using hU.clm_apply (hasFDerivAt_const b z)
    have h := (hq.inner ℝ hb).unique
      ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq (flat.mono fun x hx => hx b))
    have ha := congrArg (fun f : E →L[ℝ] ℝ => f a) h
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply,zero_apply,ContinuousLinearMap.flip_apply] at ha
    linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Let ⟪q x, u x⟫ = 1 and ⟪q x, u' x a⟫ = 0 for all a, near z, with u' the derivative of u,
and let the form ⟪q z, u'' a b⟫ be nondegenerate. If the derivative of q at z along a is a
multiple of q z, then a = 0. -/
theorem radial (hq : HasFDerivAt q Q z) (hu : ∀ᶠ x in 𝓝 z, HasFDerivAt u (U x) x)
    (hU : HasFDerivAt U U2 z) (one : ∀ᶠ x in 𝓝 z, ⟪q x, u x⟫ = 1)
    (flat : ∀ᶠ x in 𝓝 z, ∀ a, ⟪q x, U x a⟫ = 0)
    (regular : ∀ a, (∀ b, ⟪q z, U2 a b⟫ = 0) → a = 0) {a : E} {μ : ℝ}
    (h : Q a = μ • q z) : a = 0 := by
  obtain ⟨first,second⟩ := pairings hq hu hU one flat a
  have μ0 : μ = 0 := by
    rw [h,inner_smul_left,one.self_of_nhds] at first
    simpa using first
  rw [μ0,zero_smul] at h
  refine regular a fun b => ?_
  have e := second b
  rw [h,inner_zero_left] at e
  linarith

/-- Let ⟪q x, u x⟫ = 1 and ⟪q x, u' x a⟫ = 0 for all a, near z, with u' the derivative of u,
and let the form ⟪q z, u'' a b⟫ be nondegenerate, the space of values having one more
dimension than the domain. A vector orthogonal to the range of the derivative of q at z is a
multiple of u z. -/
theorem critical (dim : finrank ℝ V = finrank ℝ E + 1) (hq : HasFDerivAt q Q z)
    (hu : ∀ᶠ x in 𝓝 z, HasFDerivAt u (U x) x) (hU : HasFDerivAt U U2 z)
    (one : ∀ᶠ x in 𝓝 z, ⟪q x, u x⟫ = 1) (flat : ∀ᶠ x in 𝓝 z, ∀ a, ⟪q x, U x a⟫ = 0)
    (regular : ∀ a, (∀ b, ⟪q z, U2 a b⟫ = 0) → a = 0) (hw : ∀ a, ⟪Q a, w⟫ = 0) :
    ∃ k : ℝ, w = k • u z := by
  have first (a : E) : ⟪Q a, u z⟫ = 0 := (pairings hq hu hU one flat a).1
  have inj : Function.Injective (Q : E →ₗ[ℝ] V) :=
    (injective_iff_map_eq_zero _).mpr fun a ha =>
      radial hq hu hU one flat regular (μ := 0) (by rw [zero_smul]; exact ha)
  have u0 : u z ≠ 0 := by
    intro h
    have h1 := one.self_of_nhds
    rw [h,inner_zero_right] at h1
    exact zero_ne_one h1
  exact mem_span inj dim u0 first hw

/-- Under the same hypotheses, if x ↦ ⟪q x, w⟫ has a local minimum at z then w is a multiple
of u z. -/
theorem critical_of_min (dim : finrank ℝ V = finrank ℝ E + 1) (hq : HasFDerivAt q Q z)
    (hu : ∀ᶠ x in 𝓝 z, HasFDerivAt u (U x) x) (hU : HasFDerivAt U U2 z)
    (one : ∀ᶠ x in 𝓝 z, ⟪q x, u x⟫ = 1) (flat : ∀ᶠ x in 𝓝 z, ∀ a, ⟪q x, U x a⟫ = 0)
    (regular : ∀ a, (∀ b, ⟪q z, U2 a b⟫ = 0) → a = 0)
    (loc : IsLocalMin (fun x => ⟪q x, w⟫) z) : ∃ k : ℝ, w = k • u z := by
  refine critical dim hq hu hU one flat regular fun a => ?_
  have h := loc.hasFDerivAt_eq_zero (hq.inner ℝ (hasFDerivAt_const w z))
  have ha := congrArg (fun f : E →L[ℝ] ℝ => f a) h
  simpa [fderivInnerCLM_apply] using ha

end Critical

variable {s : κ → V} {z y : V} {w w' : κ → ℝ} {k : ℝ}

/-- For weights of sum 1 with barycentre z, the weighted sum of the squared distances of x
from the sites is the squared distance of x from z plus that of z. -/
theorem leibniz (hw : ∑ i, w i = 1) (hz : ∑ i, w i • s i = z) (x : V) :
    ∑ i, w i * dist x (s i) ^ 2 = dist x z ^ 2 + ∑ i, w i * dist z (s i) ^ 2 := by
  have key (i : κ) : dist x (s i) ^ 2 =
      dist x z ^ 2 + 2 * ⟪x - z, z - s i⟫ + dist z (s i) ^ 2 := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← sub_add_sub_cancel x z (s i),
      norm_add_sq_real]
  have zero : ∑ i, w i * ⟪x - z, z - s i⟫ = 0 := by
    have h : ∑ i, w i • (z - s i) = 0 := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw,one_smul,hz,sub_self]
    have h' := congrArg (fun v => ⟪x - z, v⟫) h
    simpa [inner_sum,real_inner_smul_right] using h'
  calc ∑ i, w i * dist x (s i) ^ 2
      = ∑ i, (w i * dist x z ^ 2 + 2 * (w i * ⟪x - z, z - s i⟫) +
          w i * dist z (s i) ^ 2) := Finset.sum_congr rfl fun i _ => by rw [key i]; ring
    _ = dist x z ^ 2 + ∑ i, w i * dist z (s i) ^ 2 := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hw,← Finset.mul_sum,
        zero]
      ring

/-- Let z and y be barycentres of the sites for weights of sum 1 whose weighted sums of
squared distances are positive. If the distances of y from the sites are a fixed multiple of
those of z, then y is z. -/
theorem eq_of_proportional (hw : ∑ i, w i = 1) (hz : ∑ i, w i • s i = z)
    (pz : 0 < ∑ i, w i * dist z (s i) ^ 2) (hw' : ∑ i, w' i = 1) (hy : ∑ i, w' i • s i = y)
    (py : 0 < ∑ i, w' i * dist y (s i) ^ 2) (prop : ∀ i, dist y (s i) = k * dist z (s i)) :
    y = z := by
  have one := leibniz hw hz y
  have two := leibniz hw' hy z
  simp only [prop,mul_pow] at one two py
  rw [dist_comm z y] at two
  have e1 : ∑ i, w i * (k ^ 2 * dist z (s i) ^ 2) = k ^ 2 * ∑ i, w i * dist z (s i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w' i * (k ^ 2 * dist z (s i) ^ 2) = k ^ 2 * ∑ i, w' i * dist z (s i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at one
  rw [e2] at two py
  set P := ∑ i, w i * dist z (s i) ^ 2
  set Q := ∑ i, w' i * dist z (s i) ^ 2
  have d : 0 ≤ dist y z ^ 2 := sq_nonneg _
  have lo : 1 ≤ k ^ 2 := by nlinarith
  have qpos : 0 < Q := by nlinarith
  have hi : k ^ 2 ≤ 1 := by nlinarith
  have zero : dist y z ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp zero)

end

end Max.Hypotheses.PolyMax.Offplane.Frontier
