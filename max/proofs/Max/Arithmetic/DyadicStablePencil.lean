import Max.Arithmetic.DyadicPencil
import Mathlib.FieldTheory.Finiteness

/-!
# Counting invariant subspaces of a nilpotent pencil

Write A for the longer orbit. A stable subspace P has two pivots, one in
P ∩ A and one in (P + A)/A. The freedom to lift the second pivot is itself
a quotient of two tails of A.
-/

namespace Max.Arithmetic.DyadicPencil

open Module Submodule

set_option autoImplicit false

noncomputable section

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {s : End K E} {a b y : E} {P R : Submodule K E}
    {p t i j k u v : ℕ}

/-- Invariant subspaces of codimension k in a finite-dimensional space.
The counting theorems impose finite dimensionality, as `finrank` also
returns zero for infinite-dimensional quotients. -/
def StableAt (s : End K E) (k : ℕ) :=
  {P : Submodule K E // P ≤ P.comap s ∧ finrank K (E ⧸ P) = k}

namespace Census

private theorem stable_orbit (a : E) : orbit s a ≤ (orbit s a).comap s := by
  intro x hx
  simpa only [mem_comap, pow_one] using pow_mem_orbit s a hx 1

private theorem stable_sup (hP : P ≤ P.comap s) (hR : R ≤ R.comap s) :
    P ⊔ R ≤ (P ⊔ R).comap s :=
  sup_le (hP.trans (comap_mono le_sup_left)) (hR.trans (comap_mono le_sup_right))

private theorem closed (hP : P ≤ P.comap s) (ha : a ∈ P) (j : ℕ) : (s ^ j) a ∈ P := by
  induction j with
  | zero => simpa using ha
  | succ j ih => rw [pow_succ', End.mul_apply]; exact hP ih

private theorem contained (hP : P ≤ P.comap s) (ha : a ∈ P) : orbit s a ≤ P :=
  (orbit_le _ _).mpr (closed hP ha)

private def tail (s : End K E) (a : E) (i : ℕ) := orbit s ((s ^ i) a)

private theorem tail_le (i : ℕ) : tail s a i ≤ orbit s a :=
  contained (stable_orbit _) (pow_mem _ _ _)

private theorem tail_rank (ha : Dies s a) (i : ℕ) :
    finrank K (tail s a i) = length s a - i := by
  have hd : Dies s ((s ^ i) a) := ⟨_, kill_orbit s a (dies_at s a ha) (pow_mem _ _ i)⟩
  apply eq_of_forall_ge_iff
  intro j
  change length s ((s ^ i) a) ≤ j ↔ _
  rw [length_le_iff _ _ hd, ← End.mul_apply, ← pow_add, ← length_le_iff _ _ ha]
  omega

private theorem tail_image (s : End K E) (a : E) (i : ℕ) :
    tail s a i = (orbit s a).map (s ^ i) := by
  rw [tail, orbit, orbit, map_span, ← Set.range_comp]
  congr 2
  funext j
  simp only [Function.comp_apply, ← End.mul_apply, ← pow_add, add_comm]

variable [FiniteDimensional K E]

private theorem map_rank (P R : Submodule K E) :
    finrank K (R.map P.mkQ) + finrank K P = finrank K (P ⊔ R : Submodule K E) := by
  have h := (R.map P.mkQ).finrank_quotient_add_finrank
  rw [(quotientQuotientEquivQuotientSup P R).finrank_eq] at h
  have := P.finrank_quotient_add_finrank
  have := (P ⊔ R).finrank_quotient_add_finrank
  omega

/-- Rank gained by adjoining a cyclic generator to a stable subspace. -/
private theorem gain_iff (hs : P ≤ P.comap s) (ha : Dies s a) :
    finrank K (P ⊔ orbit s a : Submodule K E) ≤ finrank K P + j ↔ (s ^ j) a ∈ P := by
  let f := P.mapQ P s hs
  have he (i : ℕ) : (f ^ i) (P.mkQ a) = P.mkQ ((s ^ i) a) := by
    unfold f
    rw [← P.mapQ_pow hs]
    rfl
  have hd : Dies f (P.mkQ a) := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, by rw [he, hi, map_zero]⟩
  have hm : (orbit s a).map P.mkQ = orbit f (P.mkQ a) := by
    rw [orbit, orbit, map_span, ← Set.range_comp]
    simp only [Function.comp_def, he]
  rw [← map_rank, hm, add_comm, Nat.add_le_add_iff_left,
    ← length, length_le_iff _ _ hd, he, mkQ_apply,
    Quotient.mk_eq_zero]

/-- A stable subspace of one orbit is the unique tail of its dimension. -/
private theorem cyclic (hs : P ≤ P.comap s) (hP : P ≤ orbit s a) (ha : Dies s a)
    (hv : finrank K P + v = length s a) : P = tail s a v := by
  have hm : (s ^ v) a ∈ P := by
    rw [← gain_iff hs ha, sup_of_le_right hP, hv]
    exact le_rfl
  apply (eq_of_le_of_finrank_eq (contained hs hm) _).symm
  change finrank K (tail s a v) = _
  rw [tail_rank ha]
  omega

private theorem in_tail (ha : Dies s a) (hi : i ≤ length s a) (hy : y ∈ orbit s a) :
    y ∈ tail s a i ↔ (s ^ (length s a - i)) y = 0 := by
  have hd : Dies s y := ⟨_, kill_orbit s a (dies_at s a ha) hy⟩
  constructor
  · intro hm
    have dz : Dies s ((s ^ i) a) := ⟨_, kill_orbit s a (dies_at s a ha) (pow_mem _ _ i)⟩
    rw [← tail_rank ha]
    exact kill_orbit _ _ (dies_at _ _ dz) hm
  intro hz
  have hl := (length_le_iff _ _ hd _).mpr hz
  have he := cyclic (stable_orbit y) (contained (stable_orbit a) hy) ha
    (v := length s a - length s y) (by unfold length at *; omega)
  have hm := self_mem s y
  rw [he] at hm
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i ≤ length s a - length s y by omega)
  rw [hj, add_comm, tail, pow_add, End.mul_apply] at hm
  exact contained (stable_orbit _) (pow_mem s ((s ^ i) a) j) hm

private structure Chains (s : End K E) (a b : E) (p t : ℕ) : Prop where
  first : Dies s a
  long : length s a = p
  ordered : t ≤ p
  second : (s ^ t) b = 0
  dim : finrank K E = p + t
  gen : orbit s a ⊔ orbit s b = ⊤

/-- Shorten the second orbit without changing its image modulo the first. -/
private theorem split_chains (ha : Dies s a) (hb : Dies s b) (hg : orbit s a ⊔ orbit s b = ⊤)
    (hp : length s a = p) (hle : length s b ≤ p) (hd : finrank K E = p + t) :
    ∃ c, Chains s a c p t := by
  have h (i : ℕ) : (s ^ i) b ∈ orbit s a ↔ t ≤ i := by
    rw [← gain_iff (stable_orbit _) hb, hg, finrank_top, hd, ← length, hp,
      Nat.add_le_add_iff_left]
  have ht := (h _).mp ((dies_at s b hb).symm ▸ (orbit s a).zero_mem :
    (s ^ length s b) b ∈ orbit s a)
  have hm := (in_tail ha (show t ≤ length s a by omega) ((h t).mpr le_rfl)).mpr (by
    rw [← End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hp, ← length_le_iff _ _ hb]
    exact hle)
  rw [tail_image] at hm
  obtain ⟨z, hz, he⟩ := hm
  refine ⟨b - z, ha, hp, ht.trans hle, by rw [map_sub, he, sub_self], hd, ?_⟩
  apply eq_top_iff.mpr
  rw [← hg, sup_le_iff]
  refine ⟨le_sup_left, contained (stable_sup (stable_orbit _) (stable_orbit _)) ?_⟩
  exact mem_sup.mpr ⟨z, hz, _, self_mem _ _, by abel⟩

private theorem Chains.hit (h : Chains s a b p t) (j : ℕ) :
    (s ^ j) b ∈ orbit s a ↔ t ≤ j := by
  rw [← gain_iff (stable_orbit _) (show Dies s b from ⟨_, h.second⟩), h.gen,
    finrank_top, h.dim, ← length, h.long, Nat.add_le_add_iff_left]

omit [FiniteDimensional K E] in
private theorem Chains.dies (h : Chains s a b p t) (x : E) : Dies s x := by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp (h.gen.symm ▸ mem_top :
    x ∈ orbit s a ⊔ orbit s b)
  exact ⟨_, dies_add _ _ ⟨_, kill_orbit _ _ (dies_at _ _ h.first) hy⟩
    ⟨_, kill_orbit _ _ h.second hz⟩⟩

private def projection (s : End K E) (a : E) (P : Submodule K E) :=
  finrank K (E ⧸ (orbit s a ⊔ P : Submodule K E))

private theorem Chains.pivots (h : Chains s a b p t) (P : StableAt s k)
    (hu : projection s a P.val = u) :
    u ≤ min k t ∧ k - u ≤ p ∧ orbit s a ⊓ P.val = tail s a (k - u) := by
  have h₁ := (orbit s a ⊔ P.val).finrank_quotient_add_finrank
  have h₂ := P.val.finrank_quotient_add_finrank
  have h₃ := finrank_sup_add_finrank_inf_eq (orbit s a) P.val
  have h₄ := Submodule.finrank_mono (show P.val ≤ orbit s a ⊔ P.val from le_sup_right)
  have h₅ := Submodule.finrank_mono (show orbit s a ≤ orbit s a ⊔ P.val from le_sup_left)
  have hd := h.dim
  have hp : finrank K (orbit s a) = p := h.long
  have hk := P.property.2
  unfold projection at hu
  refine ⟨by omega, by omega, cyclic ?_ inf_le_left h.first (by rw [h.long]; omega)⟩
  intro x hx
  exact ⟨stable_orbit _ hx.1, P.property.1 hx.2⟩

/-- The lift of the second pivot has to land in the first tail when
the second chain runs out. This cuts out a fixed ambient space of lifts. -/
private theorem Chains.allowed (h : Chains s a b p t) (hu : u ≤ min k t) (hv : k - u ≤ p)
    (hy : y ∈ orbit s a) :
    (s ^ (t - u)) y ∈ tail s a (k - u) ↔ y ∈ tail s a (k - t) := by
  have hp := h.long
  have hd : Dies s y := h.dies y
  have hl := (length_le_iff _ _ hd _).mpr (kill_orbit s a (dies_at s a h.first) hy)
  rw [in_tail h.first (by omega) (pow_mem_orbit s a hy _), in_tail h.first (by omega) hy,
    ← End.mul_apply, ← pow_add, ← length_le_iff _ _ hd, ← length_le_iff _ _ hd]
  omega

private theorem Chains.lift (h : Chains s a b p t) (P : StableAt s k)
    (hu : projection s a P.val = u) :
    ∃ y ∈ tail s a (k - t), (s ^ u) b + y ∈ P.val := by
  obtain ⟨hu', hv, he⟩ := h.pivots P hu
  have hm : (s ^ u) b ∈ orbit s a ⊔ P.val := by
    rw [← gain_iff (stable_sup (stable_orbit _) P.property.1) (h.dies b),
      sup_right_comm, h.gen, top_sup_eq]
    have := (orbit s a ⊔ P.val).finrank_quotient_add_finrank
    unfold projection at hu
    rw [finrank_top]
    omega
  obtain ⟨z, hz, w, hw, hwz⟩ := mem_sup.mp hm
  have hw' : (s ^ u) b + -z ∈ P.val := by simpa [← hwz, add_comm, add_assoc] using hw
  refine ⟨-z, ?_, hw'⟩
  rw [← h.allowed hu' hv (neg_mem hz), ← he]
  have hl := closed P.property.1 hw' (t - u)
  rw [map_add, ← End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), h.second,
    zero_add] at hl
  exact ⟨pow_mem_orbit _ _ (neg_mem hz) _, hl⟩

private theorem Chains.adjoin (h : Chains s a b p t) (hu : u ≤ t)
    (hy : y ∈ orbit s a) (hs : P ≤ P.comap s) (hp : P ≤ orbit s a)
    (hl : (s ^ (t - u)) y ∈ P) :
    finrank K (P ⊔ orbit s ((s ^ u) b + y) : Submodule K E) = finrank K P + (t - u) := by
  let x := (s ^ u) b + y
  have hz : (s ^ (t - u)) x ∈ P := by
    unfold x
    rwa [map_add, ← End.mul_apply, ← pow_add, Nat.sub_add_cancel hu, h.second, zero_add]
  refine le_antisymm ((gain_iff hs (h.dies x)).mpr hz) ?_
  let r := finrank K (P ⊔ orbit s x : Submodule K E)
  have hr : finrank K P ≤ r := Submodule.finrank_mono le_sup_left
  have hm := hp ((gain_iff hs (h.dies x) (j := r - finrank K P)).mp
    (show r ≤ finrank K P + (r - finrank K P) by omega))
  unfold x at hm
  rw [map_add, (orbit s a).add_mem_iff_left (pow_mem_orbit s a hy _), ← End.mul_apply,
    ← pow_add, h.hit] at hm
  change _ ≤ r
  omega

private def generate (s : End K E) (a b : E) (k u : ℕ) (y : E) :=
  tail s a (k - u) ⊔ orbit s ((s ^ u) b + y)

private theorem Chains.build (h : Chains s a b p t) (hu : u ≤ min k t) (hv : k - u ≤ p)
    (hy : y ∈ tail s a (k - t)) :
    finrank K (E ⧸ generate s a b k u y) = k ∧ projection s a (generate s a b k u y) = u := by
  have hy' : y ∈ orbit s a := tail_le _ hy
  have hl := (h.allowed hu hv hy').mpr hy
  have ht : u ≤ t := by omega
  have r₁ : finrank K (generate s a b k u y) = p - (k - u) + (t - u) := by
    have hr := h.adjoin (P := tail s a (k - u)) ht hy' (stable_orbit _) (tail_le _) hl
    rw [tail_rank h.first, h.long] at hr
    exact hr
  have r₂ : finrank K (orbit s a ⊔ generate s a b k u y : Submodule K E) = p + (t - u) := by
    have hr := h.adjoin (P := orbit s a) ht hy' (stable_orbit a) le_rfl
      (pow_mem_orbit s a hy' (t - u))
    rw [generate, ← sup_assoc, sup_of_le_left (tail_le (s := s) (a := a) (k - u)),
      hr, show finrank K (orbit s a) = p from h.long]
  constructor
  · have he := (generate s a b k u y).finrank_quotient_add_finrank
    rw [r₁, h.dim] at he
    omega
  · have he := (orbit s a ⊔ generate s a b k u y).finrank_quotient_add_finrank
    rw [r₂, h.dim] at he
    unfold projection
    omega

private theorem Chains.recognize (h : Chains s a b p t) (P : StableAt s k)
    (hu : projection s a P.val = u) (hy : y ∈ tail s a (k - t))
    (hm : (s ^ u) b + y ∈ P.val) : generate s a b k u y = P.val := by
  obtain ⟨hu', hv, he⟩ := h.pivots P hu
  apply eq_of_le_of_finrank_eq
  · rw [generate, ← he]
    exact sup_le inf_le_right (contained P.property.1 hm)
  have := (h.build hu' hv hy).1
  have := (generate s a b k u y).finrank_quotient_add_finrank
  have := P.val.finrank_quotient_add_finrank
  have := P.property.2
  omega

private def cell (s : End K E) (a : E) (k u : ℕ) :=
  {P : StableAt s k // projection s a P.val = u}

private theorem Chains.cell_count [Finite K] (h : Chains s a b p t)
    (hu : u ≤ min k t) (hv : k - u ≤ p) :
    Nat.card (cell s a k u) = Nat.card K ^ (min k t - u) := by
  let L := tail s a (k - t)
  let R := tail s a (k - u)
  let D := L.map R.mkQ
  choose y hy hm using fun P : cell s a k u => h.lift P.val P.property
  let f : cell s a k u → D := fun P => ⟨_, y P, hy P, rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro P Q he
      have hd : y P - y Q ∈ R := (Submodule.Quotient.eq R).mp (congrArg Subtype.val he)
      have heq := (h.pivots Q.val Q.property).2.2
      change y P - y Q ∈ tail s a (k - u) at hd
      rw [← heq] at hd
      have hx : (s ^ u) b + y P ∈ Q.val.val := by
        simpa only [add_assoc, add_sub_cancel] using Q.val.val.add_mem (hm Q) hd.2
      exact Subtype.ext (Subtype.ext ((h.recognize P.val P.property (hy P) (hm P)).symm.trans
        (h.recognize Q.val Q.property (hy P) hx)))
    rintro ⟨_, z, hz, rfl⟩
    have hb := h.build hu hv hz
    let P : cell s a k u :=
      ⟨⟨generate s a b k u z, stable_sup (stable_orbit _) (stable_orbit _), hb.1⟩, hb.2⟩
    refine ⟨P, Subtype.ext ((Submodule.Quotient.eq R).mpr ?_)⟩
    change y P - z ∈ tail s a (k - u)
    rw [← (h.pivots P.val P.property).2.2]
    have hw : (s ^ u) b + z ∈ P.val.val :=
      (show orbit s ((s ^ u) b + z) ≤ P.val.val from le_sup_right) (self_mem _ _)
    exact ⟨(orbit s a).sub_mem (tail_le _ (hy P)) (tail_le _ hz),
      by
        have hm' := P.val.val.sub_mem (hm P) hw
        rw [add_sub_add_left_eq_sub] at hm'
        exact hm'⟩
  have sub : R ≤ L := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show k - t ≤ k - u by omega)
    unfold R L tail
    rw [hj, add_comm, pow_add, End.mul_apply]
    exact tail_le j
  have rank := map_rank R L
  rw [sup_of_le_right sub, show R = tail s a (k - u) from rfl,
    show L = tail s a (k - t) from rfl, tail_rank h.first, tail_rank h.first, h.long] at rank
  rw [Nat.card_congr (Equiv.ofBijective f bij), Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  unfold D L R
  omega

/-- At codimension k there is exactly one cell of each dimension from
zero to the smallest of k, the short chain length and the dimension left. -/
private theorem Chains.count [Finite K] (h : Chains s a b p t) (hk : k ≤ p + t) :
    Nat.card (StableAt s k) =
      ∑ i ∈ Finset.range (min (min k t) (p + t - k) + 1), Nat.card K ^ i := by
  let m := min (min k t) (p + t - k)
  let f : StableAt s k → Fin (m + 1) := fun P =>
    ⟨min k t - projection s a P.val, by
      obtain ⟨_, _, _⟩ := h.pivots P rfl
      unfold m
      omega⟩
  have : Finite E := Module.finite_of_finite K
  have : Finite (Submodule K E) := Finite.of_injective _ SetLike.coe_injective
  have : Finite (StableAt s k) := by unfold StableAt; infer_instance
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i => Nat.card K ^ i)]
  apply Finset.sum_congr rfl
  intro i _
  let u := min k t - i.val
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  unfold m at hi
  have hu : u ≤ min k t := Nat.sub_le _ _
  have hv : k - u ≤ p := by have := h.ordered; unfold u; omega
  have e : {P // f P = i} ≃ cell s a k u := by
    apply Equiv.subtypeEquivRight
    intro P
    have hp := (h.pivots P rfl).1
    rw [Fin.ext_iff]
    change min k t - projection s a P.val = i.val ↔ projection s a P.val = u
    unfold u
    omega
  rw [Nat.card_congr e, h.cell_count hu hv, show min k t - u = i.val by unfold u; omega]

end Census

variable [FiniteDimensional K E] [Finite K]

/-- Count stable subspaces of a nilpotent two-generator module over any
finite field. The generators may have intersecting orbits. -/
theorem stable_count (ha : Dies s a) (hb : Dies s b) (hg : orbit s a ⊔ orbit s b = ⊤)
    (hk : k ≤ finrank K E) :
    Nat.card (StableAt s k) =
      ∑ i ∈ Finset.range (min (min k (finrank K E - max (length s a) (length s b)))
          (finrank K E - k) + 1), Nat.card K ^ i := by
  suffices ∀ x y : E, Dies s x → Dies s y → orbit s x ⊔ orbit s y = ⊤ →
      length s y ≤ length s x →
      Nat.card (StableAt s k) =
        ∑ i ∈ Finset.range (min (min k (finrank K E - length s x))
          (finrank K E - k) + 1), Nat.card K ^ i by
    rcases le_total (length s b) (length s a) with hl | hl
    · rw [max_eq_left hl]
      exact this _ _ ha hb hg hl
    rw [max_eq_right hl]
    exact this _ _ hb ha ((sup_comm _ _).trans hg) hl
  intro x y hx hy hg hl
  have hd : finrank K E = length s x + (finrank K E - length s x) :=
    (Nat.add_sub_of_le (orbit s x).finrank_le).symm
  obtain ⟨c, h⟩ := Census.split_chains hx hy hg rfl hl hd
  simpa only [← hd] using h.count (show k ≤ length s x + (finrank K E - length s x) by omega)

end
end Max.Arithmetic.DyadicPencil
