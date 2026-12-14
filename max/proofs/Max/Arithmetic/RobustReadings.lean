import Max.Arithmetic.SeparatingReadings

/-! Simultaneous recovery from prescribed subsets of mixed readings. -/

namespace Max.Arithmetic.SeparatingReadings

set_option autoImplicit false

open AddSubgroup Module

attribute [local instance] torsionBy.zmodModule

variable {A T ι : Type*} [AddCommGroup A] [AddCommGroup T] {k p d : ℕ}

/-- Every set of rows named by `S` must suffice on its own. -/
def Robust (S : Finset (Fin k) → Prop) (r : Fin k → A →+ T) : Prop :=
  ∀ s, S s → Separates (fun j : s => r j)

/-- Each prescribed projection of a single linear encoder is injective. -/
def HasCode (p d : ℕ) (S : Finset (Fin k) → Prop) : Prop :=
  ∃ f : (Fin d → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p),
    ∀ s, S s → ∀ x, (∀ j ∈ s, f x j = 0) → x = 0

variable {S : Finset (Fin k) → Prop}

theorem HasCode.le_card [Fact p.Prime] (h : HasCode p d S) {s : Finset (Fin k)} (hs : S s) :
    d ≤ s.card := by
  obtain ⟨f, hf⟩ := h
  let g := LinearMap.pi fun j : s => (LinearMap.proj j.val).comp f
  have hi : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun x hx =>
    hf s hs x fun j hj => congrFun hx ⟨j, hj⟩
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

private def read (p : ℕ) (r : A →+ T) : torsionBy A p →ₗ[ZMod p] torsionBy T p :=
  ((r.comp (torsionBy A p).subtype).codRestrict (torsionBy T p) fun x =>
    torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, torsionBy.nsmul, map_zero])).toZModLinearMap p

private theorem scalar [Fact p.Prime] (π : ℚ →+ T) (hπ : Function.Surjective π) :
    ∃ g : torsionBy T p →ₗ[ZMod p] ZMod p, Function.Injective g := by
  obtain ⟨x, hx⟩ := torsion_generator (p := p) π hπ
  haveI := FiniteDimensional.of_surjective (LinearMap.toSpanSingleton (ZMod p) _ x) hx
  exact finrank_le_iff_exists_linearMap.mp ((finrank_le_one x hx).trans_eq (finrank_self _).symm)

theorem Robust.hasCode [Finite A] [Fact p.Prime] (π : ℚ →+ T) (hπ : Function.Surjective π)
    {r : Fin k → A →+ T} (h : Robust S r) : HasCode p (primeRank A p) S := by
  obtain ⟨g, hg⟩ := scalar (p := p) π hπ
  let e := (finBasis (ZMod p) (torsionBy A p)).equivFun
  refine ⟨(LinearMap.pi fun j => g.comp (read p (r j))).comp e.symm.toLinearMap, ?_⟩
  intro s hs x hx
  apply e.symm.map_eq_zero_iff.mp
  apply Subtype.ext
  apply h s hs (e.symm x)
  intro j
  exact congrArg Subtype.val ((map_eq_zero_iff g hg).mp
    (show g (read p (r j) (e.symm x)) = 0 from hx j j.property))

private theorem coefficients [Fintype ι] [Fact p.Prime]
    (f : (ι → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p)) :
    ∃ b : Fin k → ι → ℕ, ∀ x j, f x j = ∑ i, b j i • x i := by
  let v := Pi.basisFun (ZMod p) ι
  refine ⟨fun j i => (f (v i) j).val, fun x j => ?_⟩
  have h := congrArg (fun y => f y j) (v.sum_repr x).symm
  refine h.trans ?_
  dsimp
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  simp [v, mul_comm]

/-- A left inverse on prime torsion allows arbitrary postprocessing of the readings. -/
private theorem realize [Finite A] [Fintype ι] [Fact p.Prime] (π : ℚ →+ T)
    (hπ : Function.Surjective π) (r : ι → A →+ T) (hr : Separates r)
    (h : HasCode p (primeRank A p) S) :
    ∃ b : Fin k → ι → ℕ, ∀ s, S s → ∀ x : A, p • x = 0 →
      (∀ j ∈ s, ∑ i, b j i • r i x = 0) → x = 0 := by
  obtain ⟨g, hg⟩ := scalar (p := p) π hπ
  let u := LinearMap.pi fun i => g.comp (read p (r i))
  have hu : Function.Injective u := by
    refine (injective_iff_map_eq_zero u).mpr fun x hx => Subtype.ext (hr x fun i => ?_)
    exact congrArg Subtype.val ((map_eq_zero_iff g hg).mp
      (show g (read p (r i) x) = 0 from congrFun hx i))
  obtain ⟨l, hl⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let e := (finBasis (ZMod p) (torsionBy A p)).equivFun
  obtain ⟨f, hf⟩ := h
  obtain ⟨b, hb⟩ := coefficients ((f.comp e.toLinearMap).comp l)
  refine ⟨b, fun s hs x hx hz => ?_⟩
  let y : torsionBy A p := ⟨x, torsionBy.nsmul_iff.mpr hx⟩
  apply congrArg Subtype.val (e.map_eq_zero_iff.mp (hf s hs (e y) ?_))
  intro j hj
  have he := hb (u y) j
  change f (e (l (u y))) j = _ at he
  rw [show l (u y) = y from LinearMap.congr_fun hl y] at he
  rw [he]
  have hz' : ∑ i, b j i • read p (r i) y = 0 := by
    apply Subtype.ext
    change (torsionBy T p).subtype _ = 0
    rw [map_sum]
    simp only [map_nsmul]
    exact hz j hj
  simpa only [u, LinearMap.pi_apply, LinearMap.comp_apply, map_sum, map_nsmul, map_zero]
    using congrArg g hz'

/-- Local codes may differ even in their row dependencies. Only the required
survivor sets are shared. CRT lifts them all with the same coefficient bound. -/
theorem exists_bounded_robust_mixed [Finite A] [Fintype ι] (π : ℚ →+ T)
    (hπ : Function.Surjective π) (r : ι → A →+ T) (hr : Separates r)
    (h : ∀ p ∈ (Nat.card A).primeFactors, HasCode p (primeRank A p) S) :
    ∃ c : Fin k → ι → ℕ, (∀ j i, c j i < ∏ p ∈ (Nat.card A).primeFactors, p) ∧
      Robust S (mix r fun j i => c j i) := by
  have localChoice (p : ℕ) : ∃ b : Fin k → ι → ℕ, p ∈ (Nat.card A).primeFactors →
      ∀ s, S s → ∀ x : A, p • x = 0 →
        (∀ j ∈ s, ∑ i, b j i • r i x = 0) → x = 0 := by
    by_cases hp : p ∈ (Nat.card A).primeFactors
    · haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
      obtain ⟨b, hb⟩ := realize π hπ r hr (h p hp)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose b hb using localChoice
  let c (j : Fin k) (i : ι) := combine (Nat.card A) (fun p => b p j i)
  refine ⟨c, fun _ _ => combine_lt _ _, fun s hs => (separates_iff _).mpr ?_⟩
  intro p hp x hx hz
  apply hb p hp s hs x hx
  intro j hj
  rw [← hz ⟨j, hj⟩]
  change _ = ∑ i, (c j i : ℤ) • r i x
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : p • r i x = 0 := by rw [← map_nsmul, hx, map_zero]
  rw [natCast_zsmul, nsmul_eq_mod_nsmul (c j i) ht, nsmul_eq_mod_nsmul (b p j i) ht]
  exact congrArg (fun n : ℕ => n • r i x) (combine_modEq hp (fun u => b u j i)).symm

theorem exists_robust_mixed_iff [Finite A] [Fintype ι] (π : ℚ →+ T)
    (hπ : Function.Surjective π) (r : ι → A →+ T) (hr : Separates r) :
    (∃ c : Fin k → ι → ℤ, Robust S (mix r c)) ↔
      ∀ p ∈ (Nat.card A).primeFactors, HasCode p (primeRank A p) S := by
  constructor
  · rintro ⟨_, h⟩ p hp
    haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    exact h.hasCode π hπ
  · intro h
    obtain ⟨c, _, hc⟩ := exists_bounded_robust_mixed π hπ r hr h
    exact ⟨fun j i => c j i, hc⟩

/-- For a known set of erased rows, specify the possible sets of hidden bad rows.
Only the received values outside both sets must agree with the truth. -/
def Corrects (fault : Finset (Fin k) → Finset (Fin k) → Prop) (r : Fin k → A →+ T) : Prop :=
  ∀ e b b', fault e b → fault e b' → ∀ (x x' : A) (y : Fin k → T),
    (∀ j ∉ e ∪ b, r j x = y j) → (∀ j ∉ e ∪ b', r j x' = y j) → x = x'

/-- The rows trusted by both explanations of the same received word. -/
def commonRows (fault : Finset (Fin k) → Finset (Fin k) → Prop)
    (s : Finset (Fin k)) : Prop :=
  ∃ e b b', fault e b ∧ fault e b' ∧ s = Finset.univ \ (e ∪ b ∪ b')

theorem corrects_iff (fault : Finset (Fin k) → Finset (Fin k) → Prop)
    (r : Fin k → A →+ T) : Corrects fault r ↔ Robust (commonRows fault) r := by
  constructor
  · rintro h s ⟨e, b, b', hb, hb', rfl⟩ x hx
    apply h e b b' hb hb' x 0 (fun j => if j ∈ e ∪ b then 0 else r j x)
    · intro j hj
      exact (if_neg hj).symm
    intro j hj
    rw [map_zero]
    split
    · rfl
    · rename_i hn
      exact (hx ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
        (Finset.mem_union.mp hm).elim hn (fun ht => hj (Finset.mem_union_right _ ht))⟩⟩).symm
  · intro h e b b' hb hb' x x' y hx hx'
    apply sub_eq_zero.mp
    apply h _ ⟨e, b, b', hb, hb', rfl⟩ (x - x')
    intro j
    have hj := j.property
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hj
    rw [map_sub, hx j (by simp [hj]), hx' j (by simp [hj]), sub_self]

theorem exists_correcting_mixed_iff [Finite A] [Fintype ι] (π : ℚ →+ T)
    (hπ : Function.Surjective π) (r : ι → A →+ T) (hr : Separates r)
    (fault : Finset (Fin k) → Finset (Fin k) → Prop) :
    (∃ c : Fin k → ι → ℤ, Corrects fault (mix r c)) ↔
      ∀ p ∈ (Nat.card A).primeFactors, HasCode p (primeRank A p) (commonRows fault) := by
  simp only [corrects_iff]
  exact exists_robust_mixed_iff π hπ r hr

/-- At most `u` known erasures and at most `t` arbitrary errors. -/
def budget (u t : ℕ) (e b : Finset (Fin k)) : Prop :=
  e.card ≤ u ∧ b.card ≤ t

private theorem split_card {u v : ℕ} (s : Finset (Fin k)) (h : s.card ≤ u + v) :
    ∃ a b, a ∪ b = s ∧ a.card ≤ u ∧ b.card ≤ v := by
  obtain ⟨a, ha, hc⟩ := Finset.exists_subset_card_eq (Nat.min_le_right u s.card)
  refine ⟨a, s \ a, Finset.union_sdiff_of_subset ha, hc.trans_le (Nat.min_le_left _ _), ?_⟩
  rw [Finset.card_sdiff_of_subset ha, hc]
  omega

theorem commonRows_budget_iff (u t : ℕ) (s : Finset (Fin k)) :
    commonRows (budget u t) s ↔ k ≤ s.card + u + 2 * t := by
  constructor
  · rintro ⟨e, b, b', ⟨he, hb⟩, ⟨_, hb'⟩, rfl⟩
    have hu := Finset.card_union_le e b
    have hv := Finset.card_union_le (e ∪ b) b'
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · intro h
    have hcard : (Finset.univ \ s).card ≤ u + (t + t) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨e, a, hea, he, ha⟩ := split_card _ hcard
    obtain ⟨b, b', hbb, hb, hb'⟩ := split_card _ ha
    refine ⟨e, b, b', ⟨he, hb⟩, ⟨he, hb'⟩, ?_⟩
    rw [Finset.union_assoc, hbb, hea, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]

theorem corrects_budget_iff (u t : ℕ) (r : Fin k → A →+ T) :
    Corrects (budget u t) r ↔ Robust (fun s => k ≤ s.card + u + 2 * t) r := by
  rw [corrects_iff]
  simp only [Robust, commonRows_budget_iff]

end Max.Arithmetic.SeparatingReadings
