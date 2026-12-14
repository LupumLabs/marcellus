import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The minimum number of mixed integer readings on a finite additive group. -/

namespace Max.Arithmetic.SeparatingReadings

set_option autoImplicit false

open AddSubgroup Module

attribute [local instance] torsionBy.zmodModule

variable {A T ι : Type*} [AddCommGroup A] [AddCommGroup T] {k : ℕ}

/-- The only element on which all readings vanish is zero. -/
def Separates (r : ι → A →+ T) : Prop :=
  ∀ x, (∀ i, r i x = 0) → x = 0

/-- Each row of coefficients specifies one additional reading. -/
def mix [Fintype ι] (r : ι → A →+ T) (c : Fin k → ι → ℤ) (j : Fin k) : A →+ T where
  toFun x := ∑ i, c j i • r i x
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

/-- Dimension of the subgroup annihilated by a prime. -/
noncomputable def primeRank (A : Type*) [AddCommGroup A] (p : ℕ) : ℕ :=
  finrank (ZMod p) (torsionBy A p)

/-- The empty maximum for the trivial group is zero. -/
noncomputable def maxRank (A : Type*) [AddCommGroup A] [Finite A] : ℕ :=
  (Nat.card A).primeFactors.sup (primeRank A)

/-- Primes outside the finite maximum have zero torsion. -/
theorem primeRank_le_maxRank (A : Type*) [AddCommGroup A] [Finite A] {p : ℕ} (hp : p.Prime) :
    primeRank A p ≤ maxRank A := by
  by_cases hd : p ∣ Nat.card A
  · exact Finset.le_sup (f := primeRank A) (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩)
  haveI : Fact p.Prime := ⟨hp⟩
  have h : Subsingleton (torsionBy A p) := by
    have hz (x : torsionBy A p) : x.val = 0 := by
      have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (torsionBy.nsmul_iff.mp x.property)
      rcases (Nat.dvd_prime hp).mp hdiv with h | h
      · simpa [h] using addOrderOf_nsmul_eq_zero x.val
      · exact (hd (h ▸ addOrderOf_dvd_natCard x.val)).elim
    exact ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
  rw [primeRank, finrank_zero_iff.mpr h]
  exact Nat.zero_le _

theorem separates_iff [Finite A] (r : ι → A →+ T) :
    Separates r ↔ ∀ p ∈ (Nat.card A).primeFactors, ∀ x : A, p • x = 0 →
      (∀ i, r i x = 0) → x = 0 := by
  refine ⟨fun h _ _ x _ => h x, ?_⟩
  intro h x hx
  by_contra hne
  have ho : addOrderOf x ≠ 1 := by
    intro he
    apply hne
    simpa [he] using addOrderOf_nsmul_eq_zero x
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ho
  have hm := Nat.mem_primeFactors.mpr
    ⟨hp, hd.trans (addOrderOf_dvd_natCard x), Nat.card_pos.ne'⟩
  have hz := h p hm ((addOrderOf x / p) • x)
    (by rw [← mul_smul, Nat.mul_div_cancel' hd, addOrderOf_nsmul_eq_zero])
    (by intro i; rw [map_nsmul, hx, smul_zero])
  have hpos := addOrderOf_pos x
  exact (Nat.div_lt_self hpos hp.one_lt).not_ge
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hd) hp.pos)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz))

private def restrict (p : ℕ) (r : A →+ T) : torsionBy A p →ₗ[ZMod p] torsionBy T p :=
  ((r.comp (torsionBy A p).subtype).codRestrict (torsionBy T p) fun x =>
    torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, torsionBy.nsmul, map_zero])).toZModLinearMap p

private theorem restrict_zero (p : ℕ) (r : A →+ T) (x : torsionBy A p) :
    restrict p r x = 0 ↔ r x = 0 :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private theorem select [Finite A] {p : ℕ} [Fact p.Prime] (r : ι → A →+ T)
    (hr : Separates r) (S : Submodule (ZMod p) (torsionBy A p))
    (hk : finrank (ZMod p) S ≤ k) :
    ∃ f : Fin k → Option ι, ∀ x : torsionBy A p, x ∈ S →
      (∀ j i, f j = some i → r i x = 0) → x = 0 := by
  induction k generalizing S with
  | zero =>
    rw [Nat.le_zero, Submodule.finrank_eq_zero] at hk
    exact ⟨fun _ => none, fun x hx _ => by simpa [hk] using hx⟩
  | succ k ih =>
    by_cases hs : S = ⊥
    · exact ⟨fun _ => none, fun x hx _ => by simpa [hs] using hx⟩
    have : ∃ i, ¬ S ≤ LinearMap.ker (restrict p (r i)) := by
      by_contra! hall
      apply hs
      refine bot_unique fun x hx => ?_
      exact Subtype.ext (hr x fun i => (restrict_zero p (r i) x).mp (hall i hx))
    obtain ⟨i, hi⟩ := this
    have hsub : S ⊓ LinearMap.ker (restrict p (r i)) < S := inf_lt_left.mpr hi
    have hlt := Submodule.finrank_lt_finrank_of_lt hsub
    obtain ⟨f, hf⟩ := ih _ (Nat.le_of_lt_succ (hlt.trans_le hk))
    refine ⟨Fin.cons (some i) f, fun x hx hz => hf x ⟨hx, ?_⟩ ?_⟩
    · exact (restrict_zero p (r i) x).mpr (hz 0 i rfl)
    · exact fun j t h => hz j.succ t (by simpa using h)

private def crt (N : ℕ) (b : ℕ → ℕ) :
    {c : ℕ // ∀ p ∈ N.primeFactors, c ≡ b p [MOD p]} :=
  Nat.chineseRemainderOfFinset b id N.primeFactors
    (fun _ h => (Nat.mem_primeFactors.mp h).1.ne_zero)
    (fun _ hp _ hq => (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr)

/-- Combine the choices at each prime using least nonnegative CRT representatives. -/
def combine (N : ℕ) (b : ℕ → ℕ) : ℕ :=
  (crt N b).val

theorem combine_modEq {N p : ℕ} (hp : p ∈ N.primeFactors) (b : ℕ → ℕ) :
    combine N b ≡ b p [MOD p] :=
  (crt N b).property p hp

theorem combine_lt (N : ℕ) (b : ℕ → ℕ) :
    combine N b < ∏ p ∈ N.primeFactors, p :=
  Nat.chineseRemainderOfFinset_lt_prod b id _ _

private theorem at_prime [Fintype ι] [Finite A] {p : ℕ} [Fact p.Prime] (r : ι → A →+ T)
    (hr : Separates r) (hk : primeRank A p ≤ k) :
    ∃ b : Fin k → ι → ℕ, ∀ x : A, p • x = 0 →
      (∀ j, ∑ i, b j i • r i x = 0) → x = 0 := by
  classical
  obtain ⟨f, hf⟩ := select (p := p) (k := k) r hr ⊤ (by simpa [primeRank] using hk)
  refine ⟨fun j i => if f j = some i then 1 else 0, fun x hx hz => ?_⟩
  let y : torsionBy A p := ⟨x, torsionBy.nsmul_iff.mpr hx⟩
  apply congrArg Subtype.val (hf y Submodule.mem_top ?_)
  intro j i he
  change r i x = 0
  simpa [he] using hz j

/-- Nonnegative coefficients below the product of distinct prime factors suffice. -/
theorem exists_bounded_mixed [Fintype ι] [Finite A] (r : ι → A →+ T) (hr : Separates r)
    (hk : maxRank A ≤ k) :
    ∃ c : Fin k → ι → ℕ, (∀ j i, c j i < ∏ p ∈ (Nat.card A).primeFactors, p) ∧
      Separates (mix r fun j i => c j i) := by
  have localChoice (p : ℕ) : ∃ b : Fin k → ι → ℕ, p ∈ (Nat.card A).primeFactors →
      ∀ x : A, p • x = 0 → (∀ j, ∑ i, b j i • r i x = 0) → x = 0 := by
    by_cases hp : p ∈ (Nat.card A).primeFactors
    · haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
      obtain ⟨b, hb⟩ := at_prime (p := p) r hr (Finset.sup_le_iff.mp hk p hp)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose b hb using localChoice
  let c (j : Fin k) (i : ι) := combine (Nat.card A) (fun p => b p j i)
  refine ⟨c, fun _ _ => combine_lt _ _, (separates_iff _).mpr ?_⟩
  intro p hp x hx hz
  apply hb p hp x hx
  intro j
  rw [← hz j]
  change _ = ∑ i, (c j i : ℤ) • r i x
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : p • r i x = 0 := by rw [← map_nsmul, hx, map_zero]
  rw [natCast_zsmul, nsmul_eq_mod_nsmul (c j i) h, nsmul_eq_mod_nsmul (b p j i) h]
  exact congrArg (fun n : ℕ => n • r i x) (combine_modEq hp (fun u => b u j i)).symm

theorem exists_mixed [Fintype ι] [Finite A] (r : ι → A →+ T) (hr : Separates r)
    (hk : maxRank A ≤ k) : ∃ c : Fin k → ι → ℤ, Separates (mix r c) := by
  obtain ⟨c, _, hc⟩ := exists_bounded_mixed r hr hk
  exact ⟨fun j i => c j i, hc⟩

/-- For a quotient of the rationals, each prime-torsion space is generated by at
most one element. Reducing the ratio of two representatives gives the scalar. -/
theorem torsion_generator {p : ℕ} [hp : Fact p.Prime] (π : ℚ →+ T)
    (hπ : Function.Surjective π) :
    ∃ x : torsionBy T p, ∀ y : torsionBy T p, ∃ c : ZMod p, c • x = y := by
  rcases subsingleton_or_nontrivial (torsionBy T p) with hs | hn
  · exact ⟨0, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : torsionBy T p)
  refine ⟨x, fun y => ?_⟩
  obtain ⟨a, ha⟩ := hπ x
  obtain ⟨b, hb⟩ := hπ y
  have ha0 : a ≠ 0 := by
    intro h
    exact hx (Subtype.ext (ha.symm.trans (by rw [h, map_zero]; rfl)))
  let q := b / a
  have eq : (q.num : ZMod p) • x = (q.den : ZMod p) • y := by
    rw [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
    apply Subtype.ext
    change q.num • (x : T) = q.den • (y : T)
    rw [← ha, ← hb, ← map_zsmul, ← map_nsmul, zsmul_eq_mul, nsmul_eq_mul, mul_comm _ b]
    exact congrArg π ((div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero) ha0).mp
      (Rat.num_div_den q))
  have hd : (q.den : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hnz : (q.num : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
      exact hp.out.coprime_iff_not_dvd.mp (q.reduced.symm.of_dvd_left hdvd)
    rw [h, zero_smul] at eq
    exact (smul_ne_zero hnz hx) eq
  exact ⟨(q.den : ZMod p)⁻¹ * q.num, by rw [mul_smul, eq, inv_smul_smul₀ hd]⟩

/-- Every separating family must be large enough at each prime. -/
theorem maxRank_le [Finite A] (π : ℚ →+ T) (hπ : Function.Surjective π)
    {r : Fin k → A →+ T} (hr : Separates r) : maxRank A ≤ k := by
  apply Finset.sup_le_iff.mpr
  intro p hp
  haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  obtain ⟨x, hx⟩ := torsion_generator (p := p) π hπ
  haveI := FiniteDimensional.of_surjective (LinearMap.toSpanSingleton (ZMod p) _ x) hx
  let f := LinearMap.pi (fun j => restrict p (r j))
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun y hy => ?_
    exact Subtype.ext (hr y fun j => (restrict_zero p (r j) y).mp (congrFun hy j))
  apply (LinearMap.finrank_le_finrank_of_injective hi).trans
  rw [finrank_pi_fintype]
  exact (Finset.sum_le_sum (fun _ _ => finrank_le_one x hx)).trans (by simp)

theorem exists_mixed_iff [Fintype ι] [Finite A] (π : ℚ →+ T) (hπ : Function.Surjective π)
    (r : ι → A →+ T) (hr : Separates r) :
    (∃ c : Fin k → ι → ℤ, Separates (mix r c)) ↔ maxRank A ≤ k :=
  ⟨fun ⟨_, h⟩ => maxRank_le π hπ h, exists_mixed r hr⟩

/-- Take D to be the dyadic rationals and A to be the remaining finite subgroup
after any readings already available have been required to vanish. -/
theorem subgroup_minimum [Fintype ι] (D : AddSubgroup ℚ) (A : AddSubgroup (ι → ℚ ⧸ D))
    [Finite A] :
    IsLeast {k : ℕ | ∃ c : Fin k → ι → ℤ, ∀ x ∈ A,
      (∀ j, ∑ i, c j i • x i = 0) → x = 0} (maxRank A) := by
  let r : ι → A →+ ℚ ⧸ D := fun i =>
    { toFun := fun x => x.val i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Separates r := fun _ h => Subtype.ext (funext h)
  constructor
  · obtain ⟨c, hc⟩ := exists_mixed r hr (le_refl (maxRank A))
    exact ⟨c, fun x hx hz => congrArg Subtype.val (hc ⟨x, hx⟩ hz)⟩
  · rintro k ⟨c, hc⟩
    apply maxRank_le (QuotientAddGroup.mk' D) (QuotientAddGroup.mk'_surjective D) (r := mix r c)
    exact fun x hz => Subtype.ext (hc x x.property hz)

end Max.Arithmetic.SeparatingReadings
