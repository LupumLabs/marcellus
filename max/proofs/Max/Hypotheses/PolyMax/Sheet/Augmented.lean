import Max.Hypotheses.PolyMax.Sheet.Anchored
import Max.Hypotheses.PolyMax.Sheet.Relative
import Max.Hypotheses.PolyMax.Sheet.Relative.Count
import Max.Hypotheses.PolyMax.Sheet.Soft

/-! # Counting simple roots simultaneously on the anchored sheets

Changing only the anchor strength avoids zero total charge on every
sheet. This allows the same softening to produce one simple zero near
each pole and one at infinity on each sheet.
-/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

universe u

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}

theorem charges_ne (hq : ∀ i, q i ≠ 0) (s : Signs n) (i : Fin n) :
    charges q s i ≠ 0 := mul_ne_zero (polarity_ne _) (hq i)

private theorem vary (q : Fin n → ℝ) (s : Anchored j) (t : ℝ) :
    charges (q + Pi.single j t) s = charges q s + Pi.single j t := by
  funext i
  by_cases h : i = j <;> simp [charges,polarity,h,s.property]

private theorem shift (q : Fin n → ℝ) (s : Anchored j) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∑ i, charges (q + Pi.single j t) s i ≠ 0 := by
  have ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (∑ i, charges q s i) + t ≠ 0 := by
    by_cases h : (∑ i, charges q s i) = 0
    · rw [h]
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [zero_add]
      exact ht
    exact ((continuousAt_const.add continuousAt_id).eventually_ne
      (show (∑ i, charges q s i) + (0 : ℝ) ≠ 0 by rwa [add_zero])).filter_mono nhdsWithin_le_nhds
  simpa [vary,Finset.sum_add_distrib,Pi.single_apply] using ne

variable {ι : Type} [Fintype ι] {mask : ι → Anchored j} {k : ℕ}

/-- A count for arbitrary simple lifted roots with masks in a given family. -/
def LiftedBound (mask : ι → Anchored j) (k : ℕ) : Prop :=
  ∀ (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ), 0 < t →
    ∀ {K : Type u} [Fintype K] (s : K → ι) (y : K → Space),
    let z := fun a => Relative.lift p j t (mask (s a)).val (y a)
    Function.Injective z → (∀ a, Relative.system p q j t (z a) = 0) →
    (∀ a, Function.Bijective (fderiv ℝ (Relative.system p q j t) (z a))) →
    Fintype.card K ≤ k

section

variable {J : ι → Type u} [∀ i, Fintype (J i)] {x : ∀ s, J s → Space}

private theorem nonneutral (distinctMasks : Function.Injective mask) (bound : LiftedBound.{u} mask k)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : ∀ s, ∑ i, charges q (mask s) i ≠ 0)
    (inj : ∀ s, Function.Injective (x s))
    (reg : ∀ (s : ι) a, Nondegenerate p (charges q (mask s)) (x s a)) :
    (∑ s, Fintype.card (J s)) + Fintype.card ι * (n+1) ≤ k := by
  have all := eventually_all.mpr fun s =>
    Soft.augment hp (charges_ne hq _) (mass s) j (inj s) (reg s)
  obtain ⟨t,ok,ht⟩ := (all.and self_mem_nhdsWithin).exists
  have pos : 0 < t := ht
  choose y distinct root using ok
  let K (s : ι) := J s ⊕ Option (Fin n)
  let z (a : Σ s, K s) := Relative.lift p j t (mask a.1).val (y a.1 a.2)
  have unique : Function.Injective z := by
    rintro ⟨s,a⟩ ⟨u,b⟩ eq
    obtain ⟨he,hx⟩ := Relative.recover pos (mask s).property (mask u).property eq
    obtain rfl : s = u := distinctMasks (Subtype.ext he)
    exact congrArg (Sigma.mk s) (distinct s hx)
  have hit (a : Σ s, K s) :=
    Relative.simple pos (mask a.1).property (root a.1 a.2).1 (root a.1 a.2).2
  have le := bound p q t pos (K := Σ s, K s) Sigma.fst (fun a => y a.1 a.2)
    unique (fun a => (hit a).1) (fun a => (hit a).2)
  change Fintype.card (Σ s, K s) ≤ k at le
  rwa [Fintype.card_sigma,show (∑ s, Fintype.card (K s)) =
    (∑ s, Fintype.card (J s)) + Fintype.card ι * (n+1) by
      simp [K,Finset.sum_add_distrib]] at le

theorem regular_slots (distinctMasks : Function.Injective mask) (bound : LiftedBound.{u} mask k)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inj : ∀ s, Function.Injective (x s))
    (reg : ∀ (s : ι) a, Nondegenerate p (charges q (mask s)) (x s a)) :
    (∑ s, Fintype.card (J s)) + Fintype.card ι * (n+1) ≤ k := by
  have lim (r : Fin n → ℝ) : Tendsto (fun t => r + Pi.single j t) (𝓝 (0 : ℝ)) (𝓝 r) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : i = j
    · simpa [hi] using (tendsto_const_nhds (x := r j)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    simp [hi]
  have active := eventually_all.mpr fun i => (tendsto_pi_nhds.mp (lim q) i).eventually_ne (hq i)
  have near (s : ι) : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ y : J s → Space, Function.Injective y ∧
        ∀ a, Nondegenerate p (charges (q + Pi.single j t) (mask s)) (y a) := by
    choose g base cont root using fun a => regular_branch (reg s a)
    have unique := eventually_injective_family cont (by simpa only [base] using inj s)
    have move := (tendsto_const_nhds.prodMk_nhds (lim (charges q (mask s)))).eventually
      (unique.and (eventually_all.mpr root))
    filter_upwards [move] with t ht
    rw [vary]
    exact ⟨_,ht.1,ht.2⟩
  obtain ⟨t,live,act,h⟩ := ((eventually_all.mpr (fun i => shift q (mask i))).and
    ((active.and (eventually_all.mpr near)).filter_mono nhdsWithin_le_nhds)).exists
  choose y distinct root using h
  exact nonneutral distinctMasks bound hp act live distinct root

end

theorem all_lifted (j : Fin n) : LiftedBound.{u} (id : Anchored j → Anchored j)
    (Bidegree.budget (Relative.degrees j) 4) := by
  intro p q t _ K _ s y _ inj roots simple
  exact Relative.count inj roots simple

variable {J : Anchored j → Type*} [∀ s, Fintype (J s)]
    {x : ∀ s, J s → Space}

theorem anchored_regular (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (inj : ∀ s, Function.Injective (x s))
    (reg : ∀ (s : Anchored j) a, Nondegenerate p (charges q s) (x s a)) :
    (∑ s, Fintype.card (J s)) + Fintype.card (Anchored j) * (n+1) ≤
      Bidegree.budget (Relative.degrees j) 4 := by
  exact regular_slots Function.injective_id (all_lifted j) hp hq inj reg

end
end Max.Hypotheses.PolyMax.Sheet
