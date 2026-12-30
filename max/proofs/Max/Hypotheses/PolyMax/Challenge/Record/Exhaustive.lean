import Max.Hypotheses.PolyMax.Challenge.Record.Connection
import Max.Hypotheses.PolyMax.Challenge.Record.Transfer
import Max.Hypotheses.PolyMax.Challenge.Stability

/-! # Retaining an entire component and the exact count over the integers

Continue each of the listed roots. Joint stability protects against
new ones, including escapes from infinity or the poles. The two
integer dilations then transport the full set.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
    {j : Fin n} {δ τ : ℝ} {y : Fin m → Space}

/-- The same labels work at every equilibrium. -/
structure Exhaustive [NeZero n] (δ τ : ℝ) (p : Fin n → Space) (q : Fin n → ℝ)
    (i j : Fin n) (y : Fin m → Space) : Prop extends Selection δ τ p q i j y where
  all : range y = {x | Equilibrium p q x}

theorem Exhaustive.smul [NeZero n] (h : Exhaustive δ τ p q i j y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Exhaustive δ τ (a • p) (b • q) i j (a • y) := by
  refine ⟨h.toSelection.smul ha hb,?_⟩
  rw [Realization.dilate_equilibria ha hb.ne',← h.all]
  exact range_comp (fun x : Space => a • x) y

theorem Exhaustive.equilibria_eq [NeZero n] (h : Exhaustive δ τ p q i j y) :
    equilibria q p = range y := by
  rw [h.all]
  ext x
  exact mem_iff

theorem Exhaustive.count [NeZero n] (h : Exhaustive δ τ p q i j y) :
    (equilibria q p).encard = m := by
  rw [h.equilibria_eq,← Set.image_univ,h.injective.encard_image,Set.encard_univ]
  simp

/-- Retain an entire connected selection under joint perturbations
before choosing integer approximations. -/
theorem eventually_exhaustive [NeZero n] (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (total : (∑ k, q k) ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (fin : {x | Equilibrium p q x}.Finite) (size : {x | Equilibrium p q x}.ncard = m)
    (pairs : ∀ x, Equilibrium p q x → Pair δ p q x i j)
    {U : Set Space} (op : IsOpen U) (con : IsPreconnected U)
    (sub : {x | Equilibrium p q x} ⊆ U)
    (stable : ∀ᶠ z in 𝓝 (p,q), U ⊆ smallField z.1 z.2 τ) :
    ∀ᶠ z in 𝓝 (p,q), ∃ v : Fin m → Space, Exhaustive δ τ z.1 z.2 i j v := by
  letI := fin.fintype
  let e := (Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard _).trans size)).symm
  let v := fun k => (e k).val
  have inj : Function.Injective v := Subtype.val_injective.comp e.injective
  have near := persist_selection inj (fun k => reg _ (e k).property)
    (fun k => pairs _ (e k).property) op con
    (range_subset_iff.mpr fun k => sub (e k).property) stable
  have exact' := joint_stability hp hq total reg op sub
  filter_upwards [near,exact'] with z ⟨w,sel⟩ ⟨finite,card,_⟩
  have full : Exhaustive δ τ z.1 z.2 i j w := by
    refine ⟨sel,(finite_range w).eq_of_subset_of_encard_le
      (range_subset_iff.mpr fun k => (sel.roots k).1) ?_⟩
    rw [← finite.cast_ncard_eq,card,size]
    simpa using sel.injective.encard_range
  exact ⟨w,full⟩

theorem integral_exhaustive [NeZero n] (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (total : (∑ k, q k) ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (fin : {x | Equilibrium p q x}.Finite) (size : {x | Equilibrium p q x}.ncard = m)
    (pairs : ∀ x, Equilibrium p q x → Pair δ p q x i j)
    {U : Set Space} (op : IsOpen U) (con : IsPreconnected U)
    (sub : {x | Equilibrium p q x} ⊆ U)
    (stable : ∀ᶠ z in 𝓝 (p,q), U ⊆ smallField z.1 z.2 τ) (h : ℕ) :
    ∃ (a : Fin n → Space) (r : Fin n → ℝ) (v : Fin m → Space),
      Integral h a r ∧ Exhaustive δ τ a r i j v := by
  have near := eventually_exhaustive hp hq total reg fin size pairs op con sub stable
  obtain ⟨z,⟨a,b,ha,hb,int⟩,w,full⟩ :=
    ((frequently_integral h (NeZero.pos n) p q).and_eventually near).exists
  exact ⟨_,_,_,int,full.smul ha hb⟩

/-- The complete count plus one can be imposed with integral data. -/
theorem one_more (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (total : (∑ j, q j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (i : Fin n) (h : ℕ) (ang : 0 < δ) (low : 0 < τ)
    (size : {x | Equilibrium p q x}.ncard = m) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ) (v : Fin (m+1) → Space),
      Integral h a r ∧ Exhaustive δ τ a r 0 i.succ v := by
  let e : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨t,sep⟩ := (exact_connected hp hq (.inl total) reg i he ang low).exists
  obtain ⟨s,ok,U,op,con,sub,stable⟩ := sep.exists
  have mass : (∑ k, split q i t k) ≠ 0 := (split_sum q i t).trans_ne total
  exact integral_exhaustive ok.sites ok.active mass ok.regular ok.finite
    (ok.count.trans (congrArg (· + 1) size)) ok.pair op con sub stable h

end
end Max.Hypotheses.PolyMax.Challenge.Record
