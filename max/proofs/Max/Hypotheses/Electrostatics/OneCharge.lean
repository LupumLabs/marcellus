import Max.Hypotheses.Electrostatics.PositiveStability
import Max.Hypotheses.Electrostatics.MomentRegularity

/-! # Comparing two endpoints on one charge line

Protect the entire depleted count before making the final perturbation.
Only a selected finite family has to persist inside the rich cluster.
-/

namespace Max.Hypotheses.Electrostatics.OneCharge

set_option autoImplicit false
noncomputable section
open Filter Topology

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {S : Set V} {R L : ℕ}

def Morse (p : ι → V) (q : ι → ℝ) : Prop :=
  ∀ x, Equilibrium p q x → Nondegenerate p q x

def Normalized (q : ι → ℝ) : Prop := (∀ i, 0 < q i) ∧ ∑ i, q i = 1

/-- A lower bound with witnesses. Other roots can be singular. -/
def Selected (p : ι → V) (q : ι → ℝ) (S : Set V) (R : ℕ) : Prop :=
  ∃ f : Fin R → V, Function.Injective f ∧ ∀ i, f i ∈ S ∧ Nondegenerate p q (f i)

/-- The cluster and its complement count each pole-free zero once. -/
private theorem split_count (finite : {x | Equilibrium p q x}.Finite) (S : Set V) :
    {x ∈ S | Equilibrium p q x}.ncard + {x ∈ Sᶜ | Equilibrium p q x}.ncard =
      {x | Equilibrium p q x}.ncard := by
  have eq : {x ∈ S | Equilibrium p q x} ∪ {x ∈ Sᶜ | Equilibrium p q x} =
      {x | Equilibrium p q x} := by
    ext x
    simp only [Set.mem_union, Set.mem_setOf, Set.mem_compl_iff]
    tauto
  have dis : Disjoint {x ∈ S | Equilibrium p q x} {x ∈ Sᶜ | Equilibrium p q x} :=
    Set.disjoint_left.mpr fun _ h h' => h'.1 h.1
  rw [← Set.ncard_union_eq dis (finite.subset fun _ h => h.2)
    (finite.subset fun _ h => h.2), eq]

variable [FiniteDimensional ℝ V]

theorem Selected.persist (h : Selected p q S R) (hs : IsOpen S) :
    ∀ᶠ r in 𝓝 q, Selected p r S R := by
  haveI := FiniteDimensional.complete ℝ V
  obtain ⟨f, inj, roots⟩ := h
  choose g base cont reg _ using fun i =>
    JetPersistence.persistence_unique_at (F := field p) (p := q)
      (contDiffAt_uncurry_field (roots i).2.1.1) (roots i).2.1.2 (roots i).2.2
  have sep := ExteriorStability.separate cont (by simpa only [base] using inj)
  have keep : ∀ᶠ r in 𝓝 q, ∀ i, g i r ∈ S ∧ Nondegenerate p r (g i r) := by
    apply eventually_all.mpr
    intro i
    have mem : g i q ∈ S := (base i).symm ▸ (roots i).1
    have away : ∀ᶠ r in 𝓝 q, ∀ j, g i r ≠ p j :=
      eventually_all.mpr fun j => (cont i).eventually_ne (by rw [base]; exact (roots i).2.1.1 j)
    filter_upwards [(cont i).eventually (hs.eventually_mem mem), away, reg i] with r hr ha he
    exact ⟨hr, ⟨ha, he.1⟩, he.2⟩
  filter_upwards [sep, keep] with r hr hk
  exact ⟨fun i => g i r, hr, hk⟩

variable [DecidableEq ι]

def decrement (j : ι) (δ : ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  if i = j then (1 - δ) * q i else q i

theorem mass (j : ι) (δ : ℝ) (q : ι → ℝ) :
    ∑ i, decrement j δ q i = (∑ i, q i) - δ * q j := by
  have eq (i) : decrement j δ q i = q i - if i = j then δ * q i else 0 := by
    unfold decrement
    split <;> ring
  simp_rw [eq, Finset.sum_sub_distrib]
  simp

omit [Fintype ι] in
theorem positive (j : ι) {δ : ℝ} (small : δ < 1) (hq : ∀ i, 0 < q i) :
    ∀ i, 0 < decrement j δ q i := by
  intro i
  unfold decrement
  split
  · exact mul_pos (sub_pos.mpr small) (hq i)
  exact hq i

omit [Fintype ι] in
theorem continuous_decrement (j : ι) : Continuous (Function.uncurry (decrement j)) := by
  apply continuous_pi
  intro i
  by_cases h : i = j <;> simp [Function.uncurry, decrement, h] <;> fun_prop

omit [Fintype ι] in
theorem at_zero (j : ι) (q : ι → ℝ) : decrement j 0 q = q := by
  ext i
  simp [decrement]

variable [Nonempty ι]

/-- Even retuning the starting weights cannot give a jump if their limit
is positive and Morse. The neighborhood works for all labels at once. -/
theorem no_jump (distinct : Function.Injective p) (hq : ∀ i, 0 < q i) (regular : Morse p q) :
    ∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 (0, q), ∀ j, Morse p z.2 ∧ Morse p (decrement j z.1 z.2) ∧
      {x | Equilibrium p (decrement j z.1 z.2) x}.ncard = {x | Equilibrium p z.2 x}.ncard := by
  have stable := (positive_exact_count distinct hq regular).2
  apply eventually_all.mpr
  intro j
  have hd : Tendsto (Function.uncurry (decrement j)) (𝓝 (0, q)) (𝓝 q) := by
    simpa only [Function.uncurry_apply_pair, at_zero] using (continuous_decrement j).tendsto (0, q)
  filter_upwards [continuous_snd.continuousAt.eventually stable, hd.eventually stable]
    with z before after
  exact ⟨before.2.2, after.2.2, after.2.1.trans before.2.1.symm⟩

omit [DecidableEq ι] in
/-- No spanning or spherical hypothesis is needed on the support. -/
theorem normalized_morse (p : ι → V) (hq : Normalized q) :
    ∃ᶠ r in 𝓝 q, Normalized r ∧ Morse p r := by
  have pos : ∀ᶠ r in 𝓝 q, ∀ i, 0 < r i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hq.1 i))
  apply ((SpherePolynomial.regular_unit_mass p hq.2).and_eventually pos).mono
  rintro r ⟨⟨mass, reg⟩, hr⟩
  refine ⟨⟨hr, mass⟩, fun x he => reg x he ?_⟩
  exact (Finset.sum_pos (fun i _ => div_pos (hr i) (pow_pos (dist_pos.mpr (he.1 i)) 3))
    Finset.univ_nonempty).ne'

/-- Fix the sites and label before the decrement. The last perturbation
preserves the depleted count and the selected rich roots. -/
theorem assemble (distinct : Function.Injective p) (hq : ∀ i, 0 < q i)
    (hs : IsOpen S) (inside : ∀ x ∈ Sᶜ, Equilibrium p q x → x ∈ interior Sᶜ)
    (outside : ∀ x ∈ Sᶜ, Equilibrium p q x → Nondegenerate p q x)
    (rich : ∃ᶠ r in 𝓝 q, Normalized r ∧ Selected p r S R)
    (j : ι) (depleted : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ x ∈ S, Equilibrium p (decrement j δ q) x → Nondegenerate p (decrement j δ q) x) ∧
      {x ∈ S | Equilibrium p (decrement j δ q) x}.ncard ≤ L) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ r, Normalized r ∧ Morse p r ∧
      (∀ i, 0 < decrement j δ r i) ∧ Morse p (decrement j δ r) ∧
      {x | Equilibrium p (decrement j δ r) x}.ncard + R ≤
        {x | Equilibrium p r x}.ncard + L := by
  have ext := (positive_exact_count_on_closed distinct hq hs.isClosed_compl inside outside).2
  have hc : Tendsto (fun δ => decrement j δ q) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    have h : Continuous (fun δ => decrement j δ q) :=
      (continuous_decrement j).comp (continuous_id.prodMk continuous_const)
    simpa only [at_zero] using
      (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [depleted, hc.eventually ext, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with δ hd he hδ
  have regular : Morse p (decrement j δ q) := by
    intro x hx
    by_cases h : x ∈ S
    · exact hd.1 x h hx
    exact (he.2.2 x h hx).2
  obtain ⟨fin, stable⟩ := positive_exact_count distinct (positive j hδ hq) regular
  have update : Continuous (decrement j δ) :=
    (continuous_decrement j).comp (continuous_const.prodMk continuous_id)
  have protect := ext.and ((update.tendsto q).eventually stable)
  obtain ⟨r, ⟨norm, sel⟩, near⟩ := (rich.and_eventually protect.eventually_nhds).exists
  obtain ⟨s, ⟨normalized, regular⟩, ⟨outer, after⟩, f, inj, roots⟩ :=
    ((normalized_morse p norm).and_eventually (near.and (sel.persist hs))).exists
  refine ⟨s, normalized, regular, positive j hδ normalized.1, after.2.2, ?_⟩
  have full := (positive_exact_count distinct normalized.1 regular).1
  have lower : R ≤ {x ∈ S | Equilibrium p s x}.ncard := by
    have sub : Set.range f ⊆ {x ∈ S | Equilibrium p s x} := by
      rintro _ ⟨i, rfl⟩
      exact ⟨(roots i).1, (roots i).2.1⟩
    simpa only [Set.ncard_range_of_injective inj, Nat.card_fin] using
      Set.ncard_le_ncard sub (full.subset fun _ h => h.2)
  rw [after.2.1, ← split_count fin S, ← split_count full S, outer.2.1, he.2.1]
  have upper := hd.2
  omega

end
end Max.Hypotheses.Electrostatics.OneCharge
