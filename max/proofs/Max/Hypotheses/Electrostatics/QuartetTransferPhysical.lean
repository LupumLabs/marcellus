import Max.Hypotheses.Electrostatics.QuartetContact
import Max.Hypotheses.Electrostatics.QuartetGeometry
import Max.Hypotheses.Electrostatics.QuartetTransfer

/-! # From a grouped contact to frozen physical pairs

The complex samples need not be physical. Variation on the physical
set implies injectivity along the samples. Preserving the original
frozen equations is needed only to identify the numerical constants.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false

open Filter Module Finset

variable {I ι κ E : Type*} {W : ℕ → I → ℂ} {vary : I → I → Prop}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : I → E} {q : I → ℝ} {S : Set E} {o : E}

def Varies (S : Set E) (p : I → E) (q : I → ℝ) (o : E) (i j : I) : Prop :=
  ∃ x ∈ S, weight p q x i / weight p q x j ≠ weight p q o i / weight p q o j

omit [InnerProductSpace ℝ E] in
theorem physical_ratio (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ho : o ∈ S) (away : ∀ x ∈ S, ∀ i, x ≠ p i) {i j : I} (ij : i ≠ j)
    (fixed : ¬Varies S p q o i j) :
    FixedRatio S (p j) (p i) ((dist o (p i) / dist o (p j)) ^ 2) := by
  unfold Varies at fixed
  push Not at fixed
  exact FixedRatio.of_weight (hp.ne ij.symm) (hq j) (hq i) ho
    (fun x hx => ⟨away x hx j, away x hx i⟩) fixed

theorem no_fixed_triple [FiniteDimensional ℝ E] (dim : finrank ℝ E = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ho : o ∈ S) (away : ∀ x ∈ S, ∀ i, x ≠ p i) (inf : S.Infinite)
    (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T)) :
    NoFixedTriple (Varies S p q o) := by
  intro i j k ik jk ij
  by_contra! bad
  exact escape (triple_locus dim (hp.ne ik.symm) (hp.ne jk.symm) (hp.ne ij) inf
    (physical_ratio hp hq ho away ik bad.1).law (physical_ratio hp hq ho away jk bad.2).law)

omit [InnerProductSpace ℝ E] in
/-- The frozen equations, when included in the lift, also identify the
local constant with the real ratio on the whole physical set. -/
theorem Avoids.value (h : Avoids (Varies S p q o) W)
    (keep : ∀ i j, ¬Varies S p q o i j → ∀ᶠ n in atTop,
      W n i / W n j = ((weight p q o i / weight p q o j : ℝ) : ℂ))
    {i j : I} {r : ℂ} (tail : ∀ᶠ n in atTop, W n i / W n j = r) :
    ∀ x ∈ S, ((weight p q x i / weight p q x j : ℝ) : ℂ) = r := by
  have fixed := h.transfer tail
  obtain ⟨_, h₁, h₂⟩ := ((keep i j fixed).and tail).exists
  intro x hx
  unfold Varies at fixed
  push Not at fixed
  rw [fixed x hx]
  exact h₁.symm.trans h₂

variable [Fintype ι] {α b : ι → ℂ} {e : ι → I} {Z U : ℕ → ι → ℂ}

/-- Both the physical constancy decision and the value on the complex
tail are retained, without identifying the two values by continuity. -/
def FrozenBlock (vary : I → I → Prop) (W : ℕ → I → ℂ) (e : ι → I) (α b : ι → ℂ) : Prop :=
  ∃ x, Doubletons α x ∧ ∀ i j, x i = x j → ¬vary (e i) (e j) ∧
    ∀ᶠ n in atTop, W n (e i) / W n (e j) = b i / b j

theorem GroupedTail.freeze (h : GroupedTail atTop α Z U)
    (card : Fintype.card ι = 4) (inj : Function.Injective e)
    (no : NoFixedTriple vary) (avoid : Avoids vary W)
    (ne : ∀ᶠ n in atTop, ∀ i, W n (e i) ≠ 0)
    (F : ℕ → ℂ → ℂ → ℂ)
    (chart : ∀ᶠ n in atTop, ∀ i, W n (e i) = b i * F n (Z n i) (U n i)) :
    FrozenBlock vary W e α b := by
  classical
  obtain ⟨x, shape, tail⟩ := h
  have ratio (i j) (eq : x i = x j) : ∀ᶠ n in atTop, W n (e i) / W n (e j) = b i / b j := by
    filter_upwards [ne, chart, tail] with n nz hw ht
    obtain ⟨c, hc⟩ := ht.1
    have same : Z n i = Z n j := by simp only [hc, Pi.smul_apply, eq]
    have hn := nz j
    rw [hw] at hn
    rw [hw, hw, same, ht.2 i j eq, mul_div_mul_right _ _ (right_ne_zero_of_mul hn)]
  refine ⟨x, shape.resolve_left ?_, fun i j eq => ⟨avoid.transfer (ratio i j eq), ratio i j eq⟩⟩
  intro zero
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.mp
    (show 1 < (univ.erase k).card by simp [card])
  have bad := no (e i) (e j) (e k) (inj.ne (mem_erase.mp hi).1) (inj.ne (mem_erase.mp hj).1)
    (inj.ne ij)
  exact bad.elim (avoid.transfer (ratio i k (by rw [zero]; rfl)))
    (avoid.transfer (ratio j k (by rw [zero]; rfl)))

theorem FrozenBlock.partner (h : FrozenBlock vary W e α b) (i : ι) :
    ∃ j, j ≠ i ∧ ¬vary (e j) (e i) ∧ ¬vary (e i) (e j) := by
  classical
  obtain ⟨x, hx, fixed⟩ := h
  have mem : i ∈ fiber x (x i) := by simp [fiber]
  have one : ((fiber x (x i)).erase i).card = 1 := by
    rw [card_erase_of_mem mem, (hx.pair i).1]
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((fiber x (x i)).erase i).card by omega)
  obtain ⟨ne, hj⟩ := mem_erase.mp hj
  have eq := (mem_filter.mp hj).2
  exact ⟨j, ne, (fixed j i eq).1, (fixed i j eq.symm).1⟩

theorem FrozenBlock.coplanar [FiniteDimensional ℝ E] (dim : finrank ℝ E = 3)
    (h : FrozenBlock (Varies S p q o) W e α b) (inj : Function.Injective e)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ho : o ∈ S) (away : ∀ x ∈ S, ∀ i, x ≠ p i) (inf : S.Infinite)
    (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T)) :
    Coplanar ℝ (Set.range (p ∘ e)) := by
  classical
  obtain ⟨x, shape, fixed⟩ := h
  obtain ⟨i, hi⟩ := shape.zero
  obtain ⟨j, _, values⟩ := shape.values
  obtain ⟨a, a', aa', pair₁⟩ := card_eq_two.mp (shape.pair i).1
  obtain ⟨b, b', bb', pair₂⟩ := card_eq_two.mp (shape.pair j).1
  have same {a b i} (eq : fiber x (x i) = {a, b}) : x b = x a := by
    have ha : a ∈ fiber x (x i) := by rw [eq]; simp
    have hb : b ∈ fiber x (x i) := by rw [eq]; simp
    exact (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm
  have first := physical_ratio hp hq ho away (inj.ne aa'.symm) (fixed a' a (same pair₁)).1
  have second := physical_ratio hp hq ho away (inj.ne bb'.symm) (fixed b' b (same pair₂)).1
  apply (FixedRatio.coplanar dim inf escape first second).subset
  rintro _ ⟨k, rfl⟩
  have mem : k ∈ fiber x (x i) ∪ fiber x (x j) := by simpa [fiber, hi] using values k
  rw [pair₁, pair₂] at mem
  simp only [mem_union, mem_insert, mem_singleton] at mem
  rcases mem with (rfl | rfl) | (rfl | rfl) <;> simp

/-- With no frozen triple, existence of a partner at each label gives
a unique fixed-point-free involution on the entire label set. -/
theorem NoFixedTriple.matching (no : NoFixedTriple vary)
    (every : ∀ i, ∃ j, j ≠ i ∧ ¬vary j i ∧ ¬vary i j) :
    ∃! σ : I → I, Function.Involutive σ ∧ ∀ i, σ i ≠ i ∧ ¬vary (σ i) i := by
  choose σ ne fwd rev using every
  have unique (i j) (ji : j ≠ i) (fixed : ¬vary j i) : j = σ i := by
    by_contra e
    exact (no j (σ i) i ji (ne i) e).elim fixed (fwd i)
  exact ⟨σ, ⟨fun i => (unique (σ i) i (ne i).symm (rev i)).symm, fun i => ⟨ne i, fwd i⟩⟩,
    fun τ h => funext fun i => unique i (τ i) (h.2 i).1 (h.2 i).2⟩

variable [Fintype κ] {β r : κ → ℂ} {Y : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {V : ℕ → κ → ℂ} {t : ℕ → ℂ}

/-- The missing block has base weights b = u₀ and relative factor U.
The surviving block has base weights r and correction Y(U). The
equivalence records the original labels. -/
theorem transfer (labels : ι ⊕ κ ≃ I)
    (size : Fintype.card ι = 4) (size' : Fintype.card κ = 4)
    (left : GroupedTail atTop α Z U) (right : GroupedTail atTop β (Y ∘ U) V)
    (no : NoFixedTriple vary) (avoid : Avoids vary W)
    (ne : ∀ᶠ n in atTop, ∀ i, W n i ≠ 0)
    (missing : ∀ᶠ n in atTop, ∀ i, W n (labels (.inl i)) = t n ^ 3 * b i * U n i)
    (surviving : ∀ᶠ n in atTop, ∀ j, W n (labels (.inr j)) = r j * (1 + t n ^ 3 * Y (U n) j)) :
    FrozenBlock vary W (labels ∘ Sum.inl) α b ∧ FrozenBlock vary W (labels ∘ Sum.inr) β r ∧
      ∃! σ : I → I, Function.Involutive σ ∧ ∀ i, σ i ≠ i ∧ ¬vary (σ i) i := by
  have first : FrozenBlock vary W (labels ∘ Sum.inl) α b := by
    apply left.freeze size (labels.injective.comp Sum.inl_injective) no avoid
      (ne.mono fun _ hn i => hn _) (fun n _ u => t n ^ 3 * u)
    filter_upwards [missing] with n hn
    intro i
    rw [Function.comp_apply, hn]
    ring
  have second : FrozenBlock vary W (labels ∘ Sum.inr) β r := by
    apply right.freeze size' (labels.injective.comp Sum.inr_injective) no avoid
      (ne.mono fun _ hn i => hn _) (fun n z _ => 1 + t n ^ 3 * z)
    exact surviving
  refine ⟨first, second, no.matching ?_⟩
  intro i
  obtain ⟨j | j, rfl⟩ := labels.surjective i
  · obtain ⟨k, ne, fwd, rev⟩ := first.partner j
    exact ⟨labels (.inl k), labels.injective.ne (Sum.inl_injective.ne ne), fwd, rev⟩
  obtain ⟨k, ne, fwd, rev⟩ := second.partner j
  exact ⟨labels (.inr k), labels.injective.ne (Sum.inr_injective.ne ne), fwd, rev⟩

/-- On the physical set the two quartets are coplanar separately.
The matching is unique on all eight labels. The scale factors use a
physical sample o, so no real limit of the complex sequence is required. -/
theorem physical_transfer [FiniteDimensional ℝ E] (dim : finrank ℝ E = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ho : o ∈ S) (away : ∀ x ∈ S, ∀ i, x ≠ p i) (inf : S.Infinite)
    (escape : ¬∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T))
    (labels : ι ⊕ κ ≃ I) (size : Fintype.card ι = 4) (size' : Fintype.card κ = 4)
    (left : GroupedTail atTop α Z U) (right : GroupedTail atTop β (Y ∘ U) V)
    (avoid : Avoids (Varies S p q o) W) (ne : ∀ᶠ n in atTop, ∀ i, W n i ≠ 0)
    (missing : ∀ᶠ n in atTop, ∀ i, W n (labels (.inl i)) = t n ^ 3 * b i * U n i)
    (surviving : ∀ᶠ n in atTop, ∀ j, W n (labels (.inr j)) = r j * (1 + t n ^ 3 * Y (U n) j)) :
    Coplanar ℝ (Set.range (p ∘ labels ∘ Sum.inl)) ∧
      Coplanar ℝ (Set.range (p ∘ labels ∘ Sum.inr)) ∧
      ∃! σ : I → I, Function.Involutive σ ∧ ∀ i, σ i ≠ i ∧
        (∀ x ∈ S, weight p q x (σ i) / weight p q x i = weight p q o (σ i) / weight p q o i) ∧
        FixedRatio S (p i) (p (σ i)) ((dist o (p (σ i)) / dist o (p i)) ^ 2) := by
  have no := no_fixed_triple dim hp hq ho away inf escape
  obtain ⟨l, r, σ, ⟨inv, frozen⟩, unique⟩ :=
    transfer labels size size' left right no avoid ne missing surviving
  refine ⟨l.coplanar dim (labels.injective.comp Sum.inl_injective) hp hq ho away inf escape,
    r.coplanar dim (labels.injective.comp Sum.inr_injective) hp hq ho away inf escape,
    σ, ⟨inv, ?_⟩, ?_⟩
  · intro i
    obtain ⟨hi, fixed⟩ := frozen i
    refine ⟨hi, ?_, physical_ratio hp hq ho away hi fixed⟩
    exact fun x hx => Classical.byContradiction fun ne => fixed ⟨x, hx, ne⟩
  · intro τ ht
    refine unique τ ⟨ht.1, fun i => ⟨(ht.2 i).1, ?_⟩⟩
    rintro ⟨x, hx, diff⟩
    exact diff ((ht.2 i).2.1 x hx)

end Max.Hypotheses.Electrostatics.Quartet
