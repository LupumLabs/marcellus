import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Simultaneous avoidance and selection of a quartet

The finite deletion premise concerns actual solutions with a prescribed
ratio near zero. Identifying a separating support of a completed sequence
is a separate input. Only supports obtained this way need be counted.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false

open Filter Topology Finset

variable {ι A : Type*} {vary : ι → ι → Prop} {T : Set A} {w : A → ι → ℂ}
  {W : ℕ → ι → ℂ} {i j : ι}

def Avoids (vary : ι → ι → Prop) (W : ℕ → ι → ℂ) : Prop :=
  ∀ i j, vary i j → Function.Injective (fun n => W n i / W n j)

theorem Avoids.rescale (h : Avoids vary W) {φ : ℕ → ℕ} (inc : StrictMono φ)
    {c : ℕ → ℂ} (ne : ∀ n, c n ≠ 0) :
    Avoids vary (fun n => c n • W (φ n)) := by
  intro i j hv m n eq
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (ne _)] at eq
  exact inc.injective (h i j hv eq)

/-- Two equal ratios on the tail suffice to rule out variation. -/
theorem Avoids.transfer (h : Avoids vary W) {r : ℂ}
    (constant : ∀ᶠ n in atTop, W n i / W n j = r) : ¬ vary i j := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp constant
  intro hv
  exact (Nat.lt_succ_self N).ne (h i j hv ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm))

/-- The forbidden finite set is indexed by ordered pair. The chosen
solution must avoid every varying pair's forbidden levels at once. -/
def FiniteDeletion (T : Set A) (w : A → ι → ℂ) (vary : ι → ι → Prop) : Prop :=
  ∀ i j, vary i j → ∀ F : ι → ι → Set ℂ, (∀ a b, (F a b).Finite) →
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ T, w x i / w x j ≠ 0 ∧ ‖w x i / w x j‖ < ε ∧
      ∀ a b, vary a b → w x a / w x b ∉ F a b

structure Selected (T : Set A) (w : A → ι → ℂ) (vary : ι → ι → Prop)
    (i j : ι) (f : ℕ → A) : Prop where
  mem : ∀ n, f n ∈ T
  ne : ∀ n, w (f n) i / w (f n) j ≠ 0
  limit : Tendsto (fun n => w (f n) i / w (f n) j) atTop (𝓝 0)
  avoids : Avoids vary (w ∘ f)

theorem FiniteDeletion.select (h : FiniteDeletion T w vary) (hv : vary i j) :
    ∃ f, Selected T w vary i j f := by
  have step (n : ℕ) (prev : ∀ m : ℕ, m < n → A) : ∃ x ∈ T, w x i / w x j ≠ 0 ∧
      ‖w x i / w x j‖ < 1 / (n + 1 : ℝ) ∧ ∀ a b, vary a b → ∀ m (hm : m < n),
        w x a / w x b ≠ w (prev m hm) a / w (prev m hm) b := by
    let F (a b : ι) := Set.range fun m : Fin n =>
      w (prev m m.isLt) a / w (prev m m.isLt) b
    obtain ⟨x, hx, ne, small, fresh⟩ := h i j hv F (fun _ _ => Set.finite_range _)
      (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨x, hx, ne, small, fun a b hab m hm eq =>
      fresh a b hab ⟨⟨m, hm⟩, eq.symm⟩⟩
  choose next mem nz small fresh using step
  let f : ℕ → A := Nat.strongRec (motive := fun _ => A) next
  have at_n (n) : f n = next n (fun m _ => f m) := Nat.strongRec_eq _ _
  refine ⟨f, fun n => by rw [at_n]; exact mem _ _, fun n => by rw [at_n]; exact nz _ _, ?_, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    rw [at_n]
    exact (small _ _).le
  intro a b hab
  have ne (n m : ℕ) (hm : m < n) : w (f n) a / w (f n) b ≠ w (f m) a / w (f m) b := by
    rw [at_n n]
    exact fresh n _ a b hab m hm
  intro n m eq
  exact le_antisymm (le_of_not_gt fun lt => ne n m lt eq)
    (le_of_not_gt fun lt => ne m n lt eq.symm)

/-- Among any three labels, the first two ratios with the third as
denominator cannot both be frozen. -/
def NoFixedTriple (vary : ι → ι → Prop) : Prop :=
  ∀ i j k, i ≠ k → j ≠ k → i ≠ j → vary i k ∨ vary j k

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem find_varying (h : NoFixedTriple vary) (B : Finset ι)
    (large : 3 ≤ B.card) (k : ι) (hk : k ∈ B) : ∃ i ∈ B, vary i k := by
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp
    (show 1 < (B.erase k).card by rw [card_erase_of_mem hk]; omega)
  obtain ⟨ik, hi⟩ := mem_erase.mp hi
  obtain ⟨jk, hj⟩ := mem_erase.mp hj
  exact (h i j k ik jk ne).elim (fun hv => ⟨i, hi, hv⟩) fun hv => ⟨j, hj, hv⟩

/-- A section of size five needs another section through each of
its labels. Three such sections cannot fit on eight sites. -/
theorem quartet_of_separation (size : Fintype.card ι = 8) (h : NoFixedTriple vary)
    (Good : Finset ι → Prop)
    (separate : ∀ i j, vary i j → ∃ B, Good B ∧ j ∈ B ∧ i ∉ B)
    (large : ∀ B, Good B → 4 ≤ B.card)
    (meet : ∀ B C, Good B → Good C → B ≠ C → (B ∩ C).card ≤ 2) :
    ∃ B, Good B ∧ B.card = 4 := by
  by_contra! none
  have five (B) (hb : Good B) : 5 ≤ B.card := by
    have := large B hb
    have := none B hb
    omega
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨i, _, hv⟩ := find_varying h univ (by rw [card_univ, size]; decide) k (mem_univ _)
  obtain ⟨B, hb, hk, _⟩ := separate i k hv
  have fiveB := five B hb
  have other (x) (hx : x ∈ B) : ∃ C, Good C ∧ x ∈ C ∧ B ≠ C := by
    obtain ⟨a, ha, hv⟩ := find_varying h B (by omega) x hx
    obtain ⟨C, hc, hx', out⟩ := separate a x hv
    exact ⟨C, hc, hx', fun eq => out (eq ▸ ha)⟩
  obtain ⟨C, hc, _, bc⟩ := other k hk
  have small := meet B C hb hc bc
  obtain ⟨x, hx, out⟩ := exists_mem_notMem_of_card_lt_card
    (show (B ∩ C).card < B.card by omega)
  obtain ⟨D, hd, hx', bd⟩ := other x hx
  have cd : C ≠ D := fun e => out (mem_inter.mpr ⟨hx, e.symm ▸ hx'⟩)
  have cnt := card_union_add_card_inter B C
  have tot := card_union_add_card_inter (B ∪ C) D
  rw [union_inter_distrib_right] at tot
  have overlap := card_union_le (B ∩ D) (C ∩ D)
  have bound := card_le_univ (B ∪ C ∪ D)
  have cap₁ := meet B D hb hd bd
  have cap₂ := meet C D hc hd cd
  have fiveC := five C hc
  have fiveD := five D hd
  omega

/-- The support extractor may pass to a subsequence and record it in
Realizes. The incidence argument retains the witnessing avoiding sequence. -/
theorem FiniteDeletion.quartet (h : FiniteDeletion T w vary)
    (size : Fintype.card ι = 8) (no : NoFixedTriple vary)
    (Full : Finset ι → Prop) (Realizes : (ℕ → A) → Finset ι → Prop)
    (extract : ∀ i j, vary i j → ∀ f, Selected T w vary i j f →
      ∃ B, Full B ∧ Realizes f B ∧ j ∈ B ∧ i ∉ B)
    (large : ∀ B, Full B → 4 ≤ B.card)
    (meet : ∀ B C, Full B → Full C → B ≠ C → (B ∩ C).card ≤ 2) :
    ∃ i j f B, vary i j ∧ Selected T w vary i j f ∧ Full B ∧ Realizes f B ∧
      j ∈ B ∧ i ∉ B ∧ B.card = 4 := by
  let Good (B : Finset ι) := Full B ∧ ∃ i j f, vary i j ∧ Selected T w vary i j f ∧
    Realizes f B ∧ j ∈ B ∧ i ∉ B
  have sep (i j) (hv : vary i j) : ∃ B, Good B ∧ j ∈ B ∧ i ∉ B := by
    obtain ⟨f, hf⟩ := h.select hv
    obtain ⟨B, full, real, inside, outside⟩ := extract i j hv f hf
    exact ⟨B, ⟨full, i, j, f, hv, hf, real, inside, outside⟩, inside, outside⟩
  obtain ⟨B, ⟨full, i, j, f, hv, hf, real, inside, outside⟩, card⟩ :=
    quartet_of_separation size no Good sep (fun B hb => large B hb.1)
      (fun B C hb hc => meet B C hb.1 hc.1)
  exact ⟨i, j, f, B, hv, hf, full, real, inside, outside, card⟩

end Max.Hypotheses.Electrostatics.Quartet
