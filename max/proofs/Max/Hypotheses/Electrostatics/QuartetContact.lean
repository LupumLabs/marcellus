import Max.Hypotheses.Electrostatics.QuartetContraction
import Max.Hypotheses.Electrostatics.QuartetSingular

/-! # Exact grouping on a quartet contact

The coefficient ledger and the coupled equations are inputs. Grouping is
exact on the original converging samples, including singular profiles.
-/

namespace Max.Hypotheses.Electrostatics.Quartet

set_option autoImplicit false
noncomputable section

open Filter Topology

variable {δ ι κ : Type*} {l : Filter δ} [Fintype ι] [Fintype κ]
  {α : ι → ℂ} {β : κ → ℂ} {i₀ : ι} {j₀ : κ}
  {X : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)} {Y : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {U : δ → ι → ℂ} {V : δ → κ → ℂ} {s t : δ → ℂ} {p q : ℂ}

/-- One fixed partition controls both the input and the output of the scalar branch. -/
def GroupedTail (l : Filter δ) (α : ι → ℂ) (Z U : δ → ι → ℂ) : Prop :=
  ∃ x, (x = 0 ∨ Doubletons α x) ∧ ∀ᶠ n in l, (∃ c : ℂ, Z n = c • x) ∧
    ∀ i j, x i = x j → U n i = U n j

omit [Fintype κ] in
private theorem grouped_tail {x : ι → ℂ} (hx : x = 0 ∨ Doubletons α x)
    (law : ∀ᶠ n in l, U n = step p (s n) X (V n))
    (line : ∀ᶠ n in l, ∃ c : ℂ, X (V n) = c • x) :
    GroupedTail l α (X ∘ V) U := by
  refine ⟨x, hx, ?_⟩
  filter_upwards [law, line] with n he hn
  refine ⟨hn, ?_⟩
  obtain ⟨c, hc⟩ := hn
  intro i j hij
  simp only [he, step, hc, Pi.smul_apply, hij]

variable [l.NeBot]

private theorem singular_tail (card : Fintype.card ι = 4) (card' : Fintype.card κ = 4)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (dual : ∀ u v, total α u = 0 → total β v = 0 →
      total α (u * X v) = -total β (v * Y u))
    (ax : ∀ v, total β v = 0 → X v i₀ = 0)
    (ay : ∀ u, total α u = 0 → Y u j₀ = 0)
    (hx : X 1 = 0) (hy : Doubletons β (Y 1))
    (hp : p ≠ 0) (hp' : p ≠ 1) (hp'' : p ≠ 2) (hq : q ≠ 0) (hq' : q ≠ 1)
    (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ n in l, s n ≠ 0)
    (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ n in l, t n ≠ 0)
    (lim : Tendsto U l (𝓝 1))
    (mass : ∀ᶠ n in l, total α (U n) = 0 ∧ total β (V n) = 0)
    (law : ∀ᶠ n in l, U n = step p (s n) X (V n) ∧ V n = step q (t n) Y (U n)) :
    GroupedTail l α (X ∘ V) U ∧ GroupedTail l β (Y ∘ U) V := by
  obtain ⟨shape, H, _, tail⟩ := one_zero card card' hα hβ dual ax ay hx hy hp hp' hp'' hq hq'
    hs hs' ht ht' lim mass law
  refine ⟨grouped_tail shape (law.mono fun _ he => he.1) ?_,
    grouped_tail (Or.inr hy) (law.mono fun _ he => he.2) (tail.mono fun _ he => he.2.1)⟩
  filter_upwards [tail] with n hn
  exact ⟨H n, by rw [hn.2.2.1, map_add, map_smul, hx, zero_add]⟩

/-- In relative coordinates U controls the weights on the missing block,
and Y(U) controls the weights on the surviving block. -/
theorem Ledger.contact (h : Ledger α β X Y) (card : Fintype.card ι = 4)
    (card' : Fintype.card κ = 4) (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (ax : ∀ v, total β v = 0 → X v i₀ = 0) (ay : ∀ u, total α u = 0 → Y u j₀ = 0)
    (u₇ : seventh α X Y = 0) (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ n in l, t n ≠ 0)
    (hu : Tendsto U l (𝓝 1)) (hv : Tendsto V l (𝓝 1))
    (mass : ∀ᶠ n in l, total α (U n) = 0 ∧ total β (V n) = 0)
    (law : ∀ᶠ n in l, U n = step (-3/2) (t n ^ 2) X (V n) ∧
      V n = step (-2/3) (t n ^ 3) Y (U n)) :
    GroupedTail l α (X ∘ V) U ∧ GroupedTail l β (Y ∘ U) V := by
  have hs : Tendsto (fun n => t n ^ 2) l (𝓝 0) := by simpa using ht.pow 2
  have hr : Tendsto (fun n => t n ^ 3) l (𝓝 0) := by simpa using ht.pow 3
  have hs' := ht'.mono fun _ hn => pow_ne_zero 2 hn
  have hr' := ht'.mono fun _ hn => pow_ne_zero 3 hn
  obtain ⟨px, py⟩ := h.profiles card card' hα hβ
    (ax 1 (by simpa using h.right 0 (by decide))) (ay 1 (by simpa using h.left 0 (by decide)))
  by_cases hx : X 1 = 0
  · by_cases hy : Y 1 = 0
    · have tail := both_zero hx hy hs hr hu hv law
      refine ⟨grouped_tail (Or.inl hx) (law.mono fun _ he => he.1) ?_,
        grouped_tail (Or.inl hy) (law.mono fun _ he => he.2) ?_⟩
      · exact tail.mono fun _ hn => ⟨1, by rw [hn.2, one_smul]⟩
      · exact tail.mono fun _ hn => ⟨1, by rw [hn.1, one_smul]⟩
    exact singular_tail card card' hα hβ h.dual ax ay hx (py.resolve_left hy)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hs hs' hr hr' hu mass law
  by_cases hy : Y 1 = 0
  · have dual : ∀ v u, total β v = 0 → total α u = 0 →
        total β (v * Y u) = -total α (u * X v) := by
      intro v u hv' hu'
      rw [h.dual u v hu' hv', neg_neg]
    exact (singular_tail card' card hβ hα dual ay ax hy (px.resolve_left hx)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hr hr' hs hs' hv (mass.mono fun _ he => he.symm) (law.mono fun _ he => he.symm)).symm
  have tail := h.propagate card card' hα hβ ax ay hx hy u₇ hs hr hu hv law
  exact ⟨grouped_tail px (law.mono fun _ he => he.1) (tail.mono fun _ hn => hn.2.1),
    grouped_tail py (law.mono fun _ he => he.2) (tail.mono fun _ hn => hn.2.2)⟩

end
end Max.Hypotheses.Electrostatics.Quartet
