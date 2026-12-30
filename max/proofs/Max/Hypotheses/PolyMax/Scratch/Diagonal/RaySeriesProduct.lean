import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesFilter

/-! # An inverse Vandermonde bound for the actual signed pivot

The product pays once per other distinct base. The coefficient at
a repeated base is its signed aggregate, so collisions away from
the target are harmless. A singleton target gets a physical lower
bound from its own gap-weighted field slope.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesProduct

open RaySeriesFilter RaySeriesFrame RayRationalFrame Resolution.SplitScale Finset
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] {u c : ι → ℝ} {B : ℝ}

def others (u : ι → ℝ) (i : ι) := (univ.image u).erase (u i)

def tied (u : ι → ℝ) (i : ι) := univ.filter fun j => u j = u i

def separated (u : ι → ℝ) (i : ι) :=
  ∏ w ∈ others u i, |u i-w|/(1+|w|)

theorem nonnegative (u : ι → ℝ) (i : ι) : 0 ≤ separated u i :=
  prod_nonneg fun _ _ => by positivity

theorem mixed (low : ∀ k < Fintype.card ι, |read u c k| ≤ B) (i : ι) :
    |∑ j ∈ tied u i, c j| * |u i| * separated u i ≤ B := by
  have len : (others u i).card < Fintype.card ι :=
    (card_erase_lt_of_mem (mem_image_of_mem u (mem_univ i))).trans_le
      (card_image_le.trans_eq card_univ)
  have cover (j) (hj : j ∉ tied u i) : ∃ w ∈ others u i, u j = id w := by
    exact ⟨u j,mem_erase.mpr ⟨fun eq => hj (mem_filter.mpr ⟨mem_univ _,eq⟩),
      mem_image_of_mem _ (mem_univ _)⟩,rfl⟩
  have test := retain low len cover
  have eq : ∑ j ∈ tied u i, c j * u j * mask (others u i) id (u j) =
      (∑ j ∈ tied u i, c j) * u i * mask (others u i) id (u i) := by
    rw [sum_mul,sum_mul]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  rw [eq,abs_mul,abs_mul,mask,abs_prod] at test
  have pos (w : ℝ) : |(1+|w|)| = 1+|w| := abs_of_pos (by positivity)
  simpa only [part,id_eq,abs_div,pos,separated] using test

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Key n} {x : Space}

def bases (p : Fin n → Space) (f : Chart n) (x : Space) (j : Fin n) :=
  defect p f j x

theorem actual (h : Ready p q a x) (i : Fin n) (k : Fin 3) :
    |∑ j ∈ tied (bases p a.1 x) i, factor p q a.1 k j x| *
      defect p a.1 i x * separated (bases p a.1 x) i ≤ pivot p q a x := by
  have m := mixed (u := bases p a.1 x) (c := fun j => factor p q a.1 k j x)
    (B := pivot p q a x) (fun l hl => h.high (k,⟨l,by simpa using hl⟩)) i
  rw [abs_of_pos (show 0 < bases p a.1 x i from (inside h.cone i).1)] at m
  exact m

theorem single (h : Ready p q a x) (i : Fin n) (unique : ∀ j,
    defect p a.1 j x = defect p a.1 i x → j = i) (k : Fin 3) :
    |factor p q a.1 k i x| * defect p a.1 i x * separated (bases p a.1 x) i ≤
      pivot p q a x := by
  have eq : tied (bases p a.1 x) i = {i} := by
    ext j
    simp only [tied,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨unique j,fun e => e ▸ rfl⟩
  simpa only [eq,sum_singleton] using actual h i k

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesProduct
