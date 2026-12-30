import Max.Hypotheses.PolyMax.Curve.Interpolation
import Max.Hypotheses.PolyMax.Curve.Rolle

/-! # A cubic count from polynomial bounds on Wronskians

Only the current and next Wronskians can obstruct a Rolle step. The
choice of the next column is made at a point where the old columns fail
to match the sum. No independence or nonvanishing assumption is needed
on the original summands.
-/

namespace Max.Hypotheses.PolyMax.Curve

open Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {m d : ℕ} {U D : Set ℝ} {P : Finset ℝ} {f : ι → Jet}

/-- Every Wronskian nonzero somewhere in U has a single finite
exceptional set in all of U. -/
def WronskianBound (f : ι → Jet) (U : Set ℝ) (d : ℕ) : Prop :=
  ∀ (m : ℕ) (v : Fin m → ι), (∃ x ∈ U, (matrix f v x).det ≠ 0) →
    ∃ B : Finset ℝ, B.card ≤ d * m^2 ∧ ∀ x ∈ U, x ∉ B ↔ (matrix f v x).det ≠ 0

/-- A gap between domain points can only occur across a cut in P. -/
def Across (D : Set ℝ) (P : Finset ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x < y → (∀ t ∈ Set.Ioo x y, t ∉ P) → Set.Icc x y ⊆ D

def budget (d p n : ℕ) : ℕ := n * (p+1) + d * (n^3+n^2)

private theorem budget_mono {m n : ℕ} (h : m ≤ n) (d p : ℕ) :
    budget d p m ≤ budget d p n := by
  unfold budget
  gcongr

private theorem budget_step (d p m : ℕ) :
    budget d p m + (p + d*m^2 + d*(m+1)^2 + 1) + d*(m+1)^2 ≤ budget d p (m+1) := by
  unfold budget
  have e : (m+1)*(p+1) + d*((m+1)^3+(m+1)^2) =
      m*(p+1) + d*(m^3+m^2) + (p+d*m^2+d*(m+1)^2+1) + d*(m+1)^2 + d*m := by ring
  rw [e]
  exact Nat.le_add_right _ _

variable [Fintype ι]

private theorem next_column (op : IsOpen U) (sys : ∀ x ∈ U, SystemAt f x)
    {v : Fin m → ι} {x : ℝ} (hx : x ∈ U) (h : (matrix f v x).det ≠ 0)
    (single : Single (Fits f v (total f)) x) :
    ∃ i, ∃ y ∈ U, (matrix f (extend v i) y).det ≠ 0 := by
  have near := (matrix_det_analytic (sys x hx).analytic v).continuousAt.eventually_ne h
  obtain ⟨y, ⟨hy, hreg⟩, fail⟩ :=
    (((eventually_mem_set.mpr (op.mem_nhds hx) |>.and near).filter_mono
      (nhdsWithin_le_nhds (s := {x}ᶜ))).and single.2).exists
  obtain ⟨i, ext⟩ := exists_extension hreg fail
  exact ⟨i, y, hy, ext⟩

private theorem count_prefix (op : IsOpen U) (sys : ∀ x ∈ U, SystemAt f x)
    (bound : WronskianBound f U d)
    (sub : D ⊆ U) (away : ∀ x ∈ D, x ∉ P) (gaps : Across D P)
    {m : ℕ} (v : Fin m → ι) (reg : ∃ x ∈ U, (matrix f v x).det ≠ 0)
    (s : Finset ℝ) (root : ∀ x ∈ s, x ∈ D ∧ (matrix f v x).det ≠ 0 ∧
      Single (Fits f v (total f)) x) :
    s.card + budget d P.card m ≤ budget d P.card (Fintype.card ι) := by
  by_cases empty : s = ∅
  · obtain ⟨_, _, h⟩ := reg
    simpa only [empty, card_empty, zero_add] using budget_mono (size_le h) d P.card
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨dx, hxv, hsing⟩ := root x hx
  obtain ⟨i, ext⟩ := next_column op sys (sub dx) hxv hsing
  let w := extend v i
  have step : m + 1 ≤ Fintype.card ι := by
    obtain ⟨_, _, e⟩ := ext
    exact size_le e
  obtain ⟨B, bsize, good⟩ := bound m v reg
  obtain ⟨C, csize, more⟩ := bound (m+1) w ext
  let cuts := P ∪ B ∪ C
  let g := coeff f w (total f) (Fin.last m)
  have off (t) (ht : t ∈ D) (hp : t ∉ cuts) :
      (matrix f v t).det ≠ 0 ∧ (matrix f w t).det ≠ 0 := by
    simp only [cuts, mem_union, not_or] at hp
    exact ⟨(good t (sub ht)).mp hp.1.2, (more t (sub ht)).mp hp.2⟩
  let Q := fun t => t ∈ D ∧ (matrix f w t).det ≠ 0 ∧ Single (Fits f w (total f)) t
  have ih (r : Finset ℝ) (hr : ∀ t ∈ r, Q t) :
      r.card ≤ budget d P.card (Fintype.card ι) - budget d P.card (m+1) :=
    Nat.le_sub_of_add_le (count_prefix op sys bound sub away gaps w ext r hr)
  have recbound : (s \ C).card ≤
      (budget d P.card (Fintype.card ι) - budget d P.card (m+1)) + cuts.card + 1 := by
    apply count_rolle (f := g) (D := D) (Q := Q) _ _ _ ih
    · intro t ht
      obtain ⟨ts, tc⟩ := mem_sdiff.mp ht
      obtain ⟨td, regt, single⟩ := root _ ts
      have out : t ∉ cuts := by
        simp only [cuts, mem_union, not_or]
        exact ⟨⟨away _ td, (good t (sub td)).mpr regt⟩, tc⟩
      refine ⟨td, out, single.congr ?_⟩
      have a := sys t (sub td)
      filter_upwards [(matrix_det_analytic a.analytic w).continuousAt.eventually_ne
        (off t td out).2] with y hy using fits_iff_last hy _
    · intro a ha b hb lt avoid
      exact gaps a ha b hb lt fun t ht hp =>
        avoid t ht (mem_union_left _ (mem_union_left _ hp))
    · intro t ht hp
      have a := sys t (sub ht)
      exact coeff_analytic (off t ht hp).2 a.analytic a.total_analytic _
    · intro t ht hp sh
      obtain ⟨hv, hw⟩ := off t ht hp
      have a := sys t (sub ht)
      refine ⟨ht, hw, sh.congr ?_⟩
      filter_upwards [op.mem_nhds (sub ht),
        (matrix_det_analytic a.analytic v).continuousAt.eventually_ne hv,
        (matrix_det_analytic a.analytic w).continuousAt.eventually_ne hw]
        with y hy h1 h2 using (fits_extend_iff h1 h2 (sys y hy)).symm
  have cutsize : cuts.card ≤ P.card + B.card + C.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have sum := card_sdiff_add_card_inter s C
  have lost : (s ∩ C).card ≤ C.card := card_le_card inter_subset_right
  have inc := budget_step d P.card m
  have mono := budget_mono step d P.card
  omega
termination_by Fintype.card ι - m
decreasing_by omega

/-- Isolated zeros of the sum. Each cut costs at most one per column. -/
theorem count_jet (op : IsOpen U) (sys : ∀ x ∈ U, SystemAt f x)
    (bound : WronskianBound f U d)
    (sub : D ⊆ U) (away : ∀ x ∈ D, x ∉ P) (gaps : Across D P)
    (s : Finset ℝ) (root : ∀ x ∈ s, x ∈ D ∧ Single (fun y => total f 0 y = 0) x) :
    s.card ≤ budget d P.card (Fintype.card ι) := by
  by_cases empty : s = ∅
  · simp [empty]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let v : Fin 0 → ι := Fin.elim0
  have reg (t : ℝ) : (matrix f v t).det ≠ 0 := by simp
  have same (t : ℝ) : total f 0 t = 0 ↔ Fits f v (total f) t := by
    simp [Fits, eq_comm]
  have base := count_prefix op sys bound sub away gaps v
    ⟨x, sub (root x hx).1, reg x⟩ s fun t ht =>
      ⟨(root t ht).1, reg t, (root t ht).2.congr (Eventually.of_forall same)⟩
  simpa [budget] using base

end
end Max.Hypotheses.PolyMax.Curve
