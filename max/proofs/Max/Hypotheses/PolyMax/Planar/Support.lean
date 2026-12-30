import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Support of a signed relation against affine products

A nonempty support annihilating products through degree d has at least
d+2 points. Off a line the bound doubles to 2d+2. Cut away two points
at a time until the rest lie on a line. In that case a second cut
containing the line gives two disjoint supports of size at least d+1.
-/

namespace Max.Hypotheses.PolyMax.Planar

open Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

def cut (w : ι → Space) (c : ι → ℂ) (u : Space) (b : ℝ) (i : ι) : ℂ :=
  c i * ((⟪u, w i⟫ - b : ℝ) : ℂ)

def Cancels (w : ι → Space) : (ι → ℂ) → ℕ → Prop
  | c, 0 => ∑ i, c i = 0
  | c, d + 1 => (∑ i, c i = 0) ∧ ∀ u b, Cancels w (cut w c u b) d

open scoped Classical in
def supp (c : ι → ℂ) : Finset ι := univ.filter fun i => c i ≠ 0

@[simp] theorem mem_supp {c : ι → ℂ} {i : ι} : i ∈ supp c ↔ c i ≠ 0 := by
  classical
  simp [supp]

variable {w : ι → Space} {c : ι → ℂ} {d : ℕ}

theorem cut_mem {u : Space} {b : ℝ} {i : ι} :
    i ∈ supp (cut w c u b) ↔ i ∈ supp c ∧ ⟪u, w i⟫ ≠ b := by
  simp [cut, sub_ne_zero]

private theorem two (h : Cancels w c d) (ne : (supp c).Nonempty) :
    ∃ i ∈ supp c, ∃ j ∈ supp c, i ≠ j := by
  classical
  obtain ⟨i, hi⟩ := ne
  refine ⟨i, hi, ?_⟩
  by_contra! hn
  apply mem_supp.mp hi
  have hz : ∑ i, c i = 0 := by cases d <;> simp only [Cancels] at h <;> tauto
  rw [← hz, sum_eq_single_of_mem i (mem_univ i)]
  exact fun j _ hj => by_contra fun h => hj (hn j (mem_supp.mpr h)).symm

theorem Cancels.card_le (hw : Function.Injective w) (h : Cancels w c d)
    (ne : (supp c).Nonempty) : d + 2 ≤ (supp c).card := by
  induction d generalizing c with
  | zero => exact one_lt_card.mpr (two h ne)
  | succ d ih =>
    obtain ⟨i, hi, j, hj, hij⟩ := two h ne
    let u := w j - w i
    let b := ⟪u, w i⟫
    have sub : supp (cut w c u b) ⊂ supp c := by
      refine ⟨fun _ hs => (cut_mem.mp hs).1, fun bad => ?_⟩
      exact (cut_mem.mp (bad hi)).2 rfl
    have hj' : j ∈ supp (cut w c u b) := by
      refine cut_mem.mpr ⟨hj, ?_⟩
      unfold b
      rw [← sub_ne_zero, ← inner_sub_right]
      exact inner_self_ne_zero.mpr (sub_ne_zero.mpr (hw.ne hij.symm))
    rw [Cancels] at h
    have hl := ih (h.2 u b) ⟨j, hj'⟩
    have hr := card_lt_card sub
    omega

omit [Fintype ι] in
private theorem miss_line {s : Finset ι} (nl : ¬ Collinear ℝ (w '' (s : Set ι)))
    (a v : Space) : ∃ u, ⟪u, v⟫ = 0 ∧ ∃ i ∈ s, ⟪u, w i⟫ ≠ ⟪u, a⟫ := by
  by_contra! h
  apply nl
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, v, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  have mem : w i - a ∈ ℝ ∙ v := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v), Submodule.mem_orthogonal]
    intro u hu
    rw [inner_sub_right, h u (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu) i hi,
      sub_self]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp mem
  exact ⟨r, by rw [hr, vadd_eq_add, sub_add_cancel]⟩

theorem Cancels.double_le (hw : Function.Injective w) (h : Cancels w c d)
    (nl : ¬ Collinear ℝ (w '' (supp c : Set ι))) : 2 * d + 2 ≤ (supp c).card := by
  classical
  induction d generalizing c with
  | zero =>
    obtain ⟨_, _, i, hi, _⟩ := miss_line nl 0 0
    exact h.card_le hw ⟨i, hi⟩
  | succ d ih =>
    obtain ⟨_, _, l, hl, _⟩ := miss_line nl 0 0
    obtain ⟨i, hi, j, hj, hij⟩ := two h ⟨l, hl⟩
    obtain ⟨u, hu, m, hm, hmu⟩ := miss_line nl (w i) (w j - w i)
    rw [Cancels] at h
    let a := cut w c u ⟪u, w i⟫
    have ha : Cancels w a d := h.2 _ _
    have ma : m ∈ supp a := cut_mem.mpr ⟨hm, hmu⟩
    by_cases line : Collinear ℝ (w '' (supp a : Set ι))
    · obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp line
      obtain ⟨r, hr, b, hb, hbr⟩ := miss_line nl p v
      let e := cut w c r ⟪r, p⟫
      have he : Cancels w e d := h.2 _ _
      have sides : supp e ⊆ supp c \ supp a := by
        intro q hq
        obtain ⟨hc, hne⟩ := cut_mem.mp hq
        refine mem_sdiff.mpr ⟨hc, ?_⟩
        intro hx
        obtain ⟨t, ht⟩ := hv _ (Set.mem_image_of_mem w hx)
        exact hne (by rw [ht, vadd_eq_add, inner_add_right, real_inner_smul_right, hr,
          mul_zero, zero_add])
      have sub : supp a ⊆ supp c := fun _ hx => (cut_mem.mp hx).1
      have ea := le_trans (he.card_le hw ⟨b, cut_mem.mpr ⟨hb, hbr⟩⟩) (card_le_card sides)
      have aa := ha.card_le hw ⟨m, ma⟩
      have eq := card_sdiff_add_card_eq_card sub
      omega
    · have sub : supp a ⊆ ((supp c).erase i).erase j := by
        intro q hq
        obtain ⟨hc, hne⟩ := cut_mem.mp hq
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨fun h => hne (by rw [h]), hc⟩⟩
        intro e
        apply hne
        rw [e, ← sub_eq_zero, ← inner_sub_right, hu]
      have le := (ih ha line).trans (card_le_card sub)
      rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩), card_erase_of_mem hi] at le
      omega

end
end Max.Hypotheses.PolyMax.Planar
