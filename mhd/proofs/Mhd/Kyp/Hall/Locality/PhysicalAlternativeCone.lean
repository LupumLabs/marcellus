import Mhd.Kyp.Hall.Locality.PhysicalAdjointBlock
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separation from a product of open order-two cones

Write each symmetric block in three real coordinates. A positive
rank-one update at a single index tests the dual block there.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

theorem Block.pd_iff_quad (P : Block) :
    P.PD ↔ ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < P.a*x^2+2*P.b*x*y+P.c*y^2 := by
  constructor
  · intro h x y hn
    by_cases hy : y = 0
    · simpa [hy] using mul_pos h.1 (sq_pos_of_ne_zero (hn.resolve_right (not_not.mpr hy)))
    apply pos_of_mul_pos_right _ h.1.le
    linarith only [sq_nonneg (P.a*x+P.b*y),mul_lt_mul_of_pos_right h.2 (sq_pos_of_ne_zero hy)]
  intro h
  have ha : 0 < P.a := by simpa using h 1 0 (.inl one_ne_zero)
  refine ⟨ha,lt_of_mul_lt_mul_left ?_ ha.le⟩
  linarith only [h (-P.b) P.a (.inr ha.ne')]

theorem Block.psd_iff_quad (P : Block) :
    P.PSD ↔ ∀ x y : ℝ, 0 ≤ P.a*x^2+2*P.b*x*y+P.c*y^2 := by
  refine ⟨Block.PSD.quad,fun h => ?_⟩
  have hd := discrim_le_zero (a := P.a) (b := 2*P.b) (c := P.c) (fun x => by
    simpa only [one_pow,mul_one,sq] using h x 1)
  unfold discrim at hd
  exact ⟨by simpa using h 1 0,by simpa using h 0 1,by linarith only [hd]⟩

namespace Separation

open Finset

abbrev Row := Fin 3 → ℝ

def block (x : Row) : Block := ⟨x 0,x 1,x 2⟩

def cone (ι : Type) : Set (ι → Row) := {X | ∀ i, (block (X i)).PD}

variable {ι : Type}

theorem cone_open [Fintype ι] : IsOpen (cone ι) := by
  rw [cone,Set.setOf_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  simp only [Block.PD,block,Set.setOf_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem cone_convex : Convex ℝ (cone ι) := by
  intro X hX Y hY a b ha hb hab i
  rw [Block.pd_iff_quad]
  intro x y hn
  have hx := (Block.pd_iff_quad _).mp (hX i) x y hn
  have hy := (Block.pd_iff_quad _).mp (hY i) x y hn
  simp only [block,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx hy ⊢
  rcases ha.eq_or_lt with hz|hp
  · have hp : 0 < b := by linarith only [hz,hab]
    linarith only [mul_nonneg ha hx.le,mul_pos hp hy]
  linarith only [mul_pos hp hx,mul_nonneg hb hy.le]

private def unitRow (r : ℝ) : Row := ![r,0,r]

private theorem diagonal {r : ℝ} (hr : 0 < r) : (fun _ : ι => unitRow r) ∈ cone ι := by
  intro _
  simpa [block,unitRow,Block.PD] using And.intro hr (mul_pos hr hr)

private theorem update [DecidableEq ι] (i : ι) (x y t : ℝ) (ht : 0 < t) :
    (fun _ : ι => unitRow 1) + t • (Pi.single i ![x^2,x*y,y^2] : ι → Row) ∈ cone ι := by
  intro j
  by_cases h : j = i
  · simp [h,block,unitRow,Block.PD]
    constructor
    · positivity
    linarith only [mul_nonneg ht.le (sq_nonneg x),mul_nonneg ht.le (sq_nonneg y)]
  simpa [Pi.single_eq_of_ne h] using (diagonal zero_lt_one (ι := ι) j)

private theorem represent [Fintype ι] (F : (ι → Row) →ₗ[ℝ] ℝ) :
    ∃ Z : ι → Block, ∀ X, F X = ∑ i, (block (X i)).pair (Z i) := by
  classical
  let c (i : ι) (j : Fin 3) := F (Pi.single i (Pi.single j 1 : Row))
  refine ⟨fun i => ⟨c i 0,c i 1 / 2,c i 2⟩,fun X => ?_⟩
  have expand : (∑ i, ∑ j, X i j • (Pi.single i (Pi.single j 1 : Row) : ι → Row)) = X := by
    funext i j
    simp [Finset.sum_apply,Pi.single_apply,ite_apply]
  conv => lhs; rw [← expand]
  simp only [map_sum,map_add,map_smul,smul_eq_mul,Fin.sum_univ_three,block,Block.pair,c]
  exact sum_congr rfl fun _ _ => by ring

private theorem positive_blocks [Fintype ι] {F : (ι → Row) →ₗ[ℝ] ℝ} {Z : ι → Block}
    (he : ∀ X, F X = ∑ i, (block (X i)).pair (Z i))
    (r : ℝ) (h : ∀ X ∈ cone ι, r < F X) (i : ι) : (Z i).PSD := by
  classical
  rw [Block.psd_iff_quad]
  intro x y
  let B : ι → Row := Pi.single i ![x^2,x*y,y^2]
  have hb : F B = (Z i).a*x^2 + 2*(Z i).b*x*y + (Z i).c*y^2 := by
    rw [he,sum_eq_single i]
    · simp [B,block,Block.pair]
      ring
    · intro j _ hj
      simp [B,block,Block.pair,Pi.single_eq_of_ne hj]
    simp
  rw [← hb]
  by_contra! hn
  obtain ⟨t,ht,he'⟩ := exists_pos_lt_mul (neg_pos.mpr hn) (F (fun _ => unitRow 1)-r)
  have hu : r < F ((fun _ => unitRow 1) + t • B) := h _ (update i x y t ht)
  rw [map_add,map_smul,smul_eq_mul] at hu
  linarith only [he',hu]

private theorem trace_pos {P Q : Block} (hp : P.PSD) (h : Q.pair P < P.trace) :
    0 < P.trace := by
  by_contra! hn
  unfold Block.trace at hn h
  have ha : P.a = 0 := by linarith only [hp.1,hp.2.1,hn]
  have hc : P.c = 0 := by linarith only [hp.1,hp.2.1,hn]
  have hb : P.b = 0 := by nlinarith only [hp.2.2,congrArg (· * P.c) ha]
  simp [Block.pair,ha,hb,hc] at h

/-- The trace pairing identifies every separator with a nonzero PSD tuple. -/
theorem separate [Fintype ι] {s : Set (ι → Row)} (hs : Convex ℝ s) (hn : s.Nonempty)
    (hd : Disjoint (cone ι) s) :
    ∃ Z : ι → Block, (∀ i, (Z i).PSD) ∧ 0 < ∑ i, (Z i).trace ∧
      ∀ X ∈ s, ∑ i, (block (X i)).pair (Z i) ≤ 0 := by
  obtain ⟨g,r,hg,hg'⟩ := geometric_hahn_banach_open cone_convex cone_open hs hd
  let F := -g.toLinearMap
  have sep (X) (hx : X ∈ s) (Y) (hy : Y ∈ cone ι) : F X < F Y :=
    neg_lt_neg ((hg Y hy).trans_le (hg' X hx))
  obtain ⟨Z,he⟩ := represent F
  obtain ⟨X,hx⟩ := hn
  have hp := positive_blocks he (F X) (sep X hx)
  refine ⟨Z,hp,?_,?_⟩
  · have h := sep X hx _ (diagonal zero_lt_one)
    rw [he,he] at h
    obtain ⟨i,hi,hi'⟩ := exists_lt_of_sum_lt h
    refine sum_pos' (fun j _ => (hp j).trace_nonneg) ⟨i,hi,trace_pos (hp i) (Q := block (X i)) ?_⟩
    simpa [unitRow,block,Block.pair,Block.trace] using hi'
  intro Y hy
  rw [← he]
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_pos_mul_lt h (F (fun _ => unitRow 1))
  have hl := sep Y hy _ (diagonal ht)
  have hu : (fun _ : ι => unitRow t) = t • (fun _ : ι => unitRow 1) := by
    funext i k
    fin_cases k <;> simp [unitRow]
  rw [hu,map_smul,smul_eq_mul,mul_comm] at hl
  exact ht'.not_ge hl.le

end Separation
end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
