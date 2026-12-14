import Mhd.Kyp.Hall.Locality.PhysicalAdjointComplement

/-!
# Minimum normalized trace at one sample

Each prescribed column tuple has a completion with b = 0. A trace
sublevel bounds f and f-b+v separately, hence both free parameters.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Set

variable {y : ℝ} {a : Columns} {b f : ℝ}

private theorem completion (hy : 0 < y) (a : Columns) :
    ∃ f, (scaled y a 0 f).PSD := by
  let q := a.u+a.p+(1-y)*a.w
  let f := max (max 1 (-a.p-a.w)) (max (-a.v) (y*a.w^2-q))
  have h₁ : 1 ≤ f := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : -a.p-a.w ≤ f := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : -a.v ≤ f := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : y*a.w^2-q ≤ f := (le_max_right _ _).trans (le_max_right _ _)
  have hu : 0 ≤ y*(a.p+a.w+f) := mul_nonneg hy.le (by linarith only [h₂])
  have hv : 0 ≤ f+a.v := by linarith only [h₃]
  have hk : (-y*a.w)^2 ≤ y*(q+f) := by
    linarith only [mul_le_mul_of_nonneg_left h₄ hy.le]
  have hl := (sq_nonneg _).trans hk
  refine ⟨f,?_⟩
  simp only [scaled,Multiplier.PSD,Block.PSD,sub_zero,zero_pow (by decide : 2 ≠ 0)]
  exact ⟨⟨hu,hv,mul_nonneg hu hv⟩,hl,zero_le_one.trans h₁,
    hk.trans (le_mul_of_one_le_right hl h₁)⟩

private def level (y : ℝ) (a : Columns) (x : ℝ × ℝ) :=
  a.u+2*a.p+2*a.w-y*a.w+a.v+2*(2*x.2-x.1)

private def region (y : ℝ) (a : Columns) (t : ℝ) : Set (ℝ × ℝ) :=
  {x | (scaled y a x.1 x.2).PSD ∧ level y a x ≤ t}

private theorem compact_region (hy : 0 < y) (a : Columns) (t : ℝ) :
    IsCompact (region y a t) := by
  apply (isCompact_Icc (a := (a.v-t,0)) (b := (t+a.v,t))).of_isClosed_subset
  · simp only [region,scaled,Multiplier.PSD,Block.PSD,level,setOf_and]
    repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)
  rintro ⟨b,f⟩ ⟨⟨⟨hu,hv,_⟩,⟨hw,hf,_⟩⟩,ht⟩
  simp only [scaled,level] at hu hv hw hf ht
  have ha := nonneg_of_mul_nonneg_right hu hy
  have hc := nonneg_of_mul_nonneg_right hw hy
  exact ⟨⟨by linarith only [ha,hc,hf,ht],hf⟩,
    ⟨by linarith only [ha,hc,hv,ht],by linarith only [ha,hc,hv,ht]⟩⟩

private def traces (y : ℝ) (a : Columns) :=
  {t | ∃ b f, (scaled y a b f).PSD ∧ (displayed y a b f).normalizedTrace y = t}

def gauge (y : ℝ) (a : Columns) : ℝ := sInf (traces y a)

private theorem gauge_least (hy : 0 < y) (a : Columns) : IsLeast (traces y a) (gauge y a) := by
  obtain ⟨f,hf⟩ := completion hy a
  let t := level y a (0,f)
  have hn : (region y a t).Nonempty := ⟨(0,f),hf,le_rfl⟩
  have hc : Continuous (level y a) := by unfold level; fun_prop
  obtain ⟨x,⟨hp,ht⟩,hx⟩ := (compact_region hy a t).exists_isMinOn hn hc.continuousOn
  have hl : IsLeast (traces y a) (level y a x) := by
    refine ⟨⟨x.1,x.2,hp,displayed_trace hy _ _ _⟩,?_⟩
    rintro _ ⟨b,g,hg,rfl⟩
    rw [displayed_trace hy]
    rcases le_total (level y a (b,g)) t with h|h
    · exact hx (show (b,g) ∈ region y a t from ⟨hg,h⟩)
    exact ht.trans h
  rwa [gauge,hl.csInf_eq]

theorem gauge_le (hy : 0 < y) (hp : (scaled y a b f).PSD) :
    gauge y a ≤ (displayed y a b f).normalizedTrace y :=
  (gauge_least hy a).2 ⟨b,f,hp,rfl⟩

theorem gauge_attained (hy : 0 < y) (a : Columns) :
    ∃ b f, (scaled y a b f).PSD ∧ (displayed y a b f).normalizedTrace y = gauge y a :=
  (gauge_least hy a).1

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
