import Mhd.Frontiers.HallBlockMargin
import Mhd.Frontiers.HallSplitContact

/-! Open the zero block by raising only the fast X coordinate as the
contrast falls. Once both fast blocks are strict the slow design can
move toward a strictly feasible center. -/

namespace Mhd.HallContrast
noncomputable section
namespace SplitContact

def contrast (A : SplitContact) : ℝ := 3*(A.r-1)/2

theorem ratio_contrast (A : SplitContact) : ratio A.contrast = A.r := by
  unfold ratio contrast
  ring

def design (A : SplitContact) : SplitDesign := ⟨A.p,A.q.X,A.q.Y⟩

theorem fast_eq (A : SplitContact) : A.design.fast = A.q := by
  simp [design,SplitDesign.fast,A.hz,A.hl]

theorem weak (A : SplitContact) : A.design.Weak A.contrast 0 := by
  rw [SplitDesign.Weak,A.ratio_contrast,A.fast_eq]
  exact ⟨A.hp.1,A.hp.2,A.hq⟩

private def shift (q : Design) (t : ℝ) : Design := { q with X := q.X+t/5 }

private theorem open_right (A : SplitContact) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/100) :
    Margin (right (shift A.q t) (A.r-t) 0) (20*(t/10^4)) := by
  intro u v
  have h : -(1/10) ≤ 1/4-A.r/5+t/5 ∧ 1/4-A.r/5+t/5 ≤ 1/10 := by
    constructor <;> linarith only [A.hr.1,A.hr.2,ht,hu]
  have hd := mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg (u+v))
  have hd' := mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg (u-v))
  have hm := mul_le_mul_of_nonneg_right A.hZ.1 (sq_nonneg v)
  norm_num [Block.eval,right,shift,Block.penalize,A.hx,A.hy,A.hw]
  linarith only [mul_nonneg ht.le hd,mul_nonneg ht.le hd',mul_le_mul_of_nonneg_left hm ht.le,
    mul_nonneg ht.le (sq_nonneg u),mul_nonneg ht.le (sq_nonneg v)]

private theorem open_left (A : SplitContact) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/100) :
    Margin (left (shift A.q t) (A.r-t) 0) (20*(t/10^4)) := by
  have hZ := A.hZ
  have hr := A.hr
  have hy : 336/1000 ≤ -A.q.Y ∧ -A.q.Y ≤ 337/1000 := by
    rw [A.hy]
    constructor <;> linarith only [mul_le_mul hr.1 hZ.1 (by norm_num) (by linarith only [hr.1]),
      mul_le_mul hr.2 hZ.2 (by linarith only [hZ.1]) (by norm_num)]
  have hd : 116/1000 ≤ -(left A.q A.r 0).d := by
    norm_num [left,Block.penalize,A.hw]
    linarith only [hr.2,mul_le_mul hr.1 hy.1 (by norm_num) (by linarith only [hr.1])]
  have hb : (left A.q A.r 0).b ≤ 19/1000 := by
    norm_num [left,Block.penalize]
    linarith only [hy.1]
  have slope : 1/50 ≤ 2*A.q.Y*(left A.q A.r 0).d -
      4*(A.q.Z+1/5)*(left A.q A.r 0).b - t*A.q.Y^2 := by
    have h₁ := mul_le_mul hy.1 hd (by norm_num) (by linarith only [hy.1])
    have h₂ := mul_le_mul (add_le_add_left hZ.2 (1/5)) hb
      A.fastLeft.1.diagonal.2 (by norm_num)
    have h₃ := mul_le_mul hu (sq_le_sq' (a := A.q.Y) (b := 337/1000)
      (by linarith only [hy.2]) (by linarith only [hy.1])) (sq_nonneg _) (by norm_num)
    linarith only [h₁,h₂,h₃]
  let B := left (shift A.q t) (A.r-t) 0
  have hdet : 80*(t/10^4) ≤ B.det := by
    have h := A.fastLeft.2.1
    norm_num [B,left,Block.det,shift,Block.penalize] at h slope ⊢
    linarith only [h,ht,mul_le_mul_of_nonneg_left slope ht.le]
  have hpos : B.Strict := by
    refine ⟨?_,lt_of_lt_of_le (by positivity) hdet⟩
    norm_num [B,left,shift,Block.penalize,A.hx]
    linarith only [mul_le_mul (sub_le_sub hr.1 hu) hZ.1 (by norm_num)
      (by linarith only [hr.1,hu]),hu]
  apply eval_margin hpos.weak _ hdet
  norm_num [B,left,shift,Block.penalize,A.hx]
  linarith only [mul_le_mul hr.2 hZ.2 (by linarith only [hZ.1]) (by norm_num),
    mul_pos ht (by linarith only [hZ.1] : 0 < A.q.Z),ht,hy.1]

/-- A common center suffices for the slow pair. The fast improvement
has to precede the blend because its unshifted right block is zero. -/
theorem interior (A : SplitContact) {c ε : ℝ} (hc : 13/25 ≤ c)
    (he : 0 < ε) (hg : 10^7*ε ≤ A.contrast-c) :
    ∃ P : SplitDesign, P.Strict c ε := by
  have hu : c < A.contrast := by linarith only [he,hg]
  let t := A.r - ratio c
  have ht : 0 < t := by unfold t ratio; unfold contrast at hu; linarith only [hu]
  have ht' : t ≤ 1/100 := by unfold t ratio; linarith only [hc,A.hr.2]
  let P : SplitDesign := ⟨A.p,A.q.X+t/5,A.q.Y⟩
  have hf : P.fast = shift A.q t := by simp [P,SplitDesign.fast,shift,A.hz,A.hl]
  have hratio : A.r-t = ratio c := by unfold t; ring
  have hl := A.open_left ht ht'
  have hr := A.open_right ht ht'
  rw [hratio,← hf] at hl hr
  refine ⟨_,SplitDesign.strict_of_margins (P := P) A.hp hl hr ?_ ?_
    (by positivity) (by linarith only [ht']) he ?_⟩
  · unfold ratio
    linarith only [hc]
  · linarith only [hratio,ht,A.hr.2]
  · unfold t ratio
    unfold contrast at hg
    linarith only [he,hg]

end SplitContact
end
end Mhd.HallContrast
