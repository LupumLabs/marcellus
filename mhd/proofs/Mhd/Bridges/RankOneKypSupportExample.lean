import Mhd.Bridges.RankOneKypSupportBridge

/-! At a zero pencil the uncut problem is feasible, but a tag
with nonzero drift separates the closed remote cylinder. -/

namespace Mhd.RankOneKypSupportBridge.Example

open Matrix RankOneKypTagged RankOneKypSparseLift RankOneKypMovingInverse
open Aeneas Aeneas.Std Result Mhd.Generated.RankOneKypSupport.trace_support.kernel

noncomputable section

private def gram (x y : ℝ) (w : ℝ) : Mat3 :=
  vecMulVec ![1,0,x] ![1,0,x] + w • vecMulVec ![0,1,y] ![0,1,y]

private theorem gram_psd (x y : ℝ) {w : ℝ} (hw : 0 ≤ w) : (gram x y w).PosSemidef := by
  simpa only [gram, star_trivial] using
    (posSemidef_vecMulVec_self_star (![1,0,x] : Fin 3 → ℝ)).add
      ((posSemidef_vecMulVec_self_star (![0,1,y] : Fin 3 → ℝ)).smul hw)

private def lower (b : ℝ) : Tag :=
  ⟨(105/4 : ℝ) • gram (-2/7) (2*b/5) (4/21), (105/4 : ℝ) • gram 0 (2*b/5) (2/3)⟩

private def upper : Tag := ⟨0, 0⟩

-- The direction (3,1,10) has the same dual norm as (5,0,-14b).
private def form : Supply := ⟨(-7)#i32, 0#i32, 3#i32, 1#i32, 10#i32⟩
private def remote : RadiusSquared := ⟨1959999951#u32, 2400000000#u32⟩

private theorem checked : verify_support form remote = ok (.Ok ()) := by
  apply accepts_iff.mpr
  rw [← Form.separates_iff (by unfold radius; positivity)]
  norm_num [form, remote, Form.Separates, Form.dual, decode, radius]

private theorem bounds (a ρ : ℝ) {b : ℝ} (hb : b^2 = 5/14) :
    Bounds form (paired (lower b) upper a b ρ (245/64)) := by
  constructor <;>
    norm_num [form, decode, Form.dual, paired, objective, Tag.supply, Tag.state, Tag.input,
      Tag.dx, Tag.dz, Tag.dw, Tag.dy, lower, upper, gram, cons_val_two] <;>
    linarith only [hb]

/-- One certificate works for every first rotation and both speeds. -/
theorem remote_impossible {a b ρ q : ℝ} (hb : b^2 = 5/14) (hq : q ≤ 245/64) :
    ¬ ∃ s, Feasible s a b ρ q ∧ sizeSq s ≤ radiusSq q := by
  have hl : (lower b).PSD :=
    ⟨(gram_psd _ _ (by norm_num)).smul (by norm_num),
      (gram_psd _ _ (by norm_num)).smul (by norm_num)⟩
  have hu : upper.PSD := ⟨PosSemidef.zero, PosSemidef.zero⟩
  rintro ⟨s, hs, hsize⟩
  apply excludes_remote hl hu (bounds a ρ hb) _ checked
  · refine ⟨s, hs.mono hq, hsize.trans ?_⟩
    unfold radiusSq cutoff
    linarith only [hq]
  · norm_num [radiusSq, cutoff, remote, radius]

/-- At equality in the uncut problem this tag cannot strictly separate. -/
theorem uncut_feasible {a b : ℝ} (ha : a^2 = 3/7) (hb : b^2 = 5/14) :
    ∃ s, Feasible s a b 1 (245/64) ∧ sizeSq s = 49/60 := by
  let s : ScaledStorage := ⟨7*a/12, 7/12, 0, -49*b/60⟩
  have hl : s.lifted a b 1 (245/64) := by
    rw [ScaledStorage.lifted_iff_tests (by norm_num)]
    norm_num [ScaledStorage.tests, ScaledStorage.block14, ScaledStorage.block23, Block.passes_iff, s]
    ring_nf
    simp [ha, hb]
    norm_num
  exact ⟨s, ⟨le_rfl, by norm_num, hl, hl⟩, by dsimp [sizeSq, s]; linarith only [hb]⟩

end
end Mhd.RankOneKypSupportBridge.Example
