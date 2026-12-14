import Mhd.Bridges.Arithmetic.Word
import Mhd.Generated.HallContrast
import Mhd.Frontiers.HallSixLayerCommon
import Mhd.Frontiers.HallLiveRates

/-! Totality and exact acceptance of the fixed-width Hall certificates. -/

open Mhd.Certificates.Arithmetic (Word)
open Aeneas Aeneas.Std Result

namespace Mhd.HallContrastReplay

open Mhd.Generated.HallContrast.hall_contrast.kernel

private def Scaled (a b d h p x y : ℝ) : Prop :=
  p*x*x < h*a ∧ p*(a*y*y+b*x*x-2*d*x*y) < h*(a*b-d*d)

private theorem two : Word 2#i128 2 2 := ⟨by norm_num, by decide⟩
private theorem three : Word 3#i128 3 3 := ⟨by norm_num, by decide⟩

/-- Uniform bounds for both polarizations, including the correction
to the determinant after cancellation of the quadratic penalty term. -/
private theorem positive_eq {a b d h p x y : I128} {A B D H P X Y : ℝ}
    (ha : Word a A (2^33-1)) (hb : Word b B (2^33-1)) (hd : Word d D (2^33-1))
    (hh : Word h H (2^36-1)) (hp : Word p P (2^16-1))
    (hx : Word x X (2^18-1)) (hy : Word y Y (2^18-1)) :
    ∃ r, positive ⟨a,b,d⟩ h p x y = ok r ∧ (r = true ↔ Scaled A B D H P X Y) := by
  obtain ⟨_, h0, w0⟩ := ha.mul hb (by decide)
  obtain ⟨_, h1, w1⟩ := hd.mul hd (by decide)
  obtain ⟨_, h2, w2⟩ := w0.sub w1 (by decide)
  obtain ⟨_, h3, w3⟩ := ha.mul hy (by decide)
  obtain ⟨_, h4, w4⟩ := w3.mul hy (by decide)
  obtain ⟨_, h5, w5⟩ := hb.mul hx (by decide)
  obtain ⟨_, h6, w6⟩ := w5.mul hx (by decide)
  obtain ⟨_, h7, w7⟩ := w4.add w6 (by decide)
  obtain ⟨_, h8, w8⟩ := two.mul hd (by decide)
  obtain ⟨_, h9, w9⟩ := w8.mul hx (by decide)
  obtain ⟨_, h10, w10⟩ := w9.mul hy (by decide)
  obtain ⟨_, h11, w11⟩ := w7.sub w10 (by decide)
  obtain ⟨u, h12, w12⟩ := hh.mul ha (by decide)
  obtain ⟨_, h13, w13⟩ := hp.mul hx (by decide)
  obtain ⟨v, h14, w14⟩ := w13.mul hx (by decide)
  obtain ⟨s, h15, w15⟩ := hh.mul w2 (by decide)
  obtain ⟨t, h16, w16⟩ := hp.mul w11 (by decide)
  simp only [positive, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, bind_tc_ok]
  refine ⟨_,rfl,?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  change v.val < u.val ∧ t.val < s.val ↔ _
  rw [← Int.cast_lt (R := ℝ), ← Int.cast_lt (R := ℝ) (m := t.val),
    w12.value,w14.value,w15.value,w16.value]
  rfl

private theorem scaled_strict {a b d h p x y t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    Scaled a b d h p x y ↔ HallContrast.Block.Strict
      ⟨(h*a-p*x*x)/(h*t), (h*b-p*y*y)/(h*t), (h*d-p*x*y)/(h*t)⟩ := by
  unfold Scaled HallContrast.Block.Strict
  dsimp
  rw [div_pos_iff_of_pos_right (mul_pos hh ht), sub_pos, div_mul_div_comm, div_pow, ← sq (h*t),
    ← sub_div, div_pos_iff_of_pos_right (sq_pos_of_pos (mul_pos hh ht))]
  refine and_congr_right fun _ => ?_
  rw [← mul_lt_mul_iff_right₀ hh]
  constructor <;> intro hlt <;> linarith only [hlt]

private theorem blocks {x y z w q l m n : ℝ} (hq : 0 < q) (hl : 0 < l) (hn : 0 < n) :
    Scaled (15*(4*(m*z-n*x)-n*q)) (n*(7*q+20*y)) (15*(n*w+m*y))
      (12*q*l*l) (75*n) (4*z) (2*y) ∧
    Scaled (15*n*(4*x-q)) (7*n*q-20*(m*z+n*y)) (15*(n*w-m*x))
      (12*q*l*l) (75*n) (4*z-3*w) (2*y) ↔
    (HallContrast.left ⟨x/q,y/q,z/q,w/q⟩ (m/n) (l^2)⁻¹).Strict ∧
    (HallContrast.right ⟨x/q,y/q,z/q,w/q⟩ (m/n) (l^2)⁻¹).Strict := by
  have hh : 0 < 12*q*l*l := by positivity
  have ht : 0 < 15*n*q := by positivity
  apply and_congr <;> rw [scaled_strict hh ht] <;>
    apply Iff.of_eq <;> apply congrArg HallContrast.Block.Strict <;>
    simp only [HallContrast.left, HallContrast.right, HallContrast.Block.penalize,
      HallContrast.Block.mk.injEq] <;>
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

noncomputable def decode (w : Design) : HallContrast.Design :=
  ⟨w.x.val / (w.denominator.val : ℝ), w.y.val / (w.denominator.val : ℝ),
   w.z.val / (w.denominator.val : ℝ), w.difference.val / (w.denominator.val : ℝ)⟩

set_option maxHeartbeats 800000 in
private theorem endpoint_eq {w : Design} {l : U8} {m n : I128} {M N : ℝ}
    (hq : 0 < w.denominator.val) (hl : 0 < l.val) (hn : 0 < N)
    (wm : Word m M (3*255+2*255)) (wn : Word n N (3*255)) :
    ∃ b, endpoint w l m n = ok b ∧ (b = true ↔
      (HallContrast.left (decode w) (M/N) ((l.val : ℝ)^2)⁻¹).Strict ∧
      (HallContrast.right (decode w) (M/N) ((l.val : ℝ)^2)⁻¹).Strict) := by
  have wx := Word.ofI16 w.x
  have wy := Word.ofI16 w.y
  have wz := Word.ofI16 w.z
  have wd := Word.ofI16 w.difference
  have wq := Word.ofU16 w.denominator
  have wl := Word.ofU8 l
  have four : Word 4#i128 4 4 := ⟨by norm_num, by decide⟩
  have seven : Word 7#i128 7 7 := ⟨by norm_num, by decide⟩
  have twelve : Word 12#i128 12 12 := ⟨by norm_num, by decide⟩
  have fifteen : Word 15#i128 15 15 := ⟨by norm_num, by decide⟩
  have twenty : Word 20#i128 20 20 := ⟨by norm_num, by decide⟩
  have seventyFive : Word 75#i128 75 75 := ⟨by norm_num, by decide⟩
  obtain ⟨_, h0, w0⟩ := twelve.mul wq (by decide)
  obtain ⟨_, h1, w1⟩ := w0.mul wl (by decide)
  obtain ⟨_, hh, wh⟩ := w1.mul wl (by decide)
  obtain ⟨_, hp, wp⟩ := seventyFive.mul wn (by decide)
  obtain ⟨_, h2, w2⟩ := wm.mul wz (by decide)
  obtain ⟨_, h3, w3⟩ := wn.mul wx (by decide)
  obtain ⟨_, h4, w4⟩ := w2.sub w3 (by decide)
  obtain ⟨_, h5, w5⟩ := four.mul w4 (by decide)
  obtain ⟨_, h6, w6⟩ := wn.mul wq (by decide)
  obtain ⟨_, h7, w7⟩ := w5.sub w6 (by decide)
  obtain ⟨_, h8, w8⟩ := fifteen.mul w7 (by decide)
  obtain ⟨_, h9, w9⟩ := seven.mul wq (by decide)
  obtain ⟨_, h10, w10⟩ := twenty.mul wy (by decide)
  obtain ⟨_, h11, w11⟩ := w9.add w10 (by decide)
  obtain ⟨_, h12, w12⟩ := wn.mul w11 (by decide)
  obtain ⟨_, h13, w13⟩ := wn.mul wd (by decide)
  obtain ⟨_, h14, w14⟩ := wm.mul wy (by decide)
  obtain ⟨_, h15, w15⟩ := w13.add w14 (by decide)
  obtain ⟨_, h16, w16⟩ := fifteen.mul w15 (by decide)
  obtain ⟨_, h17, w17⟩ := fifteen.mul wn (by decide)
  obtain ⟨_, h18, w18⟩ := four.mul wx (by decide)
  obtain ⟨_, h19, w19⟩ := w18.sub wq (by decide)
  obtain ⟨_, h20, w20⟩ := w17.mul w19 (by decide)
  obtain ⟨_, h21, w21⟩ := seven.mul wn (by decide)
  obtain ⟨_, h22, w22⟩ := w21.mul wq (by decide)
  obtain ⟨_, h23, w23⟩ := wn.mul wy (by decide)
  obtain ⟨_, h24, w24⟩ := w2.add w23 (by decide)
  obtain ⟨_, h25, w25⟩ := twenty.mul w24 (by decide)
  obtain ⟨_, h26, w26⟩ := w22.sub w25 (by decide)
  obtain ⟨_, h27, w27⟩ := wm.mul wx (by decide)
  obtain ⟨_, h28, w28⟩ := w13.sub w27 (by decide)
  obtain ⟨_, h29, w29⟩ := fifteen.mul w28 (by decide)
  obtain ⟨_, h30, w30⟩ := four.mul wz (by decide)
  obtain ⟨_, h31, w31⟩ := two.mul wy (by decide)
  obtain ⟨_, h32, w32⟩ := three.mul wd (by decide)
  obtain ⟨_, h33, w33⟩ := w30.sub w32 (by decide)
  obtain ⟨_, ha, ea⟩ := positive_eq (w8.widen (by decide)) (w12.widen (by decide))
    (w16.widen (by decide)) (wh.widen (by decide)) (wp.widen (by decide))
    (w30.widen (by decide)) (w31.widen (by decide))
  obtain ⟨_, hb, eb⟩ := positive_eq (w20.widen (by decide)) (w26.widen (by decide))
    (w29.widen (by decide)) (wh.widen (by decide)) (wp.widen (by decide))
    (w33.widen (by decide)) (w31.widen (by decide))
  simp only [endpoint, lift, bind_tc_ok, h0, h1, hh, hp, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
    h26, h27, h28, h29, h30, h31, ha, h32, h33, hb]
  refine ⟨_,rfl,?_⟩
  rw [Bool.and_eq_true, ea, eb]
  exact blocks (by exact_mod_cast hq) (by exact_mod_cast hl) hn

noncomputable def contrast (p : Profile) : ℝ := p.contrast_num.val / (p.contrast_den.val : ℝ)

noncomputable def decodeSplit (w : SplitDesign) : HallContrast.SplitDesign :=
  ⟨decode w.slow, w.fast_x.val / (w.slow.denominator.val : ℝ),
    w.fast_y.val / (w.slow.denominator.val : ℝ)⟩

/-- Every field combination returns a result, including malformed inputs and
rejected designs. Success is equivalent to the four real strict block tests
together with the denominator and rate checks. -/
theorem split_replay (p : Profile) (w : SplitDesign) :
    ∃ out, verify_split p w = .ok out ∧ (out = .Ok () ↔
      0 < p.contrast_den.val ∧ 0 < w.slow.denominator.val ∧ 3 ≤ p.rate.val ∧
      HallContrast.SplitDesign.Strict (decodeSplit w) (contrast p) ((p.rate.val : ℝ)^2)⁻¹) := by
  unfold verify_split
  by_cases hd : p.contrast_den = 0#u8
  · simp [hd]
  by_cases hq : w.slow.denominator = 0#u16
  · simp [hd,hq]
  by_cases hl : p.rate < 3#u8
  · have hr : ¬ 3 ≤ p.rate.val := by scalar_tac
    simp [hd,hq,hl,hr]
  have hd' : 0 < p.contrast_den.val := by scalar_tac
  have hq' : 0 < w.slow.denominator.val := by scalar_tac
  have hl' : 3 ≤ p.rate.val := by scalar_tac
  have hrate : 0 < p.rate.val := by omega
  have one : Word 1#i128 1 1 := ⟨by norm_num, by decide⟩
  obtain ⟨s, hs, es⟩ := endpoint_eq hq' hrate (by norm_num : (0 : ℝ) < 1)
    (one.widen (by decide)) (one.widen (by decide))
  rw [div_one] at es
  obtain ⟨_, hn, wn⟩ := three.mul (Word.ofU8 p.contrast_den) (by decide)
  obtain ⟨_, hi, wi⟩ := two.mul (Word.ofU8 p.contrast_num) (by decide)
  obtain ⟨_, hm, wm⟩ := wn.add wi (by decide)
  have hn' : (0 : ℝ) < 3*p.contrast_den.val := by positivity
  obtain ⟨f, hf, ef⟩ := endpoint_eq
    (w := { w.slow with x := w.fast_x, y := w.fast_y }) hq' hrate hn' wm wn
  have er : (3*(p.contrast_den.val : ℝ) + 2*p.contrast_num.val) / (3*p.contrast_den.val) =
      HallContrast.ratio (contrast p) := by
    unfold HallContrast.ratio contrast
    field_simp
  rw [er] at ef
  have eq : HallContrast.SplitDesign.Strict (decodeSplit w) (contrast p) ((p.rate.val : ℝ)^2)⁻¹ ↔
      s = true ∧ f = true := by rw [es, ef, and_assoc]; rfl
  simp only [if_neg hd, if_neg hq, if_neg hl, hs, lift, hn, hi, hm, hf, bind_tc_ok, eq]
  cases s <;> cases f <;> simp [hd', hq', hl']

theorem split_accepts_iff {p : Profile} {w : SplitDesign} :
    verify_split p w = .ok (.Ok ()) ↔
      0 < p.contrast_den.val ∧ 0 < w.slow.denominator.val ∧ 3 ≤ p.rate.val ∧
      (decodeSplit w).Strict (contrast p) ((p.rate.val : ℝ)^2)⁻¹ := by
  obtain ⟨out, ho, he⟩ := split_replay p w
  rw [ho, Result.ok.injEq, he]

theorem nearest_of_accept {p : Profile} {w : SplitDesign} (h : verify_split p w = .ok (.Ok ())) :
    HallSixLayer.Locality.Nearest true (contrast p) p.rate.val := by
  obtain ⟨_,_,hl,hs⟩ := split_accepts_iff.mp h
  exact HallSixLayer.Locality.nearest_iff.mpr
    ⟨by exact_mod_cast (show 0 < p.rate.val by omega), decodeSplit w, hs⟩

/-- The common checker is the diagonal restriction of split replay. -/
theorem replay (p : Profile) (w : Design) :
    ∃ out, verify p w = .ok out ∧ (out = .Ok () ↔
      0 < p.contrast_den.val ∧ 0 < w.denominator.val ∧ 3 ≤ p.rate.val ∧
      HallContrast.Strict (decode w) (contrast p) ((p.rate.val : ℝ)^2)⁻¹) :=
  split_replay p ⟨w,w.x,w.y⟩

/-- Exact decision for this supplied design at both endpoints. -/
theorem accepts_iff {p : Profile} {w : Design} :
    verify p w = .ok (.Ok ()) ↔
      0 < p.contrast_den.val ∧ 0 < w.denominator.val ∧ 3 ≤ p.rate.val ∧
      HallContrast.Strict (decode w) (contrast p) ((p.rate.val : ℝ)^2)⁻¹ := by
  obtain ⟨out, ho, he⟩ := replay p w
  rw [ho, Result.ok.injEq, he]

/-- Every success certifies the supplied design at both endpoints. -/
theorem accepted {p : Profile} {w : Design} (h : verify p w = .ok (.Ok ())) :
    0 < p.contrast_den.val ∧ 0 < w.denominator.val ∧ 3 ≤ p.rate.val ∧
    HallContrast.Strict (decode w) (contrast p) ((p.rate.val : ℝ)^2)⁻¹ :=
  accepts_iff.mp h

theorem common_of_accept {p : Profile} {w : Design} (h : verify p w = .ok (.Ok ())) :
    HallContrast.Common true (contrast p) p.rate.val := by
  obtain ⟨_, _, hl, hs⟩ := accepted h
  exact (HallContrast.strict_iff (by exact_mod_cast (show 0 < p.rate.val by omega))).2 ⟨_, hs⟩

/-- The first feasible integer rate at contrast 13/25 fits the public fields. -/
theorem rate22_accepted :
    verify ⟨13#u8, 25#u8, 22#u8⟩
      ⟨771#i16, (-1007)#i16, 1523#i16, 1021#i16, 2991#u16⟩ = .ok (.Ok ()) := by
  rfl

open HallSixLayer

/-- The decoded witness itself pulls back to strict live-space storage. -/
theorem physical_of_accept {p : Profile} {w : Design} (h : verify p w = .ok (.Ok ())) :
    Feasible true (contrast p) p.rate.val
      (pullback (fun _ => (HallContrast.sparse (decode w) p.rate.val).mulVec)) := by
  obtain ⟨_, _, hl, hs⟩ := accepted h
  have h3 : 3 ≤ (p.rate.val : ℝ) := by exact_mod_cast hl
  have hp : (p.rate.val : ℝ) ≠ 0 := by linarith
  have hU := HallContrast.sparse_symm (decode w) p.rate.val
  obtain ⟨hlo,hhi⟩ := HallContrast.sparse_bounds hp (hs.weak.uniform_small (by positivity))
  exact (common_iff _ _ _ _).mpr
    ⟨(feasible4_iff hU _ _ _).mpr ⟨hlo,hhi,HallContrast.sparse_posDef hp hs.1 hs.2.1⟩,
     (feasible4_iff hU _ _ _).mpr ⟨hlo,hhi,HallContrast.sparse_posDef hp hs.2.2.1 hs.2.2.2⟩⟩

theorem stencil_of_accept {p : Profile} {w : Design} (h : verify p w = .ok (.Ok ())) :
    Feasible true (contrast p) p.rate.val (commonStencil (decode w) p.rate.val) :=
  (physical_of_accept h).congr fun _ hq => commonStencil_pullback _ _ hq

end Mhd.HallContrastReplay
