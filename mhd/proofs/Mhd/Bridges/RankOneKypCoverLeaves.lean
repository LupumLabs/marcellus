import Mhd.Bridges.RankOneKypCoverInterval
import Mhd.Frontiers.RankOneKypCapped

/-! Each accepted leaf contradicts a necessary condition on the same scaled storage. -/

namespace Mhd.RankOneKypCover

open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypCover.terminal_cover kernel
open RankOneKypWitnessArithmetic (bind_eq_ok mul_val)

set_option autoImplicit false

open RankOneKypSparseLift RankOneKypCapped

noncomputable section

structure Inside (c : Cell) (s : ScaledStorage) (a b ρ : ℝ) : Prop where
  left : Contains c.a a
  right : Contains c.b b
  ratio : Contains c.rho ρ
  x : Contains c.x s.X
  z : Contains c.z s.Z
  v : Contains c.v s.V
  t : Contains c.t s.T

variable {c : Cell} {s : ScaledStorage} {a b ρ C : ℝ} {rules : Rules} {cap : I128}

private theorem bind_success {α β : Type} {m : Result α} {f : α → Result β} {b : β} :
    (do let a ← m; f a) = ok b ↔ ∃ a, m = ok a ∧ f a = ok b := by
  refine ⟨bind_eq_ok, ?_⟩
  rintro ⟨a, ha, hf⟩
  simpa only [ha, bind_tc_ok] using hf

private def frequency (e : Endpoint) (ρ : ℝ) : ℝ :=
  match e with
  | .Lower => 1
  | .Upper => ρ

variable {e : Endpoint} {i j k : Interval}

private theorem at_endpoint (hp : Candidate C s a b ρ) (ep : Endpoint) :
    s.tests a b (frequency ep ρ) (gamma C ρ) := by
  cases ep
  · exact hp.tests.1
  · exact hp.tests.2

private theorem multiplier_holds (hr : Holds i (10000 * ρ)) (h : multiplier e i = ok j) :
    Holds j (10000 * frequency e ρ) := by
  cases e
  · cases h
    norm_num [Holds, frequency]
  · cases h
    exact hr

private theorem penalty_holds (hc : 0 < C) (hr : Holds i (10000 * ρ)) (h : penalty i = ok j) :
    Holds j (weight C ρ) := by
  rw [weight_eq hc]
  simp only [penalty, bind_success] at h
  obtain ⟨_, hp, _, hs, _, hd, _, hm, h⟩ := h
  convert (hr.mul ((point_holds hp).sub (hr.scale hs) hd) hm).scale h using 1
  norm_num
  ring

private theorem excluded_sound {m : RankOneKypSparseLift.Block} {r : ℝ} {l g : Interval}
    (hi : Inside c s a b ρ) (hp : Candidate rules.cap.val s a b ρ)
    (hr : Holds l (10000 * r)) (hg : Holds g (weight rules.cap.val ρ))
    (hm : Bounded m s r (gamma rules.cap.val ρ))
    (hx : Holds i (factor rules.cap.val * (m.d₁ - gamma rules.cap.val ρ * m.u ^ 2)))
    (hy : Holds j (factor rules.cap.val * (m.d₂ - gamma rules.cap.val ρ * m.v ^ 2)))
    (hz : Holds k (factor rules.cap.val * (m.off - gamma rules.cap.val ρ * m.u * m.v)))
    (h : excluded c rules l g ⟨i, j, k⟩ = ok true) : False := by
  have hd := hm.scaled hp.pos
  unfold excluded at h
  split at h
  · simp only [bind_success] at h
    obtain ⟨_, hz', _, hv, _, ht, _, hn, _, hrz, _, hs, _, h1, _, hp1, _, hd1,
      _, hzz, _, hvv, _, hsum, _, hpen, top, htop, _, h2, _, hp2, _, hd2,
      _, htt, _, hgt, _, htwice, bot, hbot, _, hx', _, hy', h⟩ := h
    have Z := hi.z.wide hz'
    have V := hi.v.wide hv
    have T := hi.t.wide ht
    have rz := (hr.mul Z hrz).scale hs
    have hu : Holds top (factor rules.cap.val * topSum s r (gamma rules.cap.val ρ)) := by
      convert (rz.sub (point_holds hp1) hd1).sub
        (hg.mul ((Z.mul Z hzz).add (V.mul V hvv) hsum) hpen) htop using 1
      norm_num [mul_val hn, mul_val h1, topSum, factor, weight]
      ring
    have hv' : Holds bot (factor rules.cap.val * bottomSum s r (gamma rules.cap.val ρ)) := by
      convert ((point_holds hp2).sub rz hd2).sub
        ((hg.mul (T.mul T htt) hgt).scale htwice) hbot using 1
      norm_num [mul_val hn, mul_val h2, bottomSum, factor, weight]
      ring
    have hf := (factor_pos hp.pos).le
    have X := hx.limit hu hd.1 (mul_le_mul_of_nonneg_left hm.top hf) hx'
    have Y := hy.limit hv' hd.2.1 (mul_le_mul_of_nonneg_left hm.bottom hf) hy'
    split at h
    · exact X.nonempty (by assumption)
    split at h
    · exact Y.nonempty (by assumption)
    exact minor_sound X Y hz hd h
  · exact minor_sound hx hy hz hd h

theorem block14_sound (hp : Candidate rules.cap.val s a b ρ) (hi : Inside c s a b ρ)
    (h : block14 c e rules = ok true) : False := by
  simp only [block14, bind_success] at h
  obtain ⟨_, ha, _, hb, _, hx, _, hz, _, hv, _, ht, _, hρ, _, hr, _, hg, _, hn,
    _, h0, _, h1, _, h2, _, h3, _, h4, _, h1p, _, h5, _, htop, _, h6, _, h7, _, h8, _, h2p, _, h9,
    _, hbot, _, hhalf, _, h10, _, h11, _, h12, _, h13, _, h14, _, h15, _, hcross,
    _, h16, _, h17, _, h18, _, h19, _, h20, _, h21, _, h22, _, h23, _, h24, h⟩ := h
  have A := hi.left.wide ha
  have B := hi.right.wide hb
  have X := hi.x.wide hx
  have Z := hi.z.wide hz
  have V := hi.v.wide hv
  have T := hi.t.wide ht
  have R := multiplier_holds (hi.ratio.wide hρ) hr
  have G := penalty_holds hp.pos (hi.ratio.wide hρ) hg
  have top := ((R.mul ((Z.scale h0).sub (A.mul X h1) h2) h3).scale h4).sub (point_holds h5) htop
  have bot := ((R.mul (B.mul T h6) h7).scale h8).add (point_holds h9) hbot
  have diff := ((B.mul Z h10).sub (A.mul V h11) h12).add (T.scale h13) h14
  have cross := (R.mul diff h15).scale hcross
  refine excluded_sound hi hp R G (both (at_endpoint hp e)).1 ?_ ?_ ?_ h
  · convert top.sub (G.mul (Z.mul Z h16) h17) h18 using 1
    norm_num [mul_val hn, mul_val h1p, factor, weight, ScaledStorage.block14]
    ring
  · convert bot.sub (G.mul (T.mul T h19) h20) h21 using 1
    norm_num [mul_val hn, mul_val h2p, factor, weight, ScaledStorage.block14]
    ring
  · convert cross.sub (G.mul (Z.mul T h22) h23) h24 using 1
    norm_num [mul_val hhalf, factor, weight, ScaledStorage.block14]
    ring

theorem block23_sound (hp : Candidate rules.cap.val s a b ρ) (hi : Inside c s a b ρ)
    (h : block23 c e rules = ok true) : False := by
  simp only [block23, bind_success] at h
  obtain ⟨_, ha, _, hb, _, hx, _, hz, _, hv, _, ht, _, hρ, _, hr, _, hg, _, hn,
    _, h0, _, h1, _, h2, _, h1p, _, h3, _, htop, _, h2p, _, h4, _, h5, _, h6, _, h7, _, h8, _, h9,
    _, hbot, _, hhalf, _, h10, _, h11, _, h12, _, h13, _, h14, _, h15, _, hcross,
    _, h16, _, h17, _, h18, _, h19, _, h20, _, h21, _, h22, _, h23, _, h24, h⟩ := h
  have A := hi.left.wide ha
  have B := hi.right.wide hb
  have X := hi.x.wide hx
  have Z := hi.z.wide hz
  have V := hi.v.wide hv
  have T := hi.t.wide ht
  have R := multiplier_holds (hi.ratio.wide hρ) hr
  have G := penalty_holds hp.pos (hi.ratio.wide hρ) hg
  have top := ((R.mul (A.mul X h0) h1).scale h2).sub (point_holds h3) htop
  have bot := (point_holds h4).sub ((R.mul ((Z.scale h5).add (B.mul T h6) h7) h8).scale h9) hbot
  have diff := ((A.mul Z h10).sub (B.mul V h11) h12).sub (X.scale h13) h14
  have cross := (R.mul diff h15).scale hcross
  refine excluded_sound hi hp R G (both (at_endpoint hp e)).2 ?_ ?_ ?_ h
  · convert top.sub (G.mul (V.mul V h16) h17) h18 using 1
    norm_num [mul_val hn, mul_val h1p, factor, weight, ScaledStorage.block23]
    ring
  · convert bot.sub (G.mul (T.mul T h19) h20) h21 using 1
    norm_num [mul_val hn, mul_val h2p, factor, weight, ScaledStorage.block23]
    ring
  · convert cross.sub (G.mul (V.mul T h22) h23) h24 using 1
    norm_num [mul_val hhalf, factor, weight, ScaledStorage.block23]
    ring

theorem budget_sound (hp : Candidate cap.val s a b ρ) (hi : Inside c s a b ρ)
    (h : budget c cap = ok true) : False := by
  simp only [budget, bind_success] at h
  obtain ⟨_, hr, _, hz, _, hv, _, ht, _, hzz, _, hvv, _, hsum, _, htrans,
    _, htt, _, hscale, _, hadd, _, hmul, cost, hcost, bound, hbound, h⟩ := h
  have R := hi.ratio.wide hr
  have Z := hi.z.wide hz
  have V := hi.v.wide hv
  have T := hi.t.wide ht
  have transverse := R.mul ((Z.mul Z hzz).add (V.mul V hvv) hsum) htrans
  have hc := ((R.mul (transverse.add ((T.mul T htt).scale hscale) hadd) hmul).scale hcost).1
  have hl : bound.val < cost.lo.val := of_decide_eq_true (Result.ok.inj h)
  rw [mul_val hbound] at hl
  norm_num at hl
  have hu : (100000000000000 : ℝ) * cap.val < cost.lo.val := by exact_mod_cast hl
  norm_num at hc
  linarith only [hu, hc, hp.cost]

private theorem square_span {u : Span} {r : ℝ} (hi : Contains u r)
    (hl : u.lo ≥ 7400#i16) (hu : u.hi ≤ 7600#i16) : 37 / 50 ≤ r ∧ r ≤ 19 / 25 := by
  have hl' : (7400 : ℝ) ≤ u.lo.val := by exact_mod_cast (show 7400 ≤ u.lo.val from hl)
  have hu' : (u.hi.val : ℝ) ≤ 7600 := by exact_mod_cast (show u.hi.val ≤ 7600 from hu)
  constructor <;> linarith only [hi.1, hi.2, hl', hu']

theorem dual_sound (hp : Candidate cap.val s a b ρ) (hi : Inside c s a b ρ)
    (h : dual c cap = ok true) : False := by
  unfold dual at h
  split at h <;> [skip; cases h]
  have hc : (cap.val : ℝ) ≤ 201 := by exact_mod_cast (show cap.val ≤ 201 by assumption)
  split at h <;> [skip; cases h]
  split at h <;> [skip; cases h]
  split at h <;> [skip; cases h]
  split at h <;> [skip; cases h]
  obtain ⟨ha, hb⟩ := square_span hi.left (by assumption) (by assumption)
  refine hp.dual hc ⟨ha, hb, square_span hi.right (by assumption) (by assumption)⟩ ?_
  have hu : c.rho.hi.val ≤ 10300 := of_decide_eq_true (Result.ok.inj h)
  have hu' : (c.rho.hi.val : ℝ) ≤ 10300 := by exact_mod_cast hu
  linarith only [hu', hi.ratio.2]

end
end Mhd.RankOneKypCover
