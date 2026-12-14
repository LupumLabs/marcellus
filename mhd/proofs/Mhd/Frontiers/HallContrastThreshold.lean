import Mhd.Frontiers.HallContrastBlocks
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp

/-!
# A sharp common Hall threshold by compactness

The nonnegative contrasts with a weak affine design have a greatest element.
Strict curvature of the two determinants in the rate, followed by a small
change of design, characterizes the strict interval. A rank-one penalty on
the left block rules out finite-rate attainment without any root isolation.
-/

namespace Mhd.HallContrast

noncomputable section

open Filter Topology Set

variable {p q : Design} {B : Block} {c t ε : ℝ}

def Block.det (B : Block) : ℝ := B.a * B.b - B.d^2

theorem Block.Weak.det_nonneg (h : B.Weak) : 0 ≤ B.det := by
  unfold det
  rcases h.diagonal.1.eq_or_lt with ha|ha
  · have he := h (-(B.b+1)) B.d
    unfold eval at he
    rw [← ha] at he ⊢
    nlinarith only [he, sq_nonneg B.d, mul_nonneg h.diagonal.2 (sq_nonneg B.d)]
  · apply nonneg_of_mul_nonneg_right _ ha
    have he := h B.d (-B.a)
    unfold eval at he
    linarith only [he]

theorem Block.Weak.strict_of_det_pos (h : B.Weak) (hd : 0 < B.det) : B.Strict := by
  refine ⟨h.diagonal.1.lt_of_ne ?_, hd⟩
  intro he
  unfold det at hd
  rw [← he] at hd
  nlinarith only [hd, sq_nonneg B.d]

theorem Block.strict_of_positive (h : ∀ u v, u ≠ 0 ∨ v ≠ 0 → 0 < B.eval u v) :
    B.Strict := by
  have ha : 0 < B.a := by simpa [eval] using h 1 0 (.inl one_ne_zero)
  refine ⟨ha, pos_of_mul_pos_right ?_ ha.le⟩
  have he := h (-B.d) B.a (.inr ha.ne')
  unfold eval at he
  linarith only [he]

private abbrev Point := ℝ × ℝ × ℝ × ℝ × ℝ

private def unpack (x : Point) : Design :=
  ⟨x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩

private def feasible : Set Point :=
  Icc (0,1/4,-(7/20),1/2,0) (3/5,9/20,-(3/20),7/10,7/10) ∩
    {x | Weak (unpack x) x.1 0}

private theorem closed_block {f : Point → Block}
    (hf : ∀ u v, Continuous fun x => (f x).eval u v) :
    IsClosed {x | (f x).Weak} := by
  simp only [Block.Weak, setOf_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_le continuous_const (hf u v)

private theorem feasible_compact : IsCompact feasible := by
  refine isCompact_Icc.inter_right ?_
  simp only [Weak, setOf_and]
  refine IsClosed.inter (closed_block ?_) (IsClosed.inter (closed_block ?_)
    (IsClosed.inter (closed_block ?_) (closed_block ?_)))
  all_goals
    intro u v
    simp only [left, right, Block.eval, Block.penalize, ratio, unpack]
    fun_prop

theorem Weak.contrast_bound (h : Weak p c 0) (hc : 0 ≤ c) : c ≤ 3/5 := by
  have ha := h.2.2.1.diagonal.2
  have hb := h.2.2.2.diagonal.2
  norm_num [left, right, Block.penalize, ratio] at ha hb
  have hz := h.bounds.2.2.2.2.1
  linarith only [ha, hb, hz, mul_nonneg hc (sub_nonneg.mpr hz)]

private theorem mem_feasible (h : Weak p c 0) (hc : 0 ≤ c) :
    (c,p.X,p.Y,p.Z,p.L) ∈ feasible := by
  obtain ⟨a,b,d,e,f,g,i,j⟩ := h.bounds
  exact ⟨⟨⟨hc,a,d,f,i⟩,h.contrast_bound hc,b,e,g,j⟩,h⟩

private def center : Design := ⟨3/10,-(3/10),3/5,3/10⟩

private theorem center_strict : Strict center 0 0 := by
  norm_num [center, Strict, Block.Strict, left, right, Block.penalize, ratio]

private theorem greatest_exists :
    ∃ k : ℝ, 0 ≤ k ∧ (∃ p, Weak p k 0) ∧ ∀ c, 0 ≤ c → (∃ p, Weak p c 0) → c ≤ k := by
  obtain ⟨x,hx,hmax⟩ := feasible_compact.exists_isMaxOn
    ⟨_, mem_feasible center_strict.weak le_rfl⟩ continuous_fst.continuousOn
  refine ⟨x.1,hx.1.1.1,⟨unpack x,hx.2⟩,?_⟩
  rintro c hc ⟨p,hp⟩
  exact hmax (mem_feasible hp hc)

/-- Greatest nonnegative contrast admitting a common weak affine design. -/
def critical : ℝ := greatest_exists.choose

theorem critical_nonneg : 0 ≤ critical := greatest_exists.choose_spec.1

theorem critical_weak : ∃ p, Weak p critical 0 := greatest_exists.choose_spec.2.1

theorem weak_iff_le_critical (hc : 0 ≤ c) : (∃ p, Weak p c 0) ↔ c ≤ critical := by
  refine ⟨greatest_exists.choose_spec.2.2 c hc, fun h => ?_⟩
  obtain ⟨p,hp⟩ := critical_weak
  exact ⟨p,hp.interpolate hc h⟩

theorem Block.eventually_strict {f : ℝ → Block} (hf : (f c).Strict)
    (ha : Continuous fun x => (f x).a) (hd : Continuous fun x => (f x).det) :
    ∀ᶠ x in 𝓝 c, (f x).Strict :=
  (continuousAt_const.eventually_lt ha.continuousAt hf.1).and
    (continuousAt_const.eventually_lt hd.continuousAt hf.2)

theorem Strict.lt_critical (hc : 0 ≤ c) (h : Strict p c 0) : c < critical := by
  have hl : ∀ᶠ x in 𝓝 c, (left p (ratio x) 0).Strict := by
    apply Block.eventually_strict (f := fun x => left p (ratio x) 0) h.2.2.1 <;>
      simp only [left, Block.penalize, Block.det, ratio] <;> fun_prop
  have hr : ∀ᶠ x in 𝓝 c, (right p (ratio x) 0).Strict := by
    apply Block.eventually_strict (f := fun x => right p (ratio x) 0) h.2.2.2 <;>
      simp only [right, Block.penalize, Block.det, ratio] <;> fun_prop
  have hg : ∀ᶠ x in 𝓝[>] c, c < x := self_mem_nhdsWithin
  obtain ⟨x,hx,l,r⟩ := (hg.and ((hl.and hr).filter_mono nhdsWithin_le_nhds)).exists
  exact hx.trans_le ((weak_iff_le_critical (hc.trans hx.le)).mp
    ⟨p,h.1.weak,h.2.1.weak,l.weak,r.weak⟩)

theorem critical_pos : 0 < critical := center_strict.lt_critical le_rfl

/-- Strict continuous tests at every contact hold uniformly on the
whole affine feasible set as contrast approaches the threshold. -/
theorem eventually_positive_of_contact {f : Design → ℝ}
    (hf : Continuous fun x : ℝ × ℝ × ℝ × ℝ => f ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩)
    (h : ∀ q, Weak q critical 0 → 0 < f q) :
    ∀ᶠ c in 𝓝[<] critical, ∀ q, Weak q c 0 → 0 < f q := by
  let bad := feasible ∩ {x | f (unpack x) ≤ 0}
  have hc : ∀ᶠ c in 𝓝[<] critical, 0 < c :=
    (eventually_gt_nhds critical_pos).filter_mono nhdsWithin_le_nhds
  by_cases hn : bad.Nonempty
  · have hk : IsCompact bad :=
      feasible_compact.inter_right (isClosed_le (hf.comp continuous_snd) continuous_const)
    obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn hn continuous_fst.continuousOn
    have hle := (weak_iff_le_critical hx.1.1.1.1).mp ⟨unpack x,hx.1.2⟩
    have hlt : x.1 < critical := hle.lt_of_ne fun he =>
      (h (unpack x) (he ▸ hx.1.2)).not_ge hx.2
    filter_upwards [hc,(eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds] with c hc hx'
    intro q hq
    exact lt_of_not_ge fun hn => hx'.not_ge
      (hmax (a := (c,q.X,q.Y,q.Z,q.L)) ⟨mem_feasible hq hc.le,hn⟩)
  · filter_upwards [hc] with c hc
    intro q hq
    exact lt_of_not_ge fun hbad => hn ⟨_,mem_feasible hq hc.le,hbad⟩

/-- Segment in the four normalized design variables. -/
def blend (p q : Design) (t : ℝ) : Design :=
  ⟨(1-t)*p.X+t*q.X, (1-t)*p.Y+t*q.Y, (1-t)*p.Z+t*q.Z, (1-t)*p.L+t*q.L⟩

def Block.blend (B C : Block) (t : ℝ) : Block :=
  ⟨(1-t)*B.a+t*C.a, (1-t)*B.b+t*C.b, (1-t)*B.d+t*C.d⟩

theorem left_blend (p q : Design) (r t : ℝ) :
    left (blend p q t) r 0 = (left p r 0).blend (left q r 0) t := by
  simp only [left, blend, Block.blend, Block.penalize]
  congr 1 <;> ring

theorem right_blend (p q : Design) (r t : ℝ) :
    right (blend p q t) r 0 = (right p r 0).blend (right q r 0) t := by
  simp only [right, blend, Block.blend, Block.penalize]
  congr 1 <;> ring

theorem Block.eval_blend (B C : Block) (t u v : ℝ) :
    (B.blend C t).eval u v = (1-t)*B.eval u v+t*C.eval u v := by
  unfold blend eval
  ring

theorem Block.Weak.improve {C : Block} (h : B.Weak) (hs : B.Strict ∨ C.Strict) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (B.blend C t).Strict := by
  rcases hs with hp|hq
  · have hp0 : (B.blend C 0).Strict := by simpa [blend] using hp
    exact (Block.eventually_strict (f := B.blend C) hp0
      (by unfold blend; fun_prop) (by unfold det blend; fun_prop)).filter_mono nhdsWithin_le_nhds
  · have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have ht' := (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [ht,ht'] with t h0 h1
    apply Block.strict_of_positive
    intro u v huv
    rw [eval_blend]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1.le) (h u v))
      (mul_pos h0 (hq.positive u v huv))

/-- A feasible point can be improved if another design is strict on every
block where the first might be singular. -/
theorem Weak.improve (h : Weak p c 0) (q : Design)
    (a : (left p 1 0).Strict ∨ (left q 1 0).Strict)
    (b : (right p 1 0).Strict ∨ (right q 1 0).Strict)
    (d : (left p (ratio c) 0).Strict ∨ (left q (ratio c) 0).Strict)
    (e : (right p (ratio c) 0).Strict ∨ (right q (ratio c) 0).Strict) :
    ∃ s, Strict s c 0 := by
  obtain ⟨t,ht⟩ := ((h.1.improve a).and ((h.2.1.improve b).and
    ((h.2.2.1.improve d).and (h.2.2.2.improve e)))).exists
  exact ⟨blend p q t, by simpa only [Strict, left_blend, right_blend] using ht⟩

/-- The two determinant parabolas have strictly negative leading coefficients,
so the upper blocks are strict at every interior contrast. -/
theorem Weak.interior (h : Weak p c 0) (ht : 0 < t) (htc : t < c) :
    (left p (ratio t) 0).Strict ∧ (right p (ratio t) 0).Strict := by
  have hw := h.interpolate ht.le htc.le
  have hc := ht.trans htc
  have hs := mul_pos (mul_pos hc ht) (sub_pos.mpr htc)
  have hx : 0 < p.X := by linarith only [h.bounds.1]
  have hy : p.Y < 0 := by linarith only [h.bounds.2.2.2.1]
  constructor
  · apply hw.2.2.1.strict_of_det_pos
    apply pos_of_mul_pos_right _ hc.le
    have a := mul_nonneg (sub_nonneg.mpr htc.le) h.1.det_nonneg
    have b := mul_nonneg ht.le h.2.2.1.det_nonneg
    norm_num [Block.det, left, ratio, Block.penalize] at a b ⊢
    linarith only [a,b,mul_pos hs (sq_pos_of_ne_zero hy.ne)]
  · apply hw.2.2.2.strict_of_det_pos
    apply pos_of_mul_pos_right _ hc.le
    have a := mul_nonneg (sub_nonneg.mpr htc.le) h.2.1.det_nonneg
    have b := mul_nonneg ht.le h.2.2.2.det_nonneg
    norm_num [Block.det, right, ratio, Block.penalize] at a b ⊢
    linarith only [a,b,mul_pos hs (sq_pos_of_ne_zero hx.ne')]

theorem strict_iff_lt_critical (hc : 0 ≤ c) : (∃ p, Strict p c 0) ↔ c < critical := by
  constructor
  · rintro ⟨p,hp⟩
    exact hp.lt_critical hc
  · intro h
    rcases hc.eq_or_lt with he|hp
    · exact he ▸ ⟨center,center_strict⟩
    obtain ⟨p,hw⟩ := critical_weak
    obtain ⟨hl,hr⟩ := hw.interior hp h
    exact (hw.interpolate hc h.le).improve center (.inr center_strict.1)
      (.inr center_strict.2.1) (.inl hl) (.inl hr)

/-- If a singular left block survived the penalty, its null test would also
annihilate the derivative in the rate. Its determinant would then be strictly
negative at any other rate. -/
theorem left_strict_of_penalty {r s : ℝ} (hr : (left p r ε).Weak)
    (hs : (left p s 0).Weak) (he : 0 < ε) (hrs : s ≠ r) (hy : p.Y ≠ 0) :
    (left p r 0).Strict := by
  have hw : (left p r 0).Weak := Block.Weak.relax hr he.le
  apply hw.strict_of_det_pos
  by_contra! hn
  have hd := le_antisymm hn hw.det_nonneg
  let B := left p r 0
  have hzero : B.eval B.b (-B.d) = 0 := by
    change B.det = 0 at hd
    unfold Block.eval
    unfold Block.det at hd
    linarith only [congrArg (fun x => B.b * x) hd]
  have hp := hr B.b (-B.d)
  have hker : 4*p.Z/3*B.b + 2*p.Y/3*(-B.d) = 0 := by
    by_contra hne
    have hpos := mul_pos he (sq_pos_of_ne_zero hne)
    change (left p r 0).eval B.b (-B.d) = 0 at hzero
    simp only [left, Block.eval_penalize] at hzero hp
    linarith only [hzero,hp,hpos]
  have hn' := hs.det_nonneg
  have hk := congrArg (fun x => (s-r)*x) hker
  simp only [B, left, Block.penalize] at hk
  norm_num [left, Block.penalize, Block.det] at hd hn'
  linarith only [hd,hn',hk,sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hrs) hy)]

private theorem right_witness (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 7/5) :
    (right ⟨1,-3,0,0⟩ r 0).Strict := by
  norm_num [right, Block.penalize, Block.Strict]
  linarith only [sq_le_sq' (by linarith only [hr]) hr']

/-- Even weak feasibility with a positive penalty implies strict feasibility
of the unpenalized pencil, allowing the normalized design to change. -/
theorem Weak.strict_affine (h : Weak p c ε) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ q, Strict q c 0 := by
  rcases hc.eq_or_lt with hz|hp
  · exact hz ▸ ⟨center,center_strict⟩
  have hw := h.relax he.le
  have hy : p.Y ≠ 0 := by linarith only [hw.bounds.2.2.2.1]
  have hr : 1 < ratio c := by unfold ratio; linarith only [hp]
  have hr' : ratio c ≤ 7/5 := by unfold ratio; linarith only [hw.contrast_bound hc]
  exact hw.improve ⟨1,-3,0,0⟩
    (.inl (left_strict_of_penalty h.1 hw.2.2.1 he hr.ne' hy))
    (.inr (right_witness 1 le_rfl (by norm_num)))
    (.inl (left_strict_of_penalty h.2.2.1 hw.1 he hr.ne hy))
    (.inr (right_witness _ hr.le hr'))

theorem penalized_lt_critical (hc : 0 ≤ c) (he : 0 < ε) (h : Weak p c ε) :
    c < critical :=
  (strict_iff_lt_critical hc).mp (h.strict_affine hc he)

end
end Mhd.HallContrast
