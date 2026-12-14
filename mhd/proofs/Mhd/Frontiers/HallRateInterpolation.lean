import Mhd.Frontiers.HallContrastThreshold

/-! Interpolate normalized designs in squared rate. The mixed entries can
vary independently across the two modes. Sharing them gives common storage. -/

namespace Mhd.HallContrast
noncomputable section
open Filter Topology

/-- The two modes share Z and L by construction. -/
structure SplitDesign where
  slow : Design
  fastX : ℝ
  fastY : ℝ

namespace SplitDesign

def fast (P : SplitDesign) : Design := ⟨P.fastX, P.fastY, P.slow.Z, P.slow.L⟩

def common (p : Design) : SplitDesign := ⟨p,p.X,p.Y⟩

def Weak (P : SplitDesign) (c ε : ℝ) : Prop :=
  (left P.slow 1 ε).Weak ∧ (right P.slow 1 ε).Weak ∧
    (left P.fast (ratio c) ε).Weak ∧ (right P.fast (ratio c) ε).Weak

def Strict (P : SplitDesign) (c ε : ℝ) : Prop :=
  (left P.slow 1 ε).Strict ∧ (right P.slow 1 ε).Strict ∧
    (left P.fast (ratio c) ε).Strict ∧ (right P.fast (ratio c) ε).Strict

variable {P Q : SplitDesign} {p q : Design} {c ε l m n t : ℝ}

theorem Strict.weak (h : P.Strict c ε) : P.Weak c ε :=
  ⟨h.1.weak,h.2.1.weak,h.2.2.1.weak,h.2.2.2.weak⟩

theorem Weak.relax (h : P.Weak c ε) (he : 0 ≤ ε) : P.Weak c 0 :=
  ⟨Block.Weak.relax h.1 he, Block.Weak.relax h.2.1 he,
    Block.Weak.relax h.2.2.1 he, Block.Weak.relax h.2.2.2 he⟩

theorem Weak.slow (h : P.Weak c ε) : HallContrast.Weak P.slow 0 ε :=
  ⟨h.1,h.2.1,by simpa [ratio] using h.1,by simpa [ratio] using h.2.1⟩

/-- A slow-mode diagonal alone excludes the entire rate interval through two. -/
theorem slow_penalty_lt (h : (left p 1 ε).Weak ∧ (right p 1 ε).Weak)
    (he : 0 ≤ ε) : ε < 1/4 := by
  have hw : HallContrast.Weak p 0 ε := ⟨h.1,h.2,by simpa [ratio] using h⟩
  obtain ⟨hx,_,_,_,_,hZ,_⟩ := (hw.relax he).bounds
  have ha := h.1.diagonal.1
  norm_num [left,Block.penalize] at ha
  by_contra! ht
  linarith only [hx,hZ,ha,sq_nonneg (p.Z-7/10),
    mul_le_mul_of_nonneg_right ht (sq_nonneg p.Z)]

theorem Weak.two_lt (h : P.Weak c (l^2)⁻¹) (hl : 0 < l) : 2 < l := by
  have he := slow_penalty_lt ⟨h.1,h.2.1⟩ (inv_nonneg.mpr (sq_nonneg l))
  field_simp at he
  nlinarith

theorem Strict.nearby {f : ℝ → ℝ} (hf : Continuous f)
    (h : P.Strict c (f l)) : ∀ᶠ m in 𝓝 l, P.Strict c (f m) := by
  unfold Strict
  refine (Block.eventually_strict (f := fun m => left P.slow 1 (f m)) h.1 ?_ ?_).and
    ((Block.eventually_strict (f := fun m => right P.slow 1 (f m)) h.2.1 ?_ ?_).and
      ((Block.eventually_strict (f := fun m => left P.fast (ratio c) (f m))
        h.2.2.1 ?_ ?_).and (Block.eventually_strict
        (f := fun m => right P.fast (ratio c) (f m)) h.2.2.2 ?_ ?_)))
  all_goals simp only [left, right, Block.penalize, Block.det]; fun_prop

/-- The supporting affine tests for the negative square are exact at
the choice of test variable equal to the penalized coordinate over l². -/
private theorem support_le (a x z : ℝ) (hl : 0 < l) :
    a - 15/4*(l^2)⁻¹*x^2 ≤ a + 15/4*(l^2*z^2-2*x*z) := by
  field_simp
  linarith only [sq_nonneg (l^2*z-x)]

private theorem scalar_mix {a b x y : ℝ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : (1-t)*l^2 + t*m^2 ≤ n^2)
    (ha : 0 ≤ a - 15/4*(l^2)⁻¹*x^2) (hb : 0 < b - 15/4*(m^2)⁻¹*y^2) :
    0 < (1-t)*a + t*b - 15/4*(n^2)⁻¹*((1-t)*x+t*y)^2 := by
  let z := ((1-t)*x+t*y)/n^2
  have eq : (1-t)*a + t*b - 15/4*(n^2)⁻¹*((1-t)*x+t*y)^2 =
      (1-t)*a + t*b + 15/4*(n^2*z^2-2*((1-t)*x+t*y)*z) := by
    unfold z
    field_simp
    ring
  rw [eq]
  have h₁ := mul_nonneg (sub_nonneg.mpr ht') (ha.trans (support_le a x z hl))
  have h₂ := mul_pos ht (hb.trans_le (support_le b y z hm))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hr (sq_nonneg z)]

private theorem mix_left {r : ℝ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : (1-t)*l^2 + t*m^2 ≤ n^2)
    (hp : (left p r (l^2)⁻¹).Weak) (hq : (left q r (m^2)⁻¹).Strict) :
    (left (blend p q t) r (n^2)⁻¹).Strict := by
  apply Block.strict_of_positive
  intro u v huv
  have ha := hp u v
  have hb := hq.positive u v huv
  simp only [left, Block.eval_penalize] at ha hb ⊢
  convert scalar_mix hl hm hn ht ht' hr ha hb using 1
  unfold Block.eval blend
  ring

private theorem mix_right {r : ℝ} (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : (1-t)*l^2 + t*m^2 ≤ n^2)
    (hp : (right p r (l^2)⁻¹).Weak) (hq : (right q r (m^2)⁻¹).Strict) :
    (right (blend p q t) r (n^2)⁻¹).Strict := by
  apply Block.strict_of_positive
  intro u v huv
  have ha := hp u v
  have hb := hq.positive u v huv
  simp only [right, Block.eval_penalize] at ha hb ⊢
  convert scalar_mix hl hm hn ht ht' hr ha hb using 1
  unfold Block.eval blend
  ring

def mix (P Q : SplitDesign) (t : ℝ) : SplitDesign :=
  ⟨blend P.slow Q.slow t, (1-t)*P.fastX+t*Q.fastX, (1-t)*P.fastY+t*Q.fastY⟩

/-- A positive weight on a strict design suffices as long as the
interpolated squared rate stays below the requested squared rate. -/
theorem Weak.mix_rate (hp : P.Weak c (l^2)⁻¹) (hq : Q.Strict c (m^2)⁻¹)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : (1-t)*l^2 + t*m^2 ≤ n^2) :
    (mix P Q t).Strict c (n^2)⁻¹ :=
  ⟨mix_left (p := P.slow) (q := Q.slow) (r := 1) hl hm hn ht ht' hr hp.1 hq.1,
    mix_right (p := P.slow) (q := Q.slow) (r := 1) hl hm hn ht ht' hr hp.2.1 hq.2.1,
    mix_left (p := P.fast) (q := Q.fast) (r := ratio c) hl hm hn ht ht' hr hp.2.2.1 hq.2.2.1,
    mix_right (p := P.fast) (q := Q.fast) (r := ratio c) hl hm hn ht ht' hr hp.2.2.2 hq.2.2.2⟩

theorem mix_weight (hl : 0 < l) (hln : l < n) (m : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1-t)*l^2 + t*m^2 ≤ n^2 := by
  have ha : Continuous fun t : ℝ => (1-t)*l^2+t*m^2 := by fun_prop
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), (1-t)*l^2+t*m^2 < n^2 :=
    ha.continuousAt.eventually_lt continuousAt_const
      (by simpa using pow_lt_pow_left₀ hln hl.le (by norm_num : (2:ℕ) ≠ 0))
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht₀,ht₁,hr⟩ := (ht.and (((eventually_lt_nhds (zero_lt_one' ℝ)).and hb).filter_mono
    nhdsWithin_le_nhds)).exists
  exact ⟨t,ht₀,ht₁.le,hr.le⟩

end SplitDesign

/-- Extend the inverse-square penalty continuously below the excluded
rate so that compactness and openness both use globally continuous maps. -/
def ratePenalty (l : ℝ) := ((max 2 l)^2)⁻¹

theorem ratePenalty_eq (hl : 2 ≤ l) : ratePenalty l = (l^2)⁻¹ := by
  rw [ratePenalty, max_eq_right hl]

@[fun_prop]
theorem ratePenalty_continuous : Continuous ratePenalty := by
  unfold ratePenalty
  apply Continuous.inv₀ (by fun_prop)
  intro x
  exact (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) (le_max_left 2 x))).ne'

theorem SplitDesign.Strict.lower_rate {P : SplitDesign} {c l : ℝ}
    (h : P.Strict c (l^2)⁻¹) (hl : 0 < l) :
    ∃ m < l, 0 < m ∧ P.Strict c (m^2)⁻¹ := by
  have hb := h.weak.two_lt hl
  rw [← ratePenalty_eq hb.le] at h
  have hs := h.nearby ratePenalty_continuous
  have ht : ∀ᶠ m in 𝓝[<] l, m < l := self_mem_nhdsWithin
  obtain ⟨m,hml,hm,hs'⟩ := (ht.and (((eventually_gt_nhds hb).and hs).filter_mono
    nhdsWithin_le_nhds)).exists
  rw [ratePenalty_eq hm.le] at hs'
  exact ⟨m,hml,by linarith only [hm],hs'⟩

end
end Mhd.HallContrast
