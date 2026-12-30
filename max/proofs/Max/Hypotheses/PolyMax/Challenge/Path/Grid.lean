import Max.Hypotheses.PolyMax.Challenge.Path.Motion

/-! # A uniform grid on a ray

Use t = c − c/(1+x) to put the last regular configuration at infinity.
A small grid offset avoids all exceptional times simultaneously. The
width-two windows bound every jump, even if a step crosses a fold.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n k l : ℕ} {path : ℝ → P n} {c : ℝ}

/-- A sequence of regular counts with the smallest possible nonzero jumps. -/
structure Walk (n k l : ℕ) (K : ℕ → ℕ) : Prop where
  start : K 0 = k
  finish : ∀ᶠ j in atTop, K j = l
  parity : ∀ j, (K j + 1)%2 = n%2
  step : ∀ j, K j ≤ K (j+1) + 2 ∧ K (j+1) ≤ K j + 2

theorem Walk.visit {K : ℕ → ℕ} (h : Walk n k l K) {m : ℕ} (lo : l ≤ m) (hi : m ≤ k)
    (parity : (m+1)%2 = n%2) : ∃ j, K j = m := by
  obtain ⟨j,hj⟩ := h.finish.exists
  by_contra! avoid
  have gt (i : ℕ) : m < K i := by
    induction i with
    | zero => exact lt_of_le_of_ne (h.start.symm ▸ hi) (avoid 0).symm
    | succ i ih =>
      have := (h.step i).1
      have := h.parity i
      have := avoid (i+1)
      omega
  exact (gt j).not_ge (hj ▸ lo)

theorem uniform_nat {α : Type*} {F : Filter α} {R : ℕ → α → Prop}
    (each : ∀ j, ∀ᶠ a in F, R j a)
    (tail : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ F, R z.1 z.2) :
    ∀ᶠ a in F, ∀ j, R j a := by
  obtain ⟨P,hP,Q,hQ,ok⟩ := eventually_prod_iff.mp tail
  obtain ⟨m,hm⟩ := eventually_atTop.1 hP
  have first : ∀ᶠ a in F, ∀ j ∈ Iio m, R j a :=
    (eventually_all_finite (finite_Iio m)).mpr fun j _ => each j
  filter_upwards [first,hQ] with a ha hq j
  exact (lt_or_ge j m).elim (ha j) fun hj => ok (hm j hj) hq

/-- Only relative stability on the path is needed for sampling.
The extra parameter records the parity of the count plus one. -/
structure Sampling (path : ℝ → P n) (c : ℝ) (k l b : ℕ) : Prop where
  pos : 0 < c
  start : AtCount (path 0) k
  finish : AtCount (path c) l
  change : ∀ t ∈ Icc 0 c, Window path t
  stable : ∀ t ∈ Icc 0 c, ∀ i, AtCount (path t) i → ∀ᶠ s in 𝓝 t, AtCount (path s) i
  parity : ∀ t ∈ Icc 0 c, ∀ i, AtCount (path t) i → (i+1)%2 = b%2

theorem Motion.sampling (h : Motion path c k l) : Sampling path c k l n :=
  ⟨h.pos,h.start,h.finish,h.change,
    fun t ht _ i => (h.ct.tendsto t).eventually (i.near (h.good t ht)),
    fun t ht _ i => i.parity (h.good t ht)⟩

variable {b : ℕ}

private theorem Sampling.uniform (h : Sampling path c k l b) :
    ∃ δ > 0, ∀ x ∈ Icc 0 c, ∀ y, dist y x < δ →
      ∀ i j, AtCount (path x) i → AtCount (path y) j → i ≤ j+2 ∧ j ≤ i+2 := by
  let U (a : ℕ) := interior {x | ∀ i, AtCount (path x) i → a ≤ i ∧ i ≤ a+2}
  have cover : Icc 0 c ⊆ ⋃ a, U a := by
    intro t ht
    obtain ⟨a,w⟩ := (h.change t ht).centered_of_stable (h.stable t ht)
    exact mem_iUnion.mpr ⟨a,mem_interior_iff_mem_nhds.mpr w⟩
  obtain ⟨δ,pos,localize⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun a => show IsOpen (U a) from isOpen_interior) cover
  refine ⟨δ,pos,fun x hx y hy i j hi hj => ?_⟩
  obtain ⟨a,ha⟩ := localize x hx
  have h₁ := interior_subset (ha (Metric.mem_ball_self pos)) i hi
  have h₂ := interior_subset (ha (Metric.mem_ball.mpr hy)) j hj
  omega

def phase (c x : ℝ) := c - c/(1+x)

theorem phase_mem (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) : phase c x ∈ Icc 0 c := by
  unfold phase
  exact ⟨sub_nonneg.mpr (div_le_self hc.le (by linarith)),sub_le_self _ (by positivity)⟩

private theorem spacing (hc : 0 < c) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    dist (phase c (x+h)) (phase c x) ≤ c*h := by
  rw [Real.dist_eq, show phase c (x+h) - phase c x = c*h/((1+x)*(1+(x+h))) by
    unfold phase
    field_simp
    ring,abs_of_pos (by positivity)]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

private theorem approach (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun d => phase c (x+d)) (𝓝[>] 0) (𝓝[≠] (phase c x)) := by
  have ct : ContinuousAt (fun d => phase c (x+d)) 0 := by
    unfold phase
    fun_prop (disch := positivity)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using ct.continuousWithinAt (s := Ioi 0) |>.tendsto,?_⟩
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact ne_of_gt (sub_lt_sub_left (div_lt_div_of_pos_left hc (by positivity)
    (show 1+x < 1+(x+d) by have : 0 < d := hd; linarith)) _)

private theorem last {h : ℝ} (hh : 0 < h) :
    Tendsto (fun z : ℕ × ℝ => phase c (z.1*h + z.2))
      (atTop ×ˢ 𝓝[>] 0) (𝓝 c) := by
  have far : Tendsto (fun z : ℕ × ℝ => z.1*h + z.2) (atTop ×ˢ 𝓝[>] 0) atTop :=
    ((tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_const hh).atTop_add
      (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have den : Tendsto (fun z : ℕ × ℝ => 1+(z.1*h + z.2)) (atTop ×ˢ 𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop far
  simpa only [phase,sub_zero] using (tendsto_const_nhds (x := c)).sub (den.const_div_atTop c)

theorem Sampling.grid (H : Sampling path c k l b) :
    ∃ h > 0, ∃ d > 0, ∃ K : ℕ → ℕ, Walk b k l K ∧
      ∀ j : ℕ, AtCount (path (phase c (j*h+d))) (K j) := by
  obtain ⟨δ,pos,uniform⟩ := H.uniform
  have hc := H.pos
  let h := δ/(2*c)
  have hh : 0 < h := by unfold h; positivity
  have small : c*h < δ := by unfold h; field_simp; linarith
  let R (j : ℕ) (d : ℝ) (i : ℕ) := AtCount (path (phase c (j*h+d))) i
  have each (j : ℕ) : ∀ᶠ d in 𝓝[>] 0, ∃ i, R j d i := by
    have hx : 0 ≤ (j:ℝ)*h := by positivity
    obtain ⟨a,w⟩ := H.change _ (phase_mem hc hx)
    filter_upwards [(approach hc hx).eventually w] with d hd
    obtain ⟨i,hi,_⟩ := hd
    exact ⟨i,hi⟩
  have near : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝[>] (0:ℝ), R z.1 z.2 l :=
    (last (c := c) hh).eventually (H.stable c (right_mem_Icc.mpr hc.le) l H.finish)
  have all := uniform_nat each (near.mono fun _ r => ⟨l,r⟩)
  have first : ∀ᶠ d in 𝓝[>] 0, R 0 d k := by
    have t : Tendsto (fun d => phase c (↑(0:ℕ)*h+d)) (𝓝[>] 0) (𝓝 0) := by
      simpa [phase] using ((approach hc (show 0 ≤ ↑(0:ℕ)*h by simp)).mono_right nhdsWithin_le_nhds)
    exact t.eventually (H.stable 0 (left_mem_Icc.mpr hc.le) k H.start)
  obtain ⟨P,hP,Q,hQ,late⟩ := eventually_prod_iff.mp near
  obtain ⟨d,hd,init,hq,reg⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (first.and (hQ.and all))).exists
  have dp : 0 < d := hd
  choose K ok using reg
  have inside' (j : ℕ) : phase c (j*h+d) ∈ Icc 0 c := phase_mem hc (by positivity)
  refine ⟨h,hh,d,dp,K,⟨(ok 0).unique init,?_,fun j =>
    H.parity _ (inside' j) _ (ok j),fun j => ?_⟩,ok⟩
  · exact hP.mono fun j hj => (ok j).unique (late hj hq)
  · refine uniform _ (inside' j) _ ?_ _ _ (ok j) (ok (j+1))
    rw [show ((↑(j+1:ℕ):ℝ)*h+d) = j*h+d+h by push_cast; ring]
    exact (spacing hc (by positivity) hh).trans_lt small

theorem Motion.grid (H : Motion path c k l) :
    ∃ h > 0, ∃ d > 0, ∃ K : ℕ → ℕ, Walk n k l K ∧
      ∀ j : ℕ, AtCount (path (phase c (j*h+d))) (K j) :=
  H.sampling.grid

end
end Max.Hypotheses.PolyMax.Challenge.Path
