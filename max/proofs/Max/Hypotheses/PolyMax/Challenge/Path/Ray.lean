import Max.Hypotheses.PolyMax.Challenge.Path.Grid

/-! # Stability of an entire sequence on an arithmetic ray

The limiting configuration of velocities is regular. After rescaling by
the reciprocal of the time, one neighborhood suffices for the whole tail.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Electrostatics Set Filter Topology Realization

set_option autoImplicit false
noncomputable section

variable {n k l : ℕ} {q : Fin n → ℝ} {a b : Fin n → Space}
  {K : ℕ → ℕ} {z : P n}

structure RegularCount (z : P n) (k : ℕ) : Prop extends AtCount z k where
  inj : Function.Injective z.1
  active : ∀ i, z.2 i ≠ 0
  mass : ∑ i, z.2 i ≠ 0

theorem AtCount.regularCount (h : AtCount z k) (g : Good z) : RegularCount z k :=
  ⟨h,g.injective,g.active,g.mass⟩

theorem RegularCount.near (h : RegularCount z k) : ∀ᶠ w in 𝓝 z, RegularCount w k := by
  have inj := eventually_injective_family (g := fun i (w : P n) => w.1 i)
    (fun i => ((continuous_apply i).comp continuous_fst).continuousAt) h.inj
  have active : ∀ᶠ w in 𝓝 z, ∀ i, w.2 i ≠ 0 := eventually_all.mpr fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt.eventually_ne (h.active i)
  have mass : ∀ᶠ w in 𝓝 z, (∑ i, w.2 i) ≠ 0 :=
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_snd)).continuousAt
      |>.eventually_ne h.mass
  have eq : equilibria z.2 z.1 = {x | Equilibrium z.1 z.2 x} := Set.ext fun _ => mem_iff
  have old : {x | Equilibrium z.1 z.2 x}.ncard = k := by
    rw [← eq,ncard,h.count,ENat.toNat_coe]
  filter_upwards [inj,active,mass,joint_stability h.inj h.active h.mass h.reg isOpen_univ
    (subset_univ _)] with w hi hl hm hw
  refine ⟨⟨hw.2.2.2,?_⟩,hi,hl,hm⟩
  rw [show equilibria w.2 w.1 = {x | Equilibrium w.1 w.2 x} from Set.ext fun _ => mem_iff,
    ← hw.1.cast_ncard_eq,hw.2.1,old]

theorem AtCount.scale (h : AtCount (a,q) k) {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) :
    AtCount (s • a,t • q) k := by
  refine ⟨dilate_regular hs ht h.reg,?_⟩
  have eq (p : Fin n → Space) (r : Fin n → ℝ) :
      equilibria r p = {x | Equilibrium p r x} := Set.ext fun _ => mem_iff
  change (equilibria (t • q) (s • a)).encard = k
  rw [eq,dilate_equilibria hs ht,(smul_right_injective Space hs.ne').encard_image,
    ← eq]
  exact h.count

theorem RegularCount.scale (h : RegularCount (a,q) k) {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) :
    RegularCount (s • a,t • q) k :=
  ⟨h.toAtCount.scale hs ht,(smul_right_injective Space hs.ne').comp h.inj,
    fun i => mul_ne_zero ht (h.active i),dilate_mass ht h.mass⟩

theorem RegularCount.length (h : RegularCount (a,q) k) {s : ℝ} (hs : 0 < s) :
    RegularCount (s • a,q) k := by
  simpa only [one_smul] using h.scale hs one_ne_zero

structure Ray (q : Fin n → ℝ) (a b : Fin n → Space) (K : ℕ → ℕ) (l : ℕ) : Prop where
  samples : ∀ j : ℕ, RegularCount (a + (j:ℝ) • b,q) (K j)
  limit : RegularCount (b,q) l
  tail : ∀ᶠ j in atTop, K j = l

/-- The parameter can range over all strengths or a single fixed vector.
Only the limit and individual samples need open neighborhoods. -/
theorem stable_samples {T : Type*} [TopologicalSpace T] {u : T}
    (R : T → (Fin n → Space) → ℕ → Prop)
    (stable : ∀ {v p i}, R v p i → ∀ᶠ w in 𝓝 (p,v), R w.2 w.1 i)
    (scale : ∀ {v p i} {s : ℝ}, 0 < s → R v p i → R v (s • p) i)
    (samples : ∀ j : ℕ, R u (a + (j:ℝ) • b) (K j))
    (limit : R u b l) (tail : ∀ᶠ j in atTop, K j = l) :
    ∀ᶠ w in 𝓝 (u,a,b), (∀ j : ℕ, R w.1 (w.2.1 + (j:ℝ) • w.2.2) (K j)) ∧ R w.1 w.2.2 l := by
  let W := T × (Fin n → Space) × (Fin n → Space)
  let P (j : ℕ) (w : W) := R w.1 (w.2.1 + (j:ℝ) • w.2.2) (K j)
  have each (j : ℕ) : ∀ᶠ w in 𝓝 (u,a,b), P j w := by
    have ct : Continuous (fun w : W => (w.2.1 + (j:ℝ) • w.2.2,w.1)) := by fun_prop
    exact (ct.tendsto (u,a,b)).eventually (stable (samples j))
  let F := (atTop : Filter ℕ) ×ˢ 𝓝 (u,a,b)
  have inv : Tendsto (fun z : ℕ × W => (z.1:ℝ)⁻¹) F (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_fst).inv_tendsto_atTop
  have w : Tendsto Prod.snd F (𝓝 (u,a,b)) := tendsto_snd
  have lim : Tendsto (fun z : ℕ × W => ((z.1:ℝ)⁻¹ • z.2.2.1 + z.2.2.2,z.2.1)) F (𝓝 (b,u)) := by
    simpa only [zero_smul,zero_add] using
      (((inv.smul w.snd_nhds.fst_nhds).add w.snd_nhds.snd_nhds).prodMk_nhds w.fst_nhds)
  have late : ∀ᶠ z in F, P z.1 z.2 := by
    filter_upwards [lim.eventually (stable limit),tendsto_fst.eventually tail,
      tendsto_fst.eventually (eventually_gt_atTop (0:ℕ))] with z h eq pos
    have hp : 0 < (z.1:ℝ) := Nat.cast_pos.mpr pos
    simpa only [P,eq,smul_add,smul_inv_smul₀ hp.ne'] using scale hp h
  have ct : Continuous (fun w : W => (w.2.2,w.1)) := by fun_prop
  exact (uniform_nat each late).and ((ct.tendsto (u,a,b)).eventually (stable limit))

/-- In a small neighborhood, every time on the integer grid keeps its count. -/
theorem Ray.near (r : Ray q a b K l) :
    ∀ᶠ w in 𝓝 (q,a,b), Ray w.1 w.2.1 w.2.2 K l := by
  filter_upwards [stable_samples (fun q p i => RegularCount (p,q) i)
    (fun h => h.near) (fun pos h => h.length pos) r.samples r.limit r.tail] with w h
  exact ⟨h.1,h.2,r.tail⟩

/-- Straight motion becomes an arithmetic progression after a change of
time and a common spatial dilation at each sample. -/
theorem Sampling.ray {path : ℝ → P n} {c : ℝ} {d : ℕ}
    (H : Sampling path c k l d) (s : Straight path q)
    (R : (Fin n → Space) → ℕ → Prop)
    (atTime : ∀ t ∈ Icc 0 c, ∀ i, AtCount (path t) i → R (path t).1 i)
    (scale : ∀ {p i} {s : ℝ}, 0 < s → R p i → R (s • p) i) :
    ∃ a b K, Walk d k l K ∧ (∀ j : ℕ, R (a + (j:ℝ) • b) (K j)) ∧ R b l := by
  obtain ⟨p,v,e⟩ := s
  obtain ⟨h,hh,u,hu,K,walk,hits⟩ := H.grid
  let B := p + c • v
  have last := atTime c (right_mem_Icc.mpr H.pos.le) l H.finish
  rw [e] at last
  refine ⟨p + u • B,h • B,K,walk,fun j => ?_,scale hh last⟩
  let x := (j:ℝ)*h+u
  have hx : 0 ≤ x := by unfold x; positivity
  have sample := atTime _ (phase_mem H.pos hx) _ (hits j)
  rw [e] at sample
  have eq : (1+x) • (p + phase c x • v) = p + u • B + (j:ℝ) • h • B := by
    have aux : (1+x) * phase c x = c*x := by
      unfold phase
      field_simp
      ring
    rw [smul_add,smul_smul,aux]
    unfold B x
    module
  rw [← eq]
  exact scale (by linarith : 0 < 1+x) sample

theorem Motion.ray {path : ℝ → P n} {c : ℝ} (H : Motion path c k l) (s : Straight path q) :
    ∃ a b K, Walk n k l K ∧ Ray q a b K l := by
  have atTime (t) (ht : t ∈ Icc 0 c) (i) (h : AtCount (path t) i) :
      RegularCount ((path t).1,q) i := by
    have h' := h.regularCount (H.good t ht)
    obtain ⟨p,v,e⟩ := s
    rw [e] at h' ⊢
    exact h'
  obtain ⟨a,b,K,walk,samples,last⟩ := H.sampling.ray s (fun p i => RegularCount (p,q) i)
    atTime (fun pos h => h.length pos)
  exact ⟨a,b,K,walk,samples,last,walk.finish⟩

end
end Max.Hypotheses.PolyMax.Challenge.Path
