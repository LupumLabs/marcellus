import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableSeed

/-! # An open family with one near pole and one actual maximum

For any positive number of far sites the prescribed configuration in
`RidgeStableSeed` is an interior point of this family relative to the
horizontal plane with marked positions fixed. All strengths may vary, and
all other positions may vary in both coordinates. The unique global planar
maximum stays on the strict side of the single near pole.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableFamily

open Electrostatics Challenge Filter Topology Ridge RidgeFar RidgeAxis
  RidgeBoxPlane RidgeStableLocal RidgeStableSeed
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {h : ℕ} (s : Seed h)

/-- We fix only the plane and marked positions. -/
structure Layout (p : Fin (h + 3) → Space) : Prop where
  flat : ∀ j, ⟪normal, p j⟫ = 0
  left : p (first h) = pt 3 0
  right : p (second h) = pt (-3) 0

/-- A physical one-near configuration with exactly one maximum in the entire
plane and with this maximum on the selected side. -/
structure Family (p : Fin (h + 3) → Space) (q : Fin (h + 3) → ℝ) : Prop where
  single : Single p q (first h) (second h) (pole h) normal (pt 0 1) 0
  peak : ∃ X, X ∈ side p (first h) (pt 0 1) ∧ Maximum p q normal 0 X ∧
    ∀ Y, Maximum p q normal 0 Y → Y = X

theorem layout : Layout (p s) :=
  ⟨fun _ => flat .., by simp [p,sites,a,c], by simp [p,sites,a,c]⟩

private theorem off_pole : pole h ≠ first h ∧ pole h ≠ second h := by
  exact ⟨Fin.succ_ne_zero _, fun eq => Fin.succ_ne_zero _ (Fin.succ_injective _ eq)⟩

theorem injective : Function.Injective (p s) := by
  intro j k
  rcases RidgeStableSeed.cases j with rfl | rfl | rfl | ⟨u,rfl⟩ <;>
    rcases RidgeStableSeed.cases k with rfl | rfl | rfl | ⟨z,rfl⟩ <;>
    norm_num [p,sites,a,c,pt_eq]
  · intro eq
    linarith [s.ten z]
  · intro eq
    linarith [s.ten u]
  · intro eq
    exact s.inj eq

theorem symmetric : Bisected (p s) (first h) (second h) := by
  intro j ji jl
  rw [(layout s).left, (layout s).right]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have zero : a h j = 0 := by
    rcases RidgeStableSeed.cases j with rfl | rfl | rfl | ⟨u,rfl⟩
    · exact (ji rfl).elim
    · exact (jl rfl).elim
    · simp [a]
    simp [a]
  rw [p, sites, zero, dist_sq, dist_sq, sep, sep]
  ring

theorem positive (j : Fin (h + 3)) (ji : j ≠ first h) (jl : j ≠ second h) : 0 < q s j := by
  rcases RidgeStableSeed.cases j with rfl | rfl | rfl | ⟨u,rfl⟩
  · exact (ji rfl).elim
  · exact (jl rfl).elim
  · simp [q]
  have hd : 0 < s.D u := by linarith [s.ten u]
  simpa [q] using mul_pos (sq_pos_of_pos hd) (s.pos u)

private theorem nonzero (j : Fin (h + 3)) : q s j ≠ 0 := by
  by_cases ji : j = first h
  · norm_num [q,ji]
  by_cases jl : j = second h
  · norm_num [q,jl]
  exact (positive s j ji jl).ne'

private theorem head {P : Fin (h + 3) → Space} {Q : Fin (h + 3) → ℝ}
    (f : Layout P) (inj : Function.Injective P)
    (left : Q (first h) < 0) (right : Q (second h) < 0)
    (pos : ∀ j, j ≠ first h → j ≠ second h → 0 < Q j)
    (near : 0 < ⟪pt 0 1, P (pole h) - pt 3 0⟫)
    (far : ∀ j : Fin h, ⟪pt 0 1, P (far j) - pt 3 0⟫ < 0) :
    Single P Q (first h) (second h) (pole h) normal (pt 0 1) 0 := by
  have ne : P (first h) ≠ P (second h) := by rw [f.left,f.right]; norm_num [pt_eq]
  have perp : ⟪pt 0 1, P (second h) - P (first h)⟫ = 0 := by
    rw [f.left,f.right,pt_sub,pt_inner]
    ring
  refine ⟨⟨unit,f.flat,ne,flat ..,perp,by simp [pt_zero]⟩,inj,left,right,off_pole.1,
    off_pole.2,pos,?_,?_⟩
  · change 0 < ⟪pt 0 1, P (pole h) - P (first h)⟫
    rwa [f.left]
  intro j ji jl jk
  rw [f.left]
  rcases RidgeStableSeed.cases j with rfl | rfl | rfl | ⟨u,rfl⟩
  · exact (ji rfl).elim
  · exact (jl rfl).elim
  · exact (jk rfl).elim
  exact (far u).le

private theorem single_near :
    ∀ᶠ d in 𝓝 (p s,q s), Layout d.1 →
      Single d.1 d.2 (first h) (second h) (pole h) normal (pt 0 1) 0 := by
  have dist : ∀ᶠ d in 𝓝 (p s,q s), Function.Injective d.1 :=
    eventually_injective_family (g := fun j (d : Data (h + 3)) => d.1 j)
      (fun _ => by fun_prop) (injective s)
  have ct (j : Fin (h + 3)) : Continuous (fun d : Data (h + 3) => d.2 j) := by fun_prop
  have neg : ∀ᶠ d in 𝓝 (p s,q s), d.2 (first h) < 0 ∧ d.2 (second h) < 0 := by
    apply Eventually.and
    · exact (ct (first h)).continuousAt.eventually (gt_mem_nhds (by norm_num [q]))
    exact (ct (second h)).continuousAt.eventually (gt_mem_nhds (by norm_num [q]))
  have pos : ∀ᶠ d in 𝓝 (p s,q s), ∀ j, j ≠ first h → j ≠ second h → 0 < d.2 j := by
    refine eventually_all.mpr fun j => ?_
    by_cases ji : j = first h
    · simp [ji]
    by_cases jl : j = second h
    · simp [jl]
    exact ((ct j).continuousAt.eventually (lt_mem_nhds (positive s j ji jl))).mono
      fun _ h _ _ => h
  have dots (j : Fin (h + 3)) :
      Continuous (fun d : Data (h + 3) => ⟪pt 0 1, d.1 j - pt 3 0⟫) := by fun_prop
  have near : ∀ᶠ d in 𝓝 (p s,q s), 0 < ⟪pt 0 1, d.1 (pole h) - pt 3 0⟫ := by
    apply (dots (pole h)).continuousAt.eventually
    exact lt_mem_nhds (by norm_num [p,sites,a,c,pt_sub,pt_inner])
  have opposite : ∀ᶠ d in 𝓝 (p s,q s), ∀ j : Fin h, ⟪pt 0 1, d.1 (far j) - pt 3 0⟫ < 0 := by
    refine eventually_all.mpr fun j => ?_
    refine (dots (far j)).continuousAt.eventually (gt_mem_nhds ?_)
    simp [p,sites,a,c,pt_sub,pt_inner]
    linarith [s.ten j]
  filter_upwards [dist,neg,pos,near,opposite] with d inj neg pos near opp f
  exact head f inj neg.1 neg.2 pos near opp

/-- Open control of the entire one-near configuration, including exact
uniqueness among all planar maxima. -/
theorem neighborhood : ∀ᶠ d in 𝓝 (p s,q s), Layout d.1 → Family d.1 d.2 := by
  have all := RidgeStableUnique.stable (injective s) (nonzero s)
    ((show (0 : ℝ) < 24 by norm_num).trans_le (total s)).ne' unit (layout s).flat
    (i := first h) (l := second h) (by simp [first,second])
    (by simp [q]) (by norm_num [q]) (fun j ji jl => (positive s j ji jl).le)
    (symmetric s) (maximum s)
  obtain ⟨g,hg,cont,good,_⟩ := branch unit (layout s).flat (maximum s)
  have ct : Continuous (fun z : Space => ⟪pt 0 1, z - pt 3 0⟫) := by fun_prop
  have up : ∀ᶠ d in 𝓝 (p s,q s), 0 < ⟪pt 0 1, g d - pt 3 0⟫ :=
    (ct.continuousAt.comp cont).eventually
      (lt_mem_nhds (by norm_num [Function.comp,hg,X,pt_sub,pt_inner]))
  filter_upwards [single_near s,all,good,up] with d one exactone keep above f
  refine ⟨one f,g d,?_,keep f.flat,fun Y hY => (exactone f.flat).unique hY (keep f.flat)⟩
  change 0 < ⟪pt 0 1, g d - d.1 (first h)⟫
  rwa [f.left]

/-- A path breaking both symmetries. All unmarked sites move horizontally
at distinct speeds, while the second marked strength decreases. -/
def perturb (t : ℝ) : Data (h + 3) :=
  (sites (row 3 (-3) t (fun j => (j.val + 2 : ℝ) * t)) (c s),
    row (-5) (-5 - t) 1 (fun j => s.D j ^ 2 * s.w j))

private theorem tend : Tendsto (perturb s) (𝓝 0) (𝓝 (p s,q s)) := by
  apply Tendsto.prodMk_nhds
  · refine tendsto_pi_nhds.mpr fun j => ?_
    have hx : Tendsto (fun t : ℝ => row 3 (-3) t (fun u => (u.val + 2 : ℝ) * t) j)
        (𝓝 0) (𝓝 (a h j)) := by
      rcases RidgeStableSeed.cases j with rfl | rfl | rfl | ⟨u,rfl⟩ <;> simp [a]
      · exact tendsto_id
      · simpa using! ((continuous_const.mul continuous_id :
          Continuous (fun t : ℝ => (u.val + 2 : ℝ) * t)).tendsto 0)
    exact (pt_cont.tendsto (a h j,c s j)).comp (hx.prodMk_nhds tendsto_const_nhds)
  refine tendsto_pi_nhds.mpr fun j => ?_
  rcases RidgeStableSeed.cases j with rfl | rfl | rfl | ⟨u,rfl⟩ <;>
    simp [q]
  simpa using (continuous_const.sub continuous_id :
    Continuous (fun t : ℝ => -5 - t)).tendsto 0

private theorem path_layout (t : ℝ) : Layout (perturb s t).1 :=
  ⟨fun _ => flat .., by simp [perturb,sites,c], by simp [perturb,sites,c]⟩

private theorem path_off {t : ℝ} (ht : 0 < t) (j : Fin (h + 3))
    (ji : j ≠ first h) (jl : j ≠ second h) :
    dist ((perturb s t).1 j) ((perturb s t).1 (first h)) ≠
      dist ((perturb s t).1 j) ((perturb s t).1 (second h)) := by
  let b := row 3 (-3) t (fun j : Fin h => (j.val + 2 : ℝ) * t)
  have pos : 0 < b j := by
    rcases RidgeStableSeed.cases j with rfl | rfl | rfl | ⟨u,rfl⟩
    · exact (ji rfl).elim
    · exact (jl rfl).elim
    · simpa [b] using ht
    simp only [b,row_far]
    positivity
  rw [(path_layout s t).left,(path_layout s t).right]
  intro eq
  have sq := congrArg (fun d : ℝ => d ^ 2) eq
  change dist (pt (b j) (c s j)) (pt 3 0) ^ 2 =
    dist (pt (b j) (c s j)) (pt (-3) 0) ^ 2 at sq
  rw [dist_sq,dist_sq,sep,sep] at sq
  nlinarith

/-- For every sufficiently small positive parameter the perturbed marks have
unequal strengths, all positive sites are off the bisector, and the entire
configuration still has exactly one maximum. -/
theorem asymmetric :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Family (perturb s t).1 (perturb s t).2 ∧
      (perturb s t).2 (first h) ≠ (perturb s t).2 (second h) ∧
      ∀ j, j ≠ first h → j ≠ second h →
        dist ((perturb s t).1 j) ((perturb s t).1 (first h)) ≠
          dist ((perturb s t).1 j) ((perturb s t).1 (second h)) := by
  filter_upwards [self_mem_nhdsWithin,
    ((tend s).eventually (neighborhood s)).filter_mono nhdsWithin_le_nhds] with t ht good
  refine ⟨good (path_layout s t),?_,path_off s ht⟩
  simp only [perturb,row_first,row_second]
  exact (sub_lt_self _ ht).ne'

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableFamily
