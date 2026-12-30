import Max.Hypotheses.PolyMax.Splitting.Access
import Max.Hypotheses.PolyMax.Splitting.Cone
import Max.Hypotheses.PolyMax.Splitting.Generic

/-! # From spatial scales to displacement magnitudes

For affine paths of sites and strengths, an angular disk gives a point on the target line at every small spatial
scale. Isolation excludes the line's origin away from the cone vertex.
Projection of the lifted Coulomb equations fills in every small magnitude.
-/

namespace Max.Hypotheses.PolyMax.OneSite

open Electrostatics Filter Topology Set Metric Asymptotics

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {j : ι}
  {x e : Space} {U : Set Space}

variable {v : ι → Space} {w : ι → ℝ} {g : Space → Space}

/-- Near a root the line of perturbed equations is exactly the
preimage of a line under a continuous map with isolated zero. -/
structure LineChart (p v : ι → Space) (q w : ι → ℝ) (x e : Space)
    (g : Space → Space) : Prop where
  zero : g x = 0
  near : ∀ᶠ y in 𝓝 x, (∀ i, y ≠ p i) ∧ ContinuousAt g y ∧
    (g y = 0 → y = x) ∧ ∀ a : ℝ,
      Equilibrium (p + a • v) (q + a • w) y ↔ g y = a • e

namespace LineChart

private structure LocalData (p v : ι → Space) (q w : ι → ℝ) (x e : Space)
    (g : Space → Space) (U : Set Space) (y : Space) : Prop where
  mem : y ∈ U
  away : ∀ i, y ≠ p i
  cont : ContinuousAt g y
  unique : g y = 0 → y = x
  root : ∀ a : ℝ, Equilibrium (p + a • v) (q + a • w) y ↔ g y = a • e

private theorem local_data (chart : LineChart p v q w x e g) (hu : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, LocalData p v q w x e g U y := by
  filter_upwards [hu,chart.near] with y hy data
  exact ⟨hy,data.1,data.2.1,data.2.2.1,data.2.2.2⟩

variable {H : Space → Space} {b : Space} {c : PowerSection H b} {R u d : ℝ}

private def Crosses (c : PowerSection H b) (g : Space → Space) (x e : Space) (R r : ℝ) :=
  (∃ z ∈ ball (0 : ℂ) R, ∃ a : ℝ, g (c.point x r z) = a • e) ∧
  ∀ z ∈ sphere (0 : ℂ) R, ∀ a : ℝ, g (c.point x r z) ≠ a • e

private theorem interior (he : e ≠ 0) (hu : u ≠ 0) (hd : 0 < d)
    (zero : g x = 0)
    (ok : ∀ y ∈ c.cone x u d R, LocalData p v q w x e g U y)
    (cross : ∀ r ∈ Ioc 0 d, Crosses c g x e R (u*r)) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ y ∈ c.cone x u d R,
      Equilibrium (p + a • v) (q + a • w) y → c.cone x u d R ∈ 𝓝 y := by
  have cap : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) R,
      g (c.point x (u*d) z) ≠ a • e := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => ?_
    have data := ok _ ⟨(d,z),⟨⟨hd.le,le_rfl⟩,hz⟩,rfl⟩
    have hc : ContinuousAt (fun w : ℝ × ℂ => g (c.point x (u*d) w.2)) (0,z) :=
      data.cont.comp (x := (0,z)) (f := fun w : ℝ × ℂ => c.point x (u*d) w.2) (by unfold PowerSection.point; fun_prop)
    apply (hc.ne_iff_eventually_ne (continuousAt_fst.smul continuousAt_const)).mp
    simpa using fun eq => c.point_ne x (mul_ne_zero hu hd.ne') z (data.unique eq)
  filter_upwards [cap.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a top ha
  rintro y ⟨⟨r,z⟩,⟨hr,hz⟩,rfl⟩ root
  have eq := ((ok _ ⟨(r,z),⟨hr,hz⟩,rfl⟩).root a).mp root
  change g (c.point x (u*r) z) = a • e at eq
  have pos : 0 < r := by
    refine hr.1.lt_of_ne ?_
    rintro rfl
    rw [mul_zero, PowerSection.point_zero, zero] at eq
    exact smul_ne_zero (show a ≠ 0 from ha) he eq.symm
  have lt : r < d := hr.2.lt_of_ne (by rintro rfl; exact top _ hz eq)
  have mem : z ∈ ball (0 : ℂ) R :=
    (mem_closedBall.mp hz).lt_of_ne (fun heq =>
      (cross r ⟨pos,lt.le⟩).2 z (mem_sphere.mpr heq) a eq)
  exact c.cone_mem_nhds x hu ⟨pos,lt⟩ mem

private theorem frequent (he : e ≠ 0) (hu : u ≠ 0) (hd : 0 < d)
    (zero : g x = 0) (cont : ContinuousAt g x)
    (ok : ∀ y ∈ c.cone x u d R, LocalData p v q w x e g U y)
    (cross : ∀ r ∈ Ioc 0 d, Crosses c g x e R (u*r)) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ c.cone x u d R, ∃ a : ℝ,
      |a| = t ∧ Equilibrium (p + a • v) (q + a • w) y := by
  apply frequently_iff.mpr
  intro V hV
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  have small : ∀ᶠ y in 𝓝 x, ‖g y‖ < ε * ‖e‖ :=
    cont.norm.eventually_lt continuousAt_const (by simpa [zero] using mul_pos hε (norm_pos_iff.mpr he))
  have near := c.eventually_on_disk u R small
  obtain ⟨r,hr,good⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 d from
    Ioc_mem_nhdsGT hd).and (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨z,hz,a,eq⟩ := (cross r hr).1
  have mem : c.point x (u*r) z ∈ c.cone x u d R :=
    ⟨(r,z),⟨⟨hr.1.le,hr.2⟩,ball_subset_closedBall hz⟩,rfl⟩
  have data := ok _ mem
  have ne : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at eq
    exact c.point_ne x (mul_ne_zero hu hr.1.ne') z (data.unique eq)
  have bound := good z (ball_subset_closedBall hz)
  rw [eq, norm_smul, Real.norm_eq_abs] at bound
  have lt := lt_of_mul_lt_mul_right bound (norm_nonneg e)
  refine ⟨|a|,sub ⟨?_,abs_pos.mpr ne⟩,_,mem,a,rfl,?_⟩
  · simpa [Real.dist_eq] using lt
  · exact (data.root a).mpr eq

private theorem in_half (chart : LineChart p v q w x e g) (hU : U ∈ 𝓝 x)
    (he : e ≠ 0) (hu : u ≠ 0)
    (disk : ∀ᶠ r in 𝓝[≠] (0 : ℝ), Crosses c g x e R r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ U, 0 < c.height x y / u ∧
      ∃ a : ℝ, |a| = t ∧ Equilibrium (p + a • v) (q + a • w) y := by
  have zero := chart.zero
  have cont := chart.near.self_of_nhds.2.1
  have hs : Tendsto (fun r : ℝ => u * r) (𝓝 0) (𝓝 0) := by
    exact (continuous_const.mul continuous_id).tendsto' (0 : ℝ) (0 : ℝ) (mul_zero u)
  have near := hs.eventually (eventually_nhdsWithin_iff.mp disk)
  obtain ⟨d,hd,h⟩ := nhds_basis_closedBall.eventually_iff.mp
    (near.and (c.eventually_on_disk u R (local_data chart hU)))
  have small {r : ℝ} (hr : r ∈ Icc 0 d) : r ∈ closedBall (0 : ℝ) d := by
    simpa [mem_closedBall,Real.dist_eq,abs_of_nonneg hr.1] using hr.2
  have ok : ∀ y ∈ c.cone x u d R, LocalData p v q w x e g U y := by
    rintro _ ⟨⟨r,z⟩,⟨hr,hz⟩,rfl⟩
    exact (h (small hr)).2 z hz
  have cross : ∀ r ∈ Ioc 0 d, Crosses c g x e R (u*r) :=
    fun r hr => (h (small ⟨hr.1.le,hr.2⟩)).1 (mul_ne_zero hu hr.1.ne')
  have hits := eventual_hit_on_line (c.cone_compact x u d R) (fun y hy => (ok y hy).away)
    (interior he hu hd zero ok cross) (frequent he hu hd zero cont ok cross)
  filter_upwards [hits,self_mem_nhdsWithin] with t hit ht
  obtain ⟨y,hy,a,ha,eq⟩ := hit
  refine ⟨y,(ok y hy).mem,?_,a,ha,eq⟩
  have eq' := ((ok _ hy).root a).mp eq
  obtain ⟨⟨r,z⟩,⟨hr,_⟩,rfl⟩ := hy
  simp only [PowerSection.height_point, mul_div_cancel_left₀ _ hu]
  refine hr.1.lt_of_ne ?_
  rintro rfl
  have ne : a ≠ 0 := abs_pos.mp (ha.symm ▸ (show 0 < t from ht))
  exact smul_ne_zero ne he (by simpa [zero] using eq'.symm)

/-- At each sufficiently small displacement magnitude, the two roots
lie on opposite sides of a fixed plane through the original root. -/
theorem opposite_hits {k : ℕ} {A : Space ≃L[ℝ] Space}
    (chart : LineChart p v q w x e g) (hU : U ∈ 𝓝 x) (he : e ≠ 0)
    (principal : Principal (field p q) x H k)
    (err : (fun y => g y - A (field p q y)) =o[𝓝 x] field p q)
    (s : PowerSection H (A.symm e)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ U, ∃ z ∈ U, 0 < s.height x y ∧ s.height x z < 0 ∧
      (∃ a : ℝ, |a| = t ∧ Equilibrium (p + a • v) (q + a • w) y) ∧
      (∃ a : ℝ, |a| = t ∧ Equilibrium (p + a • v) (q + a • w) z) := by
  have smooth : ∀ᶠ y in 𝓝 x, ContinuousAt g y :=
    (local_data chart hU).mono fun _ h => h.cont
  obtain ⟨r,_,disk⟩ := s.disk principal err smooth
  rw [A.apply_symm_apply] at disk
  have cross : ∀ᶠ r' in 𝓝[≠] (0 : ℝ), Crosses s g x e r r' := disk
  filter_upwards [in_half chart hU he one_ne_zero cross,
    in_half chart hU he (neg_ne_zero.mpr one_ne_zero) cross] with t pos neg
  obtain ⟨y,hy,ey,fy⟩ := pos
  obtain ⟨z,hz,ez,fz⟩ := neg
  simp only [div_one, div_neg] at ey ez
  exact ⟨y,hy,z,hz,ey,neg_pos.mp ez,fy,fz⟩

end LineChart

variable {H : Space → Space}

theorem move_chart (hq : q j ≠ 0) (hx : x ∈ isolatedLocus p q) (e : Space) :
    LineChart p (velocity j e) q 0 x e (displacement p q j) := by
  have he : Equilibrium (move p j 0) q x := by simpa using hx.1
  have hg := smooth_displacement hq he
  have zero := (equilibrium_iff hq he.1).mp he
  have lim := hg.continuousAt.tendsto.prodMk_nhds (tendsto_id : Tendsto (fun y => y) (𝓝 x) (𝓝 x))
  rw [zero] at lim
  have clear : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (hx.1.1 i)
  refine ⟨zero,?_⟩
  filter_upwards [clear,hx.2,hg.eventually (by simp),
    lim.eventually (eventually_away hx.1.1 j)] with y away iso smooth free
  have base := (equilibrium_iff hq free).mpr rfl
  refine ⟨away,smooth.continuousAt,fun eq => iso (by simpa [eq] using base),fun a => ?_⟩
  rw [move_line,smul_zero,add_zero]
  exact ⟨fun root => (equilibrium_iff hq root.1).mp root,fun eq => eq ▸ base⟩

/-- At each sufficiently small displacement magnitude, the two roots
lie on opposite sides of a fixed plane through the original root. -/
theorem opposite_hits {k : ℕ} {A : Space ≃L[ℝ] Space}
    (hq : q j ≠ 0) (hx : x ∈ isolatedLocus p q) (hU : U ∈ 𝓝 x) (he : e ≠ 0)
    (principal : Principal (field p q) x H k)
    (err : (fun y => displacement p q j y - A (field p q y)) =o[𝓝 x] field p q)
    (s : PowerSection H (A.symm e)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ U, ∃ z ∈ U, 0 < s.height x y ∧ s.height x z < 0 ∧
      (∃ a : ℝ, |a| = t ∧ Equilibrium (move p j (a • e)) q y) ∧
      (∃ a : ℝ, |a| = t ∧ Equilibrium (move p j (a • e)) q z) := by
  simpa only [move_line,smul_zero,add_zero] using
    (move_chart hq hx e).opposite_hits hU he principal err s

end
end Max.Hypotheses.PolyMax.OneSite
