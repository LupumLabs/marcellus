import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Pencil

/-! # The common distance scale at a weak site -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Finset Sheet Electrostatics Conditioned.WeakSite

variable {n : ℕ} {p : Fin n → Space} {i o : Fin n} (d : Fin n → ℕ)

private theorem near (hp : Function.Injective p) (ne : i ≠ o) (u : Signs n) :
    ∃ x : ℕ → Space, Tendsto x atTop (𝓝 (p i)) ∧
      ∀ᶠ k in atTop, Equilibrium p (charges (ray d o k) u) (x k) ∧
        x k ∈ Metric.closedBall (p i) (1 / width k) := by
  classical
  have h (k : ℕ) : ∃ y, (Dominant p (charges (ray d o k) u) o (width k) ∧ 0 < k) →
      y ∈ Metric.closedBall (p i) (1 / width k) ∧ Equilibrium p (charges (ray d o k) u) y := by
    by_cases hk : Dominant p (charges (ray d o k) u) o (width k) ∧ 0 < k
    · obtain ⟨z,hz,root,_⟩ := hk.1.unique ne
        (mul_ne_zero (polarity_ne _) (ray_pos d hk.2 _).ne')
      exact ⟨z,fun _ => ⟨hz,root⟩⟩
    · exact ⟨0,fun p => (hk p).elim⟩
  choose x hx using h
  have ok := (dominant_signs d hp o u).and (eventually_gt_atTop 0)
  refine ⟨x,Metric.tendsto_nhds.mpr ?_,ok.mono fun k hk => (hx k hk).symm⟩
  intro ε pe
  filter_upwards [ok,(tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop grow).eventually
    (gt_mem_nhds pe)] with k hk le
  exact (Metric.mem_closedBall.mp (hx k hk).1).trans_lt le

private def normalizedCharge (o : Fin n) (u : Signs n) (k : ℕ) (j : Fin n) :=
  charges (ray d o k) u j / (k:ℝ)^6

private theorem limit_normalizedCharge (o : Fin n) (u : Signs n) (j : Fin n) :
    Tendsto (fun k => normalizedCharge d o u k j) atTop (𝓝 (if j = o then polarity (u o) else 0)) := by
  by_cases e : j = o
  · subst j
    rw [if_pos rfl]
    have lim := (tilt_limit d o).const_mul (polarity (u o))
    rw [mul_one] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [normalizedCharge,charges,ray,spike]
    field_simp
  · have pow : Tendsto (fun k : ℕ => (k:ℝ)^6) atTop atTop :=
      (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa [normalizedCharge,charges,ray,spike,e] using
      ((tilt_limit d j).const_mul (polarity (u j))).div_atTop pow

private theorem background (hp : Function.Injective p) (ne : i ≠ o) (u : Signs n)
    {x : ℕ → Space} (hx : Tendsto x atTop (𝓝 (p i))) :
    Tendsto (fun k => ‖target p (normalizedCharge d o u k) i (x k)‖) atTop
      (𝓝 (1 / dist (p i) (p o)^2)) := by
  let b (j : Fin n) := if j = o then polarity (u o) else 0
  have lim : Tendsto (fun k => target p (normalizedCharge d o u k) i (x k)) atTop
      (𝓝 (target p b i (p i))) := by
    apply Tendsto.neg
    refine tendsto_finsetSum (univ.erase i) fun j hj => ?_
    have diff := hx.sub (tendsto_const_nhds (x := p j))
    have nz : ‖p i - p j‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.ne (mem_erase.mp hj).1.symm))
    exact ((limit_normalizedCharge d o u j).div (diff.norm.pow 3) (pow_ne_zero 3 nz)).smul diff
  have eq : target p b i (p i) = -source (polarity (u o)) (p i - p o) := by
    rw [target,sum_eq_single o]
    · simp [b]
    · intro j _ d
      simp [b,d,source]
    · simp [ne.symm]
  have sign : |polarity (u o)| = 1 := by cases e : u o <;> simp [polarity]
  have result := lim.norm
  rwa [eq,norm_neg,norm_source _ (sub_ne_zero.mpr (hp.ne ne)),sign,← dist_eq_norm] at result

private theorem scale_root {u : Signs n} {x : Space} {k : ℕ}
    (hx : Equilibrium p (charges (ray d o k) u) x) :
    Equilibrium p (normalizedCharge d o u k) x := by
  refine ⟨hx.1,?_⟩
  calc
    field p (normalizedCharge d o u k) x = ((k:ℝ)^6)⁻¹ • field p (charges (ray d o k) u) x := by
      rw [field,field,smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_smul,weight,weight,normalizedCharge]
      congr 1
      ring
    _ = 0 := by rw [hx.2,smul_zero]

/-- On every signing the leading distance at a weak site is independent of the signs. -/
theorem ray_near (hp : Function.Injective p) (ne : i ≠ o) (u : Signs n) :
    ∃ x : ℕ → Space, Tendsto x atTop (𝓝 (p i)) ∧
      Tendsto (fun k : ℕ => (k:ℝ)^3 * dist (x k) (p i)) atTop (𝓝 (dist (p i) (p o))) ∧
      ∀ᶠ k in atTop, Equilibrium p (charges (ray d o k) u) (x k) ∧
        x k ∈ Metric.closedBall (p i) (1 / width k) := by
  obtain ⟨x,hx,root⟩ := near d hp ne u
  refine ⟨x,hx,?_,root⟩
  have pos := dist_pos.mpr (hp.ne ne)
  have lim := ((tilt_limit d i).div
    (background d hp ne u hx) (by positivity)).sqrt
  rw [one_div_one_div,Real.sqrt_sq pos.le] at lim
  apply lim.congr'
  filter_upwards [root,eventually_gt_atTop 0] with k ⟨hk,_⟩ pk
  have eq := (scale_root d hk).2
  rw [Dominant.split_field _ _ i,sub_eq_zero] at eq
  have absq : |normalizedCharge d o u k i| = tilt d k i / (k:ℝ)^6 := by
    have sign : |polarity (u i)| = 1 := by cases e : u i <;> simp [polarity]
    simp [normalizedCharge,charges,abs_div,sign,spike,ray,ne,abs_of_pos (tilt_pos d k i)]
  rw [Pi.div_apply,← eq,norm_source _ (sub_ne_zero.mpr (hk.1 i)),absq,← dist_eq_norm]
  have nz := dist_pos.mpr (hk.1 i)
  have ht := tilt_pos d k i
  have alg : tilt d k i / (tilt d k i / (k:ℝ)^6 / dist (x k) (p i)^2) = ((k:ℝ)^3 * dist (x k) (p i))^2 := by
    field_simp
  rw [alg,Real.sqrt_sq (by positivity)]

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
