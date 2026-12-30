import Max.Hypotheses.PolyMax.Splitting.Planar
import Max.Hypotheses.PolyMax.Splitting.Planar.Implicit.Scaled
import Max.Hypotheses.PolyMax.Splitting.Strength.Chart

/-! # Paired roots from a regular hit in the site plane

The rescaled implicit equation gives a root at either signed spatial
scale. For spatial scale `s` the strength scale is `±s^k`. The two
spatial signs therefore give the same absolute perturbation and roots
in opposite open half-spaces. The argument works in any site span.
-/

namespace Max.Hypotheses.PolyMax.Strength

open Electrostatics Filter Topology Set PlaneTarget
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q e : Fin n → ℝ} {x : Space}
    {H : Space → Space} {k : ℕ} {U : Set Space}

/-- At each small signed spatial scale, the branch stays in the site span. -/
theorem planar_side (off : ∀ i, x ≠ p i) (hU : U ∈ 𝓝 x)
    (principal : Principal (field p q) x H k) (mem : x ∈ affineSpan ℝ (range p))
    {u : vectorSpan ℝ (range p)} (hu : (u : Space) ≠ 0)
    {c : ℝ} (hit : H u + c • field p e x = 0)
    (reg : Function.Bijective (fderiv ℝ (fun v : vectorSpan ℝ (range p) =>
      (vectorSpan ℝ (range p)).orthogonalProjectionOnto (H v)) u)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∃ y ∈ U, 0 < s * ⟪y-x,(u : Space)⟫ ∧
      Equilibrium p (q + (s ^ k * c) • e) y ∧ y ∈ affineSpan ℝ (range p) := by
  let E := vectorSpan ℝ (range p)
  let g (y : Space) := c • field p e y
  have hg : AnalyticAt ℝ g x := (analyticAt_const (v := c)).smul (analyticAt_field off e)
  let P (s : ℝ) (v : E) := x + s • (v : Space) ∈ U ∧
    (∀ i, x + s • (v : Space) ≠ p i) ∧ 0 < ⟪(v : Space),(u : Space)⟫
  have near : ∀ᶠ z in 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 u, P z.1 z.2 := by
    let l := 𝓝[≠] (0 : ℝ) ×ˢ 𝓝 u
    have hs : Tendsto Prod.fst l (𝓝 (0 : ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
    have hv : Tendsto (fun z : ℝ × E => (z.2 : Space)) l (𝓝 (u : Space)) :=
      (E.subtypeL.continuous.tendsto u).comp tendsto_snd
    have hx : Tendsto (fun z : ℝ × E => x + z.1 • (z.2 : Space)) l (𝓝 x) := by
      simpa using! ((hs.smul hv).const_add x)
    have away : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => isOpen_ne.mem_nhds (off i)
    exact (hx.eventually hU).and ((hx.eventually away).and
      ((hv.inner (tendsto_const_nhds (x := (u : Space)))).eventually
        (lt_mem_nhds (real_inner_self_pos.mpr hu))))
  filter_upwards [scaled principal (analyticAt_field off q) hg hit reg near,
    self_mem_nhdsWithin] with s h hs
  obtain ⟨v,⟨inside,away,pos⟩,proj⟩ := h
  change s ≠ 0 at hs
  let y := x + s • (v : Space)
  have hv : s • (v : Space) ∈ E := E.smul_mem s v.property
  have plane : y ∈ affineSpan ℝ (range p) := by
    have hd : s • (v : Space) ∈ (affineSpan ℝ (range p)).direction := by
      rw [direction_affineSpan]; exact hv
    simpa only [y,vadd_eq_add,add_comm] using AffineSubspace.vadd_mem_of_mem_direction hd mem
  refine ⟨y,inside,?_,⟨away,?_⟩,plane⟩
  · rw [show y - x = s • (v : Space) from add_sub_cancel_left _ _,
      real_inner_smul_left,← mul_assoc,← sq]
    exact mul_pos (sq_pos_of_ne_zero hs) pos
  · have m : (s ^ k)⁻¹ • field p q y + g y ∈ E :=
      E.add_mem (E.smul_mem _ (field_mem mem q hv)) (E.smul_mem c (field_mem mem e hv))
    have eq : (s ^ k)⁻¹ • field p q y + g y = 0 := by
      apply norm_eq_zero.mp
      rw [← E.norm_orthogonalProjectionOnto_apply m,proj,norm_zero]
    have sol := congrArg (fun a : Space => s ^ k • a) eq
    rw [add_strength]
    simpa only [g,smul_add,smul_inv_smul₀ (pow_ne_zero k hs),smul_smul,smul_zero] using sol

/-- A regular in-plane hit gives two distinct nearby equilibria at each
small strength magnitude, with either sign allowed for each root. -/
theorem paired_of_planar_in_plane (off : ∀ i, x ≠ p i) (hU : U ∈ 𝓝 x) (ne : field p e x ≠ 0)
    (principal : Principal (field p q) x H k)
    (mem : x ∈ affineSpan ℝ (range p))
    (s : PlanarHit (vectorSpan ℝ (range p)) H (-field p e x)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), OneSite.Opposite.Pair
      (fun h z => Equilibrium p (q + h) z ∧ z ∈ affineSpan ℝ (range p)) U e t := by
  obtain ⟨u,hit,reg⟩ := s
  have oriented : ∃ c : ℝ, |c| = 1 ∧ H u + c • field p e x = 0 := by
    rcases hit with h | h
    · exact ⟨1,abs_one,by simp [h]⟩
    · exact ⟨-1,by simp,by simp [h]⟩
  obtain ⟨c,hc,h⟩ := oriented
  have hu : (u : Space) ≠ 0 := by
    intro hu
    have zero : H 0 = 0 := by simpa [zero_pow principal.pos.ne'] using principal.hom 0 0
    rw [hu,zero,zero_add] at h
    exact smul_ne_zero (show c ≠ 0 by rintro rfl; simp at hc) ne h
  have branch := planar_side off hU principal mem hu h reg
  let r (t : ℝ) := t ^ (k : ℝ)⁻¹
  have lim : Tendsto r (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).rpow_const_nhds_zero
        (inv_pos.mpr (by exact_mod_cast principal.pos))
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < r t :=
    by filter_upwards [self_mem_nhdsWithin] with t ht using Real.rpow_pos_of_pos ht _
  have plus : Tendsto r (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim,pos.mono fun _ ht => ht.ne'⟩
  have minus : Tendsto (fun t => -r t) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using lim.neg,pos.mono fun _ ht => neg_ne_zero.mpr ht.ne'⟩
  filter_upwards [plus.eventually branch,minus.eventually branch,pos,self_mem_nhdsWithin]
    with t good bad ht ht'
  obtain ⟨y,hy,py,ey⟩ := good
  obtain ⟨z,hz,pz,ez⟩ := bad
  have power : (r t) ^ k = t := Real.rpow_inv_natCast_pow
    (show 0 < t from ht').le principal.pos.ne'
  refine ⟨y,hy,z,hz,?_,⟨r t ^ k * c,?_,ey⟩,(-r t) ^ k * c,?_,ez⟩
  · rintro rfl
    rw [neg_mul] at pz
    exact py.not_ge (neg_pos.mp pz).le
  · rw [abs_mul,hc,mul_one,abs_pow,abs_of_pos ht,power]
  · rw [abs_mul,hc,mul_one,abs_pow,abs_neg,abs_of_pos ht,power]

/-- Forgetting the plane gives an ambient pair for the global selection. -/
theorem paired_of_planar (hx : x ∈ isolatedLocus p q) (hU : U ∈ 𝓝 x) (ne : field p e x ≠ 0)
    (principal : Principal (field p q) x H k)
    (mem : x ∈ affineSpan ℝ (range p))
    (s : PlanarHit (vectorSpan ℝ (range p)) H (-field p e x)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Paired p q U e t := by
  filter_upwards [paired_of_planar_in_plane hx.1.1 hU ne principal mem s] with t h
  obtain ⟨y,hy,z,hz,ne,⟨r,hr,yr,_⟩,s,hs,zs,_⟩ := h
  exact ⟨y,hy,z,hz,ne,⟨r,hr,yr⟩,s,hs,zs⟩

end
end Max.Hypotheses.PolyMax.Strength
