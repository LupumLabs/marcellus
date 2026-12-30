import Max.Hypotheses.PolyMax.Challenge.Path.Ray

/-! # Rational paths in general position at every integer time -/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Electrostatics Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {q : Fin n → ℝ} {a b : Fin n → Space} {K : ℕ → ℕ}

private theorem nearby [NeZero n] (H : RegularPosition a q) :
    ∀ᶠ p in 𝓝 a, RegularPosition p q := by
  have inj := eventually_injective_family (g := fun i (u : Fin n → Space) => u i)
    (fun i => (continuous_apply i).continuousAt) H.injective
  have gp : ∀ᶠ p in 𝓝 a, GeneralPosition p := by
    refine eventually_all.mpr fun e => ?_
    have ct : Continuous (fun p => (edges p e).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      simp only [edges,Matrix.of_apply]
      fun_prop
    exact ct.continuousAt.eventually_ne (H.position e)
  filter_upwards [inj,gp,eventually_dipole_regular H.injective H.active H.dipole H.nondegenerate]
    with p hp hg h
  exact .of_regular hp H.active hg h.1 h.2

private theorem scaled (H : RegularPosition a q) {s : ℝ} (pos : 0 < s) :
    RegularPosition (s • a) q := by
  simpa only [one_smul] using H.smul pos zero_lt_one

def RationalSites (a : Fin n → Space) : Prop :=
  ∃ v : Fin n → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = a i j

/-- The countable intersection is open because its limit is regular. -/
private theorem offsets [NeZero n] (v : RegularPosition b q) (a : Fin n → Space) :
    ∃ᶠ p in 𝓝 a, RationalSites p ∧ ∀ j : ℕ, RegularPosition (p + (j:ℝ) • b) q := by
  let U (j : ℕ) := {p | RegularPosition (p + (j:ℝ) • b) q}
  have op (j : ℕ) : IsOpen (U j) := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    exact ((continuous_id.add continuous_const).tendsto p).eventually
      (nearby (show RegularPosition (p + (j:ℝ) • b) q from hp))
  have dense (j : ℕ) : Dense (U j) := by
    intro p
    rw [mem_closure_iff_frequently]
    have lim : Tendsto (fun x => x - (j:ℝ) • b) (𝓝 (p + (j:ℝ) • b)) (𝓝 p) := by
      simpa using (show Continuous (fun x => x - (j:ℝ) • b) by fun_prop).tendsto
        (p + (j:ℝ) • b)
    apply lim.frequently
    exact (frequently_rational_position _ v.active).mono fun r hr => by
      simpa [U] using hr.1
  have all := dense_iInter_of_isOpen op dense
  rw [← frequently_frequently_nhds]
  refine (mem_closure_iff_frequently.mp (all a)).mono fun p hp => ?_
  let F := (atTop : Filter ℕ) ×ˢ 𝓝 p
  have inv : Tendsto (fun z : ℕ × (Fin n → Space) => (z.1:ℝ)⁻¹) F (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_fst).inv_tendsto_atTop
  have lim : Tendsto (fun z : ℕ × (Fin n → Space) => (z.1:ℝ)⁻¹ • z.2 + b) F (𝓝 b) := by
    simpa only [zero_smul,zero_add] using (inv.smul tendsto_snd).add (tendsto_const_nhds (x := b))
  have tail : ∀ᶠ z in F, z.2 ∈ U z.1 := by
    filter_upwards [lim.eventually (nearby v),tendsto_fst.eventually (eventually_gt_atTop (0:ℕ))]
      with z hz pos
    have h : 0 < (z.1:ℝ) := Nat.cast_pos.mpr pos
    simpa only [U,mem_setOf_eq,smul_add,smul_inv_smul₀ h.ne'] using scaled hz h
  have keep : ∀ᶠ x in 𝓝 p, ∀ j : ℕ, x ∈ U j :=
    uniform_nat (fun j => (op j).mem_nhds (mem_iInter.mp hp j)) tail
  exact ((GeneralPosition.frequently_rational p).and_eventually keep).mono fun _ h => ⟨h.1.2,h.2⟩

/-- Choose one rational velocity and one rational offset simultaneously
regular in general position at every integer time. -/
theorem rational_ray [NeZero n] (active : ∀ i, q i ≠ 0)
    {P : (Fin n → Space) → (Fin n → Space) → Prop}
    (near : ∀ᶠ z in 𝓝 (a,b), P z.1 z.2) :
    ∃ p v, P p v ∧ RationalSites p ∧ RationalSites v ∧
      RegularPosition v q ∧ ∀ j : ℕ, RegularPosition (p + (j:ℝ) • v) q := by
  have vel : Tendsto (fun v => (a,v)) (𝓝 b) (𝓝 (a,b)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  obtain ⟨v,⟨gp,rv⟩,first⟩ := ((frequently_rational_position b active).and_eventually
    (vel.eventually (eventually_eventually_nhds.mpr near))).exists
  have pos : Tendsto (fun p => (p,v)) (𝓝 a) (𝓝 (a,v)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  obtain ⟨p,⟨rp,all⟩,last⟩ := ((offsets gp a).and_eventually (pos.eventually first)).exists
  exact ⟨p,v,last,rp,rv,gp,all⟩

theorem Ray.rational_sites (r : Ray q a b K l) :
    ∃ p v, Ray q p v K l ∧ RationalSites p ∧ RationalSites v ∧
      RegularPosition v q ∧ ∀ j : ℕ, RegularPosition (p + (j:ℝ) • v) q := by
  letI : NeZero n := ⟨fun h => r.limit.mass (by subst n; simp)⟩
  have lim : Tendsto (fun z => (q,z)) (𝓝 (a,b)) (𝓝 (q,a,b)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  exact rational_ray (P := fun p v => Ray q p v K l) r.limit.active (lim.eventually r.near)

theorem Ray.rational_charges (r : Ray q a b K l) (h : ℕ) :
    ∃ᶠ w in 𝓝 q, Ray w a b K l ∧ DistinctSums h w ∧
      ∃ u : Fin n → ℚ, (fun i => (u i : ℝ)) = w := by
  have ct : Tendsto (fun w => (w,a,b)) (𝓝 q) (𝓝 (q,a,b)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  exact ((DistinctSums.frequently_rational q h).and_eventually (ct.eventually r.near)).mono
    fun _ g => ⟨g.2,g.1⟩

end
end Max.Hypotheses.PolyMax.Challenge.Path
