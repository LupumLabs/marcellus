import Max.Hypotheses.PolyMax.Energy.Orientation

/-! # Properness of the logarithmic gradient away from the zero value

Near a pole or a physical equilibrium, the persistent branch of the
cleared equation is constant for every tilt. Local uniqueness excludes
any approaching level points of bounded tilt. At infinity the logarithmic
gradient tends uniformly to zero.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a x : Space}

theorem smooth_family (p : Fin n → Space) (q : Fin n → ℝ) :
    ContDiff ℝ 2 (Function.uncurry (cleared p q)) := by
  have h := (contDiff_cleared p q 0).comp (contDiff_snd (E := Space))
  have k := ((contDiff_norm_sq ℝ).comp
    ((Index.contDiff_cleared p q).comp (contDiff_snd (E := Space)))).smul contDiff_fst
  simpa [cleared, Function.comp_def] using! h.add k

private theorem exclude_fixed (a : Space) (fixed : ∀ b, cleared p q b x = 0)
    (outside : ¬ domain p q x) (nz : (fderiv ℝ (cleared p q a) x).det ≠ 0) :
    ∀ᶠ z : Space × Space in 𝓝 (a,x), z.2 ∉ fiber p q z.1 := by
  obtain ⟨g, _, _, _, unique⟩ := JetPersistence.persistence_unique_at (F := cleared p q)
    ((smooth_family p q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
    (fixed a) ((det_ne_iff_bijective _).mp nz)
  have c : ContinuousAt (fun z : Space × Space => (z.1,x)) (a,x) :=
    continuousAt_fst.prodMk continuousAt_const
  filter_upwards [unique, c.eventually unique] with z hz hfix hit
  have eq : z.2 = x := (hz.mp (cleared_zero_iff.mpr (.inr (.inr hit)))).symm.trans
    (hfix.mp (fixed z.1))
  exact outside (eq ▸ (show domain p q z.2 from ⟨hit.1, hit.2.1⟩))

theorem closed_graph (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    IsClosed {z : Space × Space | z.2 ∈ fiber p q z.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨a,x⟩ hx
  change ∀ᶠ z : Space × Space in 𝓝 (a,x), z.2 ∉ fiber p q z.1
  by_cases zero : cleared p q a x = 0
  · rcases cleared_zero_iff.mp zero with ⟨i,rfl⟩ | h | h
    · exact exclude_fixed a (fun b => cleared_site p q b i) (fun k => k.1 i rfl)
        (det_cleared_site_neg hp hq a i).ne
    · exact exclude_fixed a (fun _ => cleared_zero_iff.mpr (.inr (.inl h)))
        (fun k => k.2 h.2) (physical_sign a (reg _ h)).ne'
    · exact (hx h).elim
  have near := (smooth_family p q).continuous.continuousAt (x := (a,x))
  exact (near.eventually_ne zero).mono fun _ h hit => h (cleared_zero_iff.mpr (.inr (.inr hit)))

theorem level_small (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → ‖level p q x‖ < ε := by
  obtain ⟨R, pos, bound⟩ := jacobian_small far he
  refine ⟨R, pos, fun x hx => ?_⟩
  have small := bound x hx
  have hn : 0 < ‖field p q x‖ := pos_of_mul_pos_right
    ((norm_nonneg _).trans_lt small) he.le
  rw [level, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (by positivity)]
  exact ((jacobian p q x).le_opNorm _).trans_lt
    ((mul_lt_mul_of_pos_right small hn).trans_eq (by ring))

/-- Compact families of nonzero levels stay in a compact subset of the
physical nonvanishing domain. Critical levels are allowed. -/
theorem level_compact (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    {K : Set Space} (compact : IsCompact K) (away : (0 : Space) ∉ K) :
    IsCompact ({x | domain p q x} ∩ level p q ⁻¹' K) := by
  obtain ⟨ε, pos, gap⟩ := Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds away)
  obtain ⟨R, _, small⟩ := level_small far pos
  let S := (K ×ˢ Metric.closedBall (0 : Space) R) ∩ {z | z.2 ∈ fiber p q z.1}
  have h : IsCompact S := (compact.prod (isCompact_closedBall _ _)).inter_right
    (closed_graph hp hq reg)
  suffices Prod.snd '' S = {x | domain p q x} ∩ level p q ⁻¹' K by
    rw [← this]
    exact h.image continuous_snd
  ext x
  constructor
  · rintro ⟨⟨a,y⟩, ⟨⟨ha,_⟩, off, nz, eq⟩, rfl⟩
    refine ⟨⟨off,nz⟩, ?_⟩
    change level p q y ∈ K
    rwa [show level p q y = a from eq]
  · rintro ⟨⟨off,nz⟩, mem⟩
    refine ⟨(level p q x,x), ⟨⟨mem, ?_⟩, off, nz, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun gt => gap (Metric.mem_ball.mpr (by
      rw [dist_zero_right]; exact small x gt.le)) mem

end
end Max.Hypotheses.PolyMax.Energy
