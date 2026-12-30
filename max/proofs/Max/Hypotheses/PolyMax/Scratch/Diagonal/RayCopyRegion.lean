import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyTrap

/-! # A compact region away from every original source

For fixed positive lower and finite upper target magnitudes the inverse
images stay in a compact subset of the pole complement. Enlarge that set
to contain small closed balls around the selected regular zeroes.
No restriction on the net charge is needed for this step.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyRegion

open Electrostatics Level LevelPeak Set Metric Filter Topology RayCopyTrap RayCopyCount
set_option autoImplicit false
noncomputable section

variable {n m k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {w : Fin k → Space} {x c : Space} {e H : ℝ}

def Away (p : Fin n → Space) (K : Set Space) := ∀ x ∈ K, ∀ i, x ≠ p i

def band (p : Fin n → Space) (q : Fin n → ℝ) (e H : ℝ) :=
  {x | (∀ i, x ≠ p i) ∧ e ≤ ‖field p q x‖ ∧ ‖field p q x‖ ≤ H}

theorem compact (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (he : 0 < e) (H : ℝ) :
    IsCompact (closure (band p q e H)) ∧ Away p (closure (band p q e H)) := by
  constructor
  · let R := ‖p‖ + Real.sqrt ((∑ i, ‖q i‖) / e)
    apply (isCompact_closedBall (0 : Space) R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    have ne := norm_pos_iff.mp (he.trans_le hx.2.1)
    refine (LevelCapture.bound (p := p) (q := q) ne
      (LevelBias.zeros.mpr (.inr ⟨hx.1,rfl⟩))).trans ?_
    exact add_le_add_right
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) he hx.2.1)) _
  intro x hx i eq
  subst x
  have pos := abs_pos.mpr (hq i)
  have near := eventually_nhdsWithin_iff.mp ((Energy.Flux.pole_field hp q i).eventually
    (lt_mem_nhds (half_lt_self pos)))
  have ct : Continuous (fun y => dist y (p i)^2 * H) := by fun_prop
  have low := (ct.continuousAt (x := p i)).eventually
    (gt_mem_nhds (show dist (p i) (p i)^2 * H < |q i| / 2 by simp [pos]))
  obtain ⟨y,hy,hi,lo⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (near.and low)).exists
  exact (hi (hy.1 i)).not_ge ((mul_le_mul_of_nonneg_left hy.2.2 (sq_nonneg _)).trans lo.le)

theorem halo (h : Regular p q 0 x) :
    ∃ r > 0, Away p (closedBall x r) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), ∀ y ∈ sphere x r, e < ‖field p q y‖ := by
  let u := ContinuousLinearMap.isUnit_iff_bijective.mpr h.bij
  let E := ContinuousLinearEquiv.ofUnit u.unit
  have diff : HasStrictFDerivAt (field p q) (E : Space →L[ℝ] Space) x := by
    rw [show (E : Space →L[ℝ] Space) = _ from u.unit_spec,fderiv_field h.off]
    exact hasStrictFDerivAt_field h.off
  let f := diff.toOpenPartialHomeomorph (field p q)
  have near : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => continuousAt_id.eventually_ne (h.off i)
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem near (f.open_source.mem_nhds diff.mem_toOpenPartialHomeomorph_source))
  refine ⟨r,hr,fun _ h => (sub h).1,?_⟩
  apply (isCompact_sphere x r).eventually_forall_of_forall_eventually
  intro y hy
  have mem := sub (sphere_subset_closedBall hy)
  have nz : field p q y ≠ 0 := by
    intro eq
    have id := f.injOn mem.2 diff.mem_toOpenPartialHomeomorph_source (eq.trans h.value.symm)
    exact (dist_pos.mp (hr.trans_eq (mem_sphere.mp hy).symm)) id
  have atY : ContinuousAt (field p q) y := (hasStrictFDerivAt_field mem.1).continuousAt
  have ct : ContinuousAt (fun z : ℝ × Space => ‖field p q z.2‖) (0,y) :=
    (atY.comp (x := (0,y)) (f := Prod.snd) continuousAt_snd).norm
  exact continuousAt_fst.eventually_lt ct (norm_pos_iff.mpr nz)

theorem exists_region (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (hc : c ≠ 0) (endpt : Exact p q c w) :
    ∃ K : Set Space, IsCompact K ∧ Away p K ∧ Shelter p q z c K ∧ Finish p q c K k := by
  choose r hr off early using fun j => halo (s.reg j)
  obtain ⟨e,⟨pos,low⟩,walls⟩ := ((eventually_mem_nhdsWithin.and
    ((gt_mem_nhds (norm_pos_iff.mpr hc) : Set.Iio ‖c‖ ∈ 𝓝 0) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)))).and
    ((eventually_all.mpr early).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < e at pos
  change e < ‖c‖ at low
  obtain ⟨cp,away⟩ := compact hp hq pos ‖c‖
  have balls := isCompact_iUnion fun j => isCompact_closedBall (z j) (r j)
  have openSet : IsOpen {y | ∀ i, y ≠ p i} :=
    isOpen_iff_mem_nhds.mpr fun _ h =>
      eventually_all.mpr fun i => continuousAt_id.eventually_ne (h i)
  obtain ⟨K,hK,sub,out⟩ := exists_compact_between (cp.union balls) openSet
    (union_subset away (iUnion_subset off))
  refine ⟨K,hK,out,?_,?_⟩
  · intro j
    refine ⟨z j,r j,e,mem_ball_self (hr j),fun _ h => sub (.inr (mem_iUnion.mpr ⟨j,h⟩)),
      walls j,?_⟩
    intro y hy
    by_contra! bad
    exact hy.2 (sub (.inl (subset_closure ⟨out hy.1,bad⟩)))
  have cover : fiber p q c K ⊆ range w :=
    fun y h => endpt.all y (out h.1) h.2
  refine ⟨(finite_range w).subset cover,?_,?_⟩
  · simpa only [ncard_range_of_injective endpt.inj,Nat.card_fin] using
      ncard_le_ncard cover (finite_range w)
  intro y hy
  have b : y ∈ band p q e ‖c‖ := ⟨out hy.1,by rw [hy.2]; exact ⟨low.le,le_rfl⟩⟩
  refine ⟨sub (.inl (subset_closure b)),?_⟩
  obtain ⟨i,rfl⟩ := cover hy
  exact endpt.reg i

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyRegion
