import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Estimate
import Max.Hypotheses.PolyMax.Conditioned

/-! # Counting wells at different heights in one distance chart -/

namespace Max.Hypotheses.PolyMax.Conditioned.Adaptive

open Electrostatics Packing.Charts Parabolic Metric Topology

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Chart Space}

private theorem polynomial (c : Chart Space) (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) :
    Degree (64*L+100) (fun z => -(score c p q L (point c.center z))^2) := by
  let m := order L
  have g := Degree.sum (g := fun j z => (multiplier c m (point c.center z) *
    vector c (series m) p q (point c.center z) j)^2) Finset.univ fun j _ =>
      (degree_vector c (series m) p q (degree_series m) j).pow 2
  refine ((g.scale (-1)).mono (by unfold m order; omega)).congr fun z => ?_
  rw [score,mul_pow,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,mul_pow,← Finset.mul_sum,m,neg_one_mul]

/-- Each root has its own precision k, center j, and clearance r. Only the
exponent L and the fitted chart c are shared. -/
theorem chart_count [DecidableEq Space] (active : ∃ i, q i ≠ 0) (T : Finset Space)
    (good : ∀ x ∈ T, Deep p q L x)
    (fit : ∀ x ∈ T, ∃ r, Fits (Finset.univ.image p) c x r) :
    T.card ≤ (64*L+100)^3 := by
  choose r h using fun x : T => fit x x.property
  choose j k cert small bits using fun x : T => good x x.property
  have pos (x) := (h x).positive
  have hit (x) : ∃ i, dist x.val (p i) = r x := by
    obtain ⟨v,hv,eq⟩ := (h x).realized
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨i,eq⟩
  have low (x : T) (i) : r x ≤ dist x.val (p i) :=
    (h x).minimal _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  let K (x : T) := closedBall x.val (radius (k x) (r x))
  let a (x : T) := level c p q L (k x) (r x) x
  have near (x) (y) (hy : y ∈ K x) : dist x.val y ≤ radius (k x) (r x) :=
    (dist_comm _ _).le.trans (mem_closedBall.mp hy)
  have wells (x : T) := well (h x) active (cert x) (small x) (bits x)
  obtain ⟨Q,deg,ev⟩ := polynomial c p q L
  have check (x : T) (z : Parameter) :
      -(a x)^2 < MvPolynomial.eval z Q ↔ score c p q L (point c.center z) < a x := by
    have nonneg (y : Space) : 0 ≤ score c p q L y := by unfold score multiplier; positivity
    rw [ev,neg_lt_neg_iff]
    exact sq_lt_sq₀ (nonneg _) ((nonneg _).trans (wells x).1.le)
  suffices Fintype.card T ≤ (64*L+100)^Fintype.card (Fin 3) by simpa using this
  refine peak_bound_levels (fun x => -(a x)^2) (by omega) deg
    (fun x => Parabolic.proper c.center (isCompact_closedBall x.val (radius (k x) (r x)))) ?_ ?_ ?_
  · intro x z hz pass
    have close := near x _ hz
    have lt := (check x z).mp pass
    rcases close.eq_or_lt with edge|lt'
    · exact (lt.not_ge ((wells x).2 _ edge (close.trans (radius_le _ (pos x))))).elim
    exact (Parabolic.continuous c.center).continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds_of_mem (mem_ball.mpr ((dist_comm _ _).le.trans_lt lt')))
  · intro x
    obtain ⟨z,eq⟩ := Parabolic.surjective c.center x.val
    refine ⟨z,?_,(check x z).mpr ?_⟩
    · change point c.center z ∈ K x
      rw [eq]
      exact mem_closedBall_self (radius_pos (pos x)).le
    · rw [eq]
      exact (wells x).1
  · intro x y z hx hy _
    have d := dist_triangle_right x.val y.val (point c.center z)
    have a₁ := near x _ hx
    have a₂ := near y _ hy
    apply Subtype.ext
    rcases le_total (radius (k x) (r x)) (radius (k y) (r y)) with le|le
    · exact (cert y).exclusion active (hit y) (low y) (by rw [dist_comm]; linarith) (cert x).root.2
    · exact ((cert x).exclusion active (hit x) (low x) (by linarith) (cert y).root.2).symm

/-- The number of deep-gap roots is linear in the number of sites even
when every root uses a different witnessing label. -/
theorem deep_count (active : ∃ i, q i ≠ 0) (T : Finset Space) (good : ∀ x ∈ T, Deep p q L x) :
    T.card ≤ 31*n*(64*L+100)^3 := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt active.choose.isLt
  have off (x) (hx : x ∈ T) : ∀ i, x ≠ p i := by
    obtain ⟨_,_,cert,_,_⟩ := good x hx
    exact cert.root.1
  exact count_sites hn p off fun _ U sub fit => chart_count active U (fun x hx => good x (sub hx)) fit

end
end Max.Hypotheses.PolyMax.Conditioned.Adaptive
