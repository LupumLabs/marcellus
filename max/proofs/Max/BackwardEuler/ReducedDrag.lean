import Std

/-!
# Electrical reduction on a periodic gradient mode

One unit-spacing periodic x-row from the periodic coupled-solver oracle. The native
velocity has only a y component and depends only on x. For unit induction along
+z, only the x faces contribute motional voltage. Repeating the row in y and z
gives the oracle's 3³ fixture.
-/

namespace Max.ReducedDrag

@[ext] structure Row where
  at0 : Rat
  at1 : Rat
  at2 : Rat
  deriving DecidableEq

def scale (a : Rat) (v : Row) : Row := ⟨a * v.at0, a * v.at1, a * v.at2⟩

def dot (v w : Row) : Rat := v.at0 * w.at0 + v.at1 * w.at1 + v.at2 * w.at2

def weighted (w v : Row) : Row := ⟨w.at0 * v.at0, w.at1 * v.at1, w.at2 * v.at2⟩

def positiveWeights (w : Row) : Prop := 0 < w.at0 ∧ 0 < w.at1 ∧ 0 < w.at2

/-- Tail minus head on the cycle 0 → 1 → 2 → 0, including the seam. -/
def drop (phi : Row) : Row := ⟨phi.at0 - phi.at1, phi.at1 - phi.at2, phi.at2 - phi.at0⟩

/-- Net electrical inflow on the full cells, including the gauge cell. -/
def netInflow (i : Row) : Row := ⟨i.at2 - i.at0, i.at0 - i.at1, i.at1 - i.at2⟩

/-- The incident y velocities agree, so T takes the negative x-endpoint average. -/
def motion (u : Row) : Row :=
  ⟨-(u.at0 + u.at1) / 2, -(u.at1 + u.at2) / 2, -(u.at2 + u.at0) / 2⟩

/-- Transfer integrated x-face currents into native y forces. -/
def transfer (i : Row) : Row :=
  ⟨-(i.at2 + i.at0) / 2, -(i.at0 + i.at1) / 2, -(i.at1 + i.at2) / 2⟩

theorem transfer_adjoint (u i : Row) : dot u (transfer i) = dot (motion u) i := by
  simp only [dot, transfer, motion]
  grind

theorem inflow_adjoint (phi i : Row) : dot phi (netInflow i) = -dot (drop phi) i := by
  simp only [dot, netInflow, drop]
  grind

/-- Cell zero is the electric gauge. -/
def pinned (p : Rat × Rat) : Row := ⟨0, p.1, p.2⟩

def freeOutflow (i : Row) : Rat × Rat := (-(netInflow i).at1, -(netInflow i).at2)

def reducedLaplacian (w : Row) (p : Rat × Rat) : Rat × Rat :=
  freeOutflow (weighted w (drop (pinned p)))

private def determinant (w : Row) : Rat :=
  w.at0 * w.at1 + w.at0 * w.at2 + w.at1 * w.at2

private theorem determinant_ne_zero (w : Row) (hw : positiveWeights w) : determinant w ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := hw
  have h01 := Rat.mul_pos h0 h1
  have h02 := Rat.mul_pos h0 h2
  have h12 := Rat.mul_pos h1 h2
  exact Rat.ne_of_gt (by unfold determinant; grind)

/-- Exact inverse of the two free weighted Laplacian rows. -/
def solvePotential (w : Row) (rhs : Rat × Rat) : Rat × Rat :=
  (((w.at1 + w.at2) * rhs.1 + w.at1 * rhs.2) / determinant w,
   (w.at1 * rhs.1 + (w.at0 + w.at1) * rhs.2) / determinant w)

theorem solvePotential_leftInverse (w : Row) (hw : positiveWeights w) (p : Rat × Rat) :
    solvePotential w (reducedLaplacian w p) = p := by
  have hd := determinant_ne_zero w hw
  apply Prod.ext
  · simp only [solvePotential, reducedLaplacian, freeOutflow, netInflow, weighted, drop, pinned]
    have hn :
        (w.at1 + w.at2) * -(w.at0 * (0 - p.1) - w.at1 * (p.1 - p.2)) +
          w.at1 * -(w.at1 * (p.1 - p.2) - w.at2 * (p.2 - 0)) = p.1 * determinant w := by
      unfold determinant
      grind
    rw [hn, Rat.mul_div_cancel hd]
  · simp only [solvePotential, reducedLaplacian, freeOutflow, netInflow, weighted, drop, pinned]
    have hn :
        w.at1 * -(w.at0 * (0 - p.1) - w.at1 * (p.1 - p.2)) +
          (w.at0 + w.at1) * -(w.at1 * (p.1 - p.2) - w.at2 * (p.2 - 0)) =
          p.2 * determinant w := by
      unfold determinant
      grind
    rw [hn, Rat.mul_div_cancel hd]

theorem solvePotential_rightInverse (w : Row) (hw : positiveWeights w) (rhs : Rat × Rat) :
    reducedLaplacian w (solvePotential w rhs) = rhs := by
  have hc := Rat.mul_inv_cancel (determinant w) (determinant_ne_zero w hw)
  apply Prod.ext <;>
    simp only [reducedLaplacian, freeOutflow, netInflow, weighted, drop, pinned, solvePotential,
      Rat.div_def] <;>
    unfold determinant at hc ⊢ <;> grind

private theorem laplacian_energy (w : Row) (p : Rat × Rat) :
    p.1 * (reducedLaplacian w p).1 + p.2 * (reducedLaplacian w p).2 =
      dot (drop (pinned p)) (weighted w (drop (pinned p))) := by
  simp only [reducedLaplacian, freeOutflow, netInflow, weighted, drop, pinned, dot]
  grind

theorem inverse_quadratic_nonneg (w : Row) (hw : positiveWeights w) (rhs : Rat × Rat) :
    let p := solvePotential w rhs
    0 ≤ rhs.1 * p.1 + rhs.2 * p.2 := by
  let p := solvePotential w rhs
  change 0 ≤ rhs.1 * p.1 + rhs.2 * p.2
  have he := laplacian_energy w p
  rw [show reducedLaplacian w p = rhs from solvePotential_rightInverse w hw rhs] at he
  have henergy : 0 ≤ dot (drop (pinned p)) (weighted w (drop (pinned p))) := by
    obtain ⟨h0, h1, h2⟩ := hw
    have square_nonneg (x : Rat) : 0 ≤ x * x := by
      rcases Rat.nonneg_total x with hx | hx
      · exact Rat.mul_nonneg hx hx
      · have h := Rat.mul_nonneg hx hx
        grind
    let d := drop (pinned p)
    have e0 := Rat.mul_nonneg (Rat.le_of_lt h0) (square_nonneg d.at0)
    have e1 := Rat.mul_nonneg (Rat.le_of_lt h1) (square_nonneg d.at1)
    have e2 := Rat.mul_nonneg (Rat.le_of_lt h2) (square_nonneg d.at2)
    change 0 ≤ dot d (weighted w d)
    simp only [dot, weighted]
    grind
  grind

/-- For 0 ≤ α ≤ 1 the scaled inverse is one-sided on every reduced RHS. -/
theorem scaledInverse_oneSided (w : Row) (hw : positiveWeights w) (rhs : Rat × Rat)
    (alpha : Rat) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    let p := solvePotential w rhs
    let q := rhs.1 * p.1 + rhs.2 * p.2
    0 ≤ alpha * q ∧ alpha * q ≤ q := by
  have hq := inverse_quadratic_nonneg w hw rhs
  exact ⟨Rat.mul_nonneg h0 hq, by simpa using Rat.mul_le_mul_of_nonneg_right h1 hq⟩

/-- C = α A⁻¹, applied to the true motional right-hand side K u. -/
def approximatePotential (w u : Row) (alpha : Rat) : Row :=
  scale alpha (pinned (solvePotential w (freeOutflow (weighted w (motion u)))))

def voltage (u phi : Row) : Row :=
  ⟨(drop phi).at0 - (motion u).at0,
   (drop phi).at1 - (motion u).at1,
   (drop phi).at2 - (motion u).at2⟩

def current (w u phi : Row) : Row := weighted w (voltage u phi)

def heat (w u phi : Row) : Rat := dot (current w u phi) (voltage u phi)

def energy (w u phi : Row) : Rat := heat w u phi / 2

def voltageNormSq (w u : Row) : Rat := dot (motion u) (weighted w (motion u))

theorem face_energy_identity (w u phi : Row) :
    dot (drop phi) (current w u phi) - dot u (transfer (current w u phi)) = heat w u phi := by
  rw [transfer_adjoint]
  simp only [dot, heat, voltage]
  grind

private theorem motion_scale (a : Rat) (u : Row) : motion (scale a u) = scale a (motion u) := by
  apply Row.ext <;> simp only [motion, scale] <;> grind

theorem approximatePotential_on_gradient (w u : Row) (hw : positiveWeights w)
    (p : Rat × Rat) (hg : motion u = drop (pinned p)) (alpha : Rat) :
    approximatePotential w u alpha = scale alpha (pinned p) := by
  unfold approximatePotential
  rw [hg]
  change scale alpha (pinned (solvePotential w (reducedLaplacian w p))) = _
  rw [solvePotential_leftInverse w hw]

private theorem gradient_voltage (u : Row) (p : Rat × Rat)
    (hg : motion u = drop (pinned p)) (alpha : Rat) :
    voltage u (scale alpha (pinned p)) = scale (alpha - 1) (motion u) := by
  apply Row.ext <;> simp only [voltage, hg, drop, scale] <;> grind

theorem gradient_current (w u : Row) (hw : positiveWeights w) (p : Rat × Rat)
    (hg : motion u = drop (pinned p)) (alpha : Rat) :
    current w u (approximatePotential w u alpha) = scale (alpha - 1) (weighted w (motion u)) := by
  rw [approximatePotential_on_gradient w u hw p hg alpha, current, gradient_voltage u p hg alpha]
  apply Row.ext <;> simp only [weighted, scale] <;> grind

theorem gradient_work (w u : Row) (hw : positiveWeights w) (p : Rat × Rat)
    (hg : motion u = drop (pinned p)) (alpha : Rat) :
    dot u (transfer (current w u (approximatePotential w u alpha))) =
      (alpha - 1) * voltageNormSq w u := by
  rw [transfer_adjoint, gradient_current w u hw p hg alpha]
  simp only [dot, scale, voltageNormSq]
  grind

theorem gradient_heat (w u : Row) (hw : positiveWeights w) (p : Rat × Rat)
    (hg : motion u = drop (pinned p)) (alpha : Rat) :
    heat w u (approximatePotential w u alpha) = (alpha - 1) * (alpha - 1) * voltageNormSq w u := by
  rw [heat, gradient_current w u hw p hg alpha, approximatePotential_on_gradient w u hw p hg alpha,
    gradient_voltage u p hg alpha]
  simp only [dot, scale, voltageNormSq]
  grind

theorem gradient_leakage (w u : Row) (hw : positiveWeights w) (p : Rat × Rat)
    (hg : motion u = drop (pinned p)) (alpha : Rat) (ha : alpha ≠ 1) (hn : 0 < voltageNormSq w u) :
    netInflow (current w u (approximatePotential w u alpha)) ≠ ⟨0, 0, 0⟩ := by
  intro hz
  have hadj := inflow_adjoint (pinned p) (current w u (approximatePotential w u alpha))
  rw [hz, ← hg] at hadj
  have hzero : dot (pinned p) ⟨0, 0, 0⟩ = 0 := by simp [dot, Rat.add_zero]
  have hwork := gradient_work w u hw p hg alpha
  rw [transfer_adjoint] at hwork
  have hdelta : alpha - 1 ≠ 0 := by grind
  have hc : (alpha - 1) * voltageNormSq w u ≠ 0 := by
    simp [Rat.mul_eq_zero, hdelta, Rat.ne_of_gt hn]
  grind

/-- With the potential frozen, the energy's linear coefficient is minus transferred work. -/
theorem frozen_energy_expansion (w u phi : Row) (s : Rat) :
    energy w (scale (1 + s) u) phi = energy w u phi -
      s * dot u (transfer (current w u phi)) + s * s * voltageNormSq w u / 2 := by
  rw [transfer_adjoint]
  simp only [energy, heat, current, voltage, motion_scale, weighted, dot, voltageNormSq]
  simp only [scale]
  grind

/-- After substitution, the negative linear coefficient of energy along this
velocity mode gives different work, namely −(α−1)² times its voltage norm. -/
def substitutedWork (w u : Row) (alpha : Rat) : Rat :=
  -((alpha - 1) * (alpha - 1) * voltageNormSq w u)

theorem substituted_energy_expansion (w u : Row) (hw : positiveWeights w)
    (p : Rat × Rat) (hg : motion u = drop (pinned p)) (alpha s : Rat) :
    energy w (scale (1 + s) u) (approximatePotential w (scale (1 + s) u) alpha) =
      energy w u (approximatePotential w u alpha) - s * substitutedWork w u alpha +
        s * s * (alpha - 1) * (alpha - 1) * voltageNormSq w u / 2 := by
  let p' := ((1 + s) * p.1, (1 + s) * p.2)
  have hg' : motion (scale (1 + s) u) = drop (pinned p') := by
    rw [motion_scale, hg]
    apply Row.ext <;> simp only [p', scale, drop, pinned] <;> grind
  rw [energy, energy, gradient_heat w (scale (1 + s) u) hw p' hg', gradient_heat w u hw p hg]
  simp only [substitutedWork, voltageNormSq, motion_scale, dot, weighted]
  simp only [scale]
  grind

theorem gradient_work_disagreement (w u : Row) (hw : positiveWeights w) (p : Rat × Rat)
    (hg : motion u = drop (pinned p)) (alpha : Rat) (h0 : alpha ≠ 0) (h1 : alpha ≠ 1)
    (hn : 0 < voltageNormSq w u) :
    dot u (transfer (current w u (approximatePotential w u alpha))) ≠ substitutedWork w u alpha := by
  rw [gradient_work w u hw p hg, substitutedWork]
  have hdelta : alpha - 1 ≠ 0 := by grind
  have hc : alpha * ((alpha - 1) * voltageNormSq w u) ≠ 0 := by
    simp [Rat.mul_eq_zero, h0, hdelta, Rat.ne_of_gt hn]
  grind

theorem passive_spurious_heat (w u : Row) (hw : positiveWeights w) (p : Rat × Rat)
    (hg : motion u = drop (pinned p)) (alpha : Rat) (ha : alpha < 1) (hn : 0 < voltageNormSq w u) :
    dot u (transfer (current w u (approximatePotential w u alpha))) < 0 ∧
      0 < heat w u (approximatePotential w u alpha) := by
  rw [gradient_work w u hw p hg, gradient_heat w u hw p hg]
  have hdelta : alpha - 1 < 0 := by grind
  have hsquare : 0 < (alpha - 1) * (alpha - 1) := by
    have hpos : 0 < -(alpha - 1) := by grind
    have hproduct := Rat.mul_pos hpos hpos
    grind
  exact ⟨(Rat.mul_neg_iff_of_pos_right hn).2 hdelta, Rat.mul_pos hsquare hn⟩

theorem overshoot_active (w u : Row) (hw : positiveWeights w) (p : Rat × Rat)
    (hg : motion u = drop (pinned p)) (alpha : Rat) (ha : 1 < alpha) (hn : 0 < voltageNormSq w u) :
    0 < dot u (transfer (current w u (approximatePotential w u alpha))) := by
  rw [gradient_work w u hw p hg]
  exact Rat.mul_pos ((Rat.lt_iff_sub_pos 1 alpha).1 ha) hn

def fixtureWeights : Row := ⟨1, 2, 4⟩
def fixtureVelocity : Row := ⟨-2, 1, 1⟩
def fixturePotential : Rat × Rat := (-1 / 2, 1 / 2)

theorem fixture_gradient : positiveWeights fixtureWeights ∧
    motion fixtureVelocity = drop (pinned fixturePotential) ∧
    voltageNormSq fixtureWeights fixtureVelocity = 13 / 4 := by
  unfold positiveWeights
  decide +kernel

theorem exact_inverse_fixture :
    current fixtureWeights fixtureVelocity (approximatePotential fixtureWeights fixtureVelocity 1) =
      ⟨0, 0, 0⟩ := by
  decide +kernel

theorem half_inverse_fixture :
    let phi := approximatePotential fixtureWeights fixtureVelocity (1 / 2)
    let i := current fixtureWeights fixtureVelocity phi
    netInflow i = ⟨-3 / 4, -5 / 4, 2⟩ ∧
      transfer i = ⟨5 / 8, -3 / 8, 0⟩ ∧
      dot fixtureVelocity (transfer i) = -13 / 8 ∧
      heat fixtureWeights fixtureVelocity phi = 13 / 16 ∧
      substitutedWork fixtureWeights fixtureVelocity (1 / 2) = -13 / 16 := by
  decide +kernel

theorem double_inverse_fixture :
    let phi := approximatePotential fixtureWeights fixtureVelocity 2
    let i := current fixtureWeights fixtureVelocity phi
    netInflow i = ⟨3 / 2, 5 / 2, -4⟩ ∧
      dot fixtureVelocity (transfer i) = 13 / 4 ∧
      heat fixtureWeights fixtureVelocity phi = 13 / 4 ∧
      substitutedWork fixtureWeights fixtureVelocity 2 = -13 / 4 := by
  decide +kernel

/-- One zero-start CG update for diag(1, 2) with a nonzero right-hand side. -/
def oneCgStep (b : Rat × Rat) : Rat × Rat :=
  let (x, y) := b
  let t := (x * x + y * y) / (x * x + 2 * y * y)
  (t * x, t * y)

theorem one_cg_step_nonadditive :
    oneCgStep (1, 1) = (2 / 3, 2 / 3) ∧
    oneCgStep (1, 0) = (1, 0) ∧ oneCgStep (0, 1) = (0, 1 / 2) ∧
    oneCgStep (1, 1) ≠
      ((oneCgStep (1, 0)).1 + (oneCgStep (0, 1)).1,
       (oneCgStep (1, 0)).2 + (oneCgStep (0, 1)).2) := by
  decide +kernel

end Max.ReducedDrag
