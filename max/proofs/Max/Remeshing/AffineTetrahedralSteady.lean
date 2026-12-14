import Max.Heat.SteadyHeat
import Max.Remeshing.AffineTetrahedralOverlap

/-!
# Exact port reduction for the tetrahedral current fixture

Each conductor tetrahedron carries one constant current mode from its `y = 0` contact
to its `z = 0` contact. The two oriented links per mode split its integrated resistance
and motional voltage equally around one free potential.
-/

namespace Max.AffineTetrahedralSteady

open CurrentCertificate MeasureTheory TetrahedronMoments

set_option autoImplicit false

abbrev Cell := Fin 2
abbrev Link := Fin 4

def drive : Cell → ℚ := ![19, 5]

def modeVoltage : Cell → ℚ := ![11, 1]

def branch : Link → Cell := ![0, 0, 1, 1]

def yLink : Cell → Link := ![0, 2]

def zLink : Cell → Link := ![1, 3]

def tail : Link → Node 2 4 := ![.electrode 0, .cell 0, .electrode 2, .cell 1]

def head : Link → Node 2 4 := ![.cell 0, .electrode 1, .cell 1, .electrode 3]

private theorem y_endpoints : ∀ i : Cell, tail (yLink i) = .electrode (yLink i) ∧
    head (yLink i) = .cell i := by decide +kernel

private theorem z_endpoints : ∀ i : Cell, tail (zLink i) = .cell i ∧
    head (zLink i) = .electrode (zLink i) := by decide +kernel

private theorem y_branch : ∀ i : Cell, branch (yLink i) = i := by decide +kernel
private theorem z_branch : ∀ i : Cell, branch (zLink i) = i := by decide +kernel

private theorem link_partition : ∀ e : Link, e = yLink (branch e) ∨ e = zLink (branch e) := by
  decide +kernel

def halfConductance : ℚ := 9 / 2

def circuit (s : ℚ) : Circuit 2 4 4 where
  tail := tail
  head := head
  conductance := fun _ => halfConductance
  conductance_pos := by intro; decide +kernel
  electrodePotential := fun e => if yLink (branch e) = e then s * drive (branch e) else 0
  motionalVoltage := fun e => modeVoltage (branch e) / 2
  portInflow := fun _ => 0

theorem link_orientation (s : ℚ) (i : Cell) :
    (circuit s).tail (yLink i) = .electrode (yLink i) ∧ (circuit s).head (yLink i) = .cell i ∧
    (circuit s).tail (zLink i) = .cell i ∧ (circuit s).head (zLink i) = .electrode (zLink i) :=
  ⟨(y_endpoints i).1, (y_endpoints i).2, (z_endpoints i).1, (z_endpoints i).2⟩

theorem electrode_voltages (s : ℚ) (i : Cell) :
    (circuit s).electrodePotential (yLink i) = s * drive i ∧
    (circuit s).electrodePotential (zLink i) = 0 := by
  have hd : ∀ i : Cell, yLink i ≠ zLink i := by decide +kernel
  simp [circuit, y_branch, z_branch, hd]

theorem circuit_ports (s : ℚ) (i : Cell) : (circuit s).portInflow i = 0 := rfl

def steadyPotential (s : ℚ) (i : Cell) : ℚ := s * drive i / 2

def branchCurrent (s : ℚ) (i : Cell) : ℚ := (9 / 4) * (s * drive i + modeVoltage i)

theorem replay_yLink (s : ℚ) (i : Cell) :
    (circuit s).replay (steadyPotential s) (yLink i) = branchCurrent s i := by
  obtain ⟨ht, hh, _, _⟩ := link_orientation s i
  unfold Circuit.replay Circuit.gradient Circuit.offset
  rw [ht, hh]
  change halfConductance * ((0 - steadyPotential s i) + (modeVoltage (branch (yLink i)) / 2 +
    ((circuit s).electrodePotential (yLink i) - 0))) = _
  rw [y_branch, (electrode_voltages s i).1]
  unfold halfConductance steadyPotential branchCurrent
  ring

theorem replay_zLink (s : ℚ) (i : Cell) :
    (circuit s).replay (steadyPotential s) (zLink i) = branchCurrent s i := by
  obtain ⟨_, _, ht, hh⟩ := link_orientation s i
  unfold Circuit.replay Circuit.gradient Circuit.offset
  rw [ht, hh]
  change halfConductance * ((steadyPotential s i - 0) + (modeVoltage (branch (zLink i)) / 2 +
    (0 - (circuit s).electrodePotential (zLink i)))) = _
  rw [z_branch, (electrode_voltages s i).2]
  unfold halfConductance steadyPotential branchCurrent
  ring

theorem replay_eq_current (s : ℚ) (e : Link) :
    (circuit s).replay (steadyPotential s) e = branchCurrent s (branch e) := by
  rcases link_partition e with hy | hz
  · exact (congrArg ((circuit s).replay (steadyPotential s)) hy).trans (replay_yLink s (branch e))
  · exact (congrArg ((circuit s).replay (steadyPotential s)) hz).trans (replay_zLink s (branch e))

private theorem incidence_eq (s : ℚ) (i : Cell) (e : Link) :
    (circuit s).incidence i e = (if zLink i = e then 1 else 0) - (if yLink i = e then 1 else 0) := by
  have h : ∀ (i : Cell) (e : Link), (circuit 0).incidence i e =
      (if zLink i = e then 1 else 0) - (if yLink i = e then 1 else 0) := by decide +kernel
  exact h i e

/-- The free row balances exactly the two represented boundary fluxes of this branch. -/
theorem outflow_eq_links (s : ℚ) (f : Link → ℚ) (i : Cell) :
    (circuit s).outflow f i = f (zLink i) - f (yLink i) := by
  rw [Circuit.outflow, finiteSum, List.sum_ofFn]
  simp only [incidence_eq, Finset.sum_sub_distrib, sub_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem steady (s : ℚ) : (circuit s).Steady (steadyPotential s) := by
  intro i
  rw [outflow_eq_links, replay_yLink, replay_zLink, sub_self, circuit_ports]

private theorem sum_links (f : Link → ℚ) :
    finiteSum f = finiteSum (fun i => f (yLink i) + f (zLink i)) := by
  simp [finiteSum, yLink, zLink]
  ring

/-- Heat of the two normalized volume-current modes under unit conductivity. -/
def volumeHeat (s : ℚ) : ℚ := finiteSum fun i => (4 / 9) * (branchCurrent s i) ^ 2

theorem steady_heat (s : ℚ) :
    (circuit s).heat ((circuit s).replay (steadyPotential s)) = volumeHeat s := by
  rw [Circuit.heat, sum_links, volumeHeat]
  apply congrArg finiteSum
  funext i
  simp only [Circuit.faceHeat, replay_yLink, replay_zLink]
  change branchCurrent s i ^ 2 / (9 / 2) + branchCurrent s i ^ 2 / (9 / 2) = _
  ring

theorem steadyHeat (s H : ℚ) : (circuit s).IsSteadyHeat H ↔ H = volumeHeat s := by
  have h : (circuit s).IsSteadyHeat (volumeHeat s) := ⟨_, steady s, steady_heat s⟩
  exact ⟨fun hH => (circuit s).isSteadyHeat_unique hH h, fun eq => eq.symm ▸ h⟩

def voltageWork (s : ℚ) : ℚ :=
  finiteSum fun e => (circuit s).motionalVoltage e * (circuit s).replay (steadyPotential s) e

def fluidWork (s : ℚ) : ℚ := -voltageWork s

theorem voltage_work_eq_branches (s : ℚ) :
    voltageWork s = finiteSum (fun i => branchCurrent s i * modeVoltage i) := by
  rw [voltageWork, sum_links]
  apply congrArg finiteSum
  funext i
  rw [replay_yLink, replay_zLink]
  change modeVoltage (branch (yLink i)) / 2 * branchCurrent s i +
    modeVoltage (branch (zLink i)) / 2 * branchCurrent s i = _
  rw [y_branch, z_branch]
  ring

theorem signed_replays :
    (circuit 1).IsSteadyHeat 2106 ∧ fluidWork 1 = -756 ∧
    (circuit (-1)).IsSteadyHeat 180 ∧ fluidWork (-1) = 207 := by
  exact ⟨(steadyHeat 1 _).mpr (by decide +kernel), by decide +kernel,
    (steadyHeat (-1) _).mpr (by decide +kernel), by decide +kernel⟩

/-! ## Physical facet fluxes -/

open AffineTetrahedralOverlap

abbrev Vec (R : Type) := Fin 3 → R
abbrev Facet := Fin 4

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

def dot {R : Type} [Semiring R] (a b : Vec R) : R := ∑ k, a k * b k

def cross {R : Type} [Ring R] (a b : Vec R) : Vec R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The corners of a facet in the tetrahedron's vertex order. -/
def facetCorner (t : Tet) (f : Facet) (k : Fin 3) : VecQ := t.vertex (f.succAbove k)

/-- The outward unit normal multiplied by triangle area, in square metres. -/
def outwardAreaVector (t : Tet) (f : Facet) : VecQ :=
  let a := facetCorner t f 0
  let n := cross (facetCorner t f 1 - a) (facetCorner t f 2 - a)
  let orientation : ℚ := if dot n (t.vertex f - a) < 0 then 1 else -1
  (orientation / 2) • n

theorem contact_area_vectors : ∀ (i : Cell) (k : Fin 3),
    outwardAreaVector (Fixture.conductor i) 2 k = (![0, -9, 0] : VecQ) k ∧
    outwardAreaVector (Fixture.conductor i) 3 k = (![0, 0, -9] : VecQ) k := by
  decide +kernel

/-- Facets 2 and 3 are the two exterior contacts. -/
theorem contact_facet_coordinates : ∀ (i : Cell) (k : Fin 3),
    facetCorner (Fixture.conductor i) 2 k 1 = 0 ∧
    facetCorner (Fixture.conductor i) 3 k 2 = 0 := by decide +kernel

/-- Facets 0 and 1 of the respective conductor cells have the same three corners. -/
theorem shared_conductor_corners : ∀ (k a : Fin 3),
    facetCorner (Fixture.conductor 0) 0 k a =
      facetCorner (Fixture.conductor 1) 1 k a := by decide +kernel

/-- The two remaining conductor facets lie on the exterior planes. -/
theorem other_exterior_facet_coordinates : ∀ k : Fin 3,
    facetCorner (Fixture.conductor 0) 1 k 0 = 0 ∧
    (∑ a, facetCorner (Fixture.conductor 1) 0 k a) = 6 := by decide +kernel

/-- The current density is in amperes per square metre for a branch current of one ampere. -/
def unitCurrent : VecQ := ![0, 1 / 9, -(1 / 9)]

def currentDensity (I : ℚ) : VecQ := I • unitCurrent

/-- The integrated outward flux of the constant volume current through a whole facet. -/
def facetFlux (I : ℚ) (i : Cell) (f : Facet) : ℚ :=
  dot (currentDensity I) (outwardAreaVector (Fixture.conductor i) f)

theorem facet_flux (I : ℚ) (i : Cell) (f : Facet) :
    facetFlux I i f = if f = 2 then -I else if f = 3 then I else 0 := by
  have coefficient : ∀ (i : Cell) (f : Facet),
      dot unitCurrent (outwardAreaVector (Fixture.conductor i) f) =
        if f = 2 then -1 else if f = 3 then 1 else 0 := by decide +kernel
  calc
    _ = I * dot unitCurrent (outwardAreaVector (Fixture.conductor i) f) := by
      simp [facetFlux, currentDensity, dot, Finset.mul_sum, smul_eq_mul, mul_assoc]
    _ = _ := by rw [coefficient]; split <;> simp_all

/-- The two signed port fluxes are the actual exterior fluxes of the volume mode. -/
theorem contact_flux_replay (s : ℚ) (i : Cell) :
    facetFlux (branchCurrent s i) i 2 = -(circuit s).replay (steadyPotential s) (yLink i) ∧
    facetFlux (branchCurrent s i) i 3 = (circuit s).replay (steadyPotential s) (zLink i) := by
  simp [facet_flux, replay_yLink, replay_zLink]

theorem shared_conductor_flux (I₀ I₁ : ℚ) :
    facetFlux I₀ 0 0 = 0 ∧ facetFlux I₁ 1 1 = 0 := by simp [facet_flux]

/-- The circuit outflow sums the physical exterior and shared-facet fluxes in every cell. -/
theorem outflow_eq_facet_flux (s : ℚ) (i : Cell) :
    (circuit s).outflow ((circuit s).replay (steadyPotential s)) i =
      ∑ f : Facet, facetFlux (branchCurrent s i) i f := by
  rw [outflow_eq_links, replay_yLink, replay_zLink]
  simp [Fin.sum_univ_four, facet_flux]

theorem cell_flux_balance (I : ℚ) (i : Cell) : (∑ f : Facet, facetFlux I i f) = 0 := by
  simp [Fin.sum_univ_four, facet_flux]

/-- The two field tetrahedra share the facet with corners B, N and D. -/
theorem shared_field_corners :
    (∀ a : Fin 3, facetCorner (Fixture.field 0) 0 0 a = facetCorner (Fixture.field 1) 2 1 a) ∧
    (∀ a : Fin 3, facetCorner (Fixture.field 0) 0 1 a = facetCorner (Fixture.field 1) 2 0 a) ∧
    (∀ a : Fin 3, facetCorner (Fixture.field 0) 0 2 a = facetCorner (Fixture.field 1) 2 2 a) := by
  decide +kernel

theorem shared_field_area_vector : ∀ k : Fin 3,
    outwardAreaVector (Fixture.field 0) 0 k = (![9, 18, 9] : VecQ) k ∧
    outwardAreaVector (Fixture.field 1) 2 k = (![-9, -18, -9] : VecQ) k := by decide +kernel

theorem conductor_volume : ∀ i : Cell, volumeQ (Fixture.conductor i) = 18 := by decide +kernel

noncomputable section

def unitCurrentR (k : Fin 3) : ℝ := (unitCurrent k : ℝ)

def currentDensityR (I : ℚ) (k : Fin 3) : ℝ := (currentDensity I k : ℝ)

private theorem currentDensityR_eq_smul (I : ℚ) :
    currentDensityR I = (I : ℝ) • unitCurrentR := by
  funext k
  simp [currentDensityR, currentDensity, unitCurrentR, smul_eq_mul]

/-- With conductivity one, the local Joule density is the squared Euclidean current. -/
def jouleDensity (I : ℚ) : ℝ := dot (currentDensityR I) (currentDensityR I)

theorem cell_volume_heat (I : ℚ) (i : Cell) :
    (∫ _ in carrier (Fixture.conductor i), jouleDensity I) = (4 / 9 : ℝ) * (I : ℝ) ^ 2 := by
  rw [setIntegral_const, smul_eq_mul, realVolume, conductor_volume]
  norm_num [jouleDensity, currentDensityR_eq_smul, unitCurrentR, unitCurrent, dot,
    Fin.sum_univ_three, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
  ring

/-- The normalized resistance of each physical mode is that of its two series links. -/
theorem cell_resistance (i : Cell) :
    (∫ _ in carrier (Fixture.conductor i), jouleDensity 1) =
      ((1 / halfConductance + 1 / halfConductance : ℚ) : ℝ) := by
  rw [cell_volume_heat]
  norm_num [halfConductance]

def physicalOhmicHeat (s : ℚ) : ℝ :=
  ∑ i : Cell, ∫ _ in carrier (Fixture.conductor i), jouleDensity (branchCurrent s i)

theorem physical_ohmic_heat (s : ℚ) : physicalOhmicHeat s = (volumeHeat s : ℝ) := by
  rw [physicalOhmicHeat, volumeHeat, finiteSum, List.sum_ofFn, Rat.cast_sum]
  simp only [cell_volume_heat, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]

def level : Cell → ℚ := ![1, 3]

def magnetic : Vec ℝ := ![0, 1, -2]

def fieldValue (j : Cell) (p : Point) : Vec ℝ :=
  (6 : ℝ) • cross magnetic (coord p) + (6 * (level j : ℝ)) • ![1, 2, 1]

theorem field_perpendicular (j : Cell) (p : Point) : dot (fieldValue j p) magnetic = 0 := by
  simp [fieldValue, magnetic, dot, cross, Fin.sum_univ_three,
    smul_eq_mul]
  ring

/-- The magnetic induction is uniform and the motional field is generated by this velocity. -/
def velocity (j : Cell) (p : Point) : Vec ℝ := (1 / 5 : ℝ) • cross magnetic (fieldValue j p)

theorem velocity_cross_magnetic (j : Cell) (p : Point) :
    cross (velocity j p) magnetic = fieldValue j p := by
  funext k
  fin_cases k <;>
    simp [velocity, fieldValue, magnetic, cross, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem field_jump (p : Point) :
    fieldValue 1 p - fieldValue 0 p =
      (4 / 3 : ℝ) • (fun k => (outwardAreaVector (Fixture.field 0) 0 k : ℝ)) := by
  funext k
  rw [Pi.sub_apply, Pi.smul_apply, (shared_field_area_vector k).1]
  fin_cases k <;>
    norm_num [fieldValue, level, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]

/-- The field jump has no tangential component along the common field facet. -/
theorem shared_field_tangential_trace (p : Point) (tangent : Vec ℝ)
    (h : dot tangent (fun k => (outwardAreaVector (Fixture.field 0) 0 k : ℝ)) = 0) :
    dot tangent (fieldValue 0 p) = dot tangent (fieldValue 1 p) := by
  have split (a b : Vec ℝ) : dot tangent (a - b) = dot tangent a - dot tangent b := by
    simp [dot, Finset.sum_sub_distrib, mul_sub]
  have scale (r : ℝ) (a : Vec ℝ) : dot tangent (r • a) = r * dot tangent a := by
    simp [dot, Finset.mul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hh := congrArg (dot tangent) (field_jump p)
  rw [split, scale, h, mul_zero] at hh
  exact (sub_eq_zero.mp hh).symm

/-- The mechanical power from the Lorentz force has the opposite sign to motional work. -/
theorem lorentz_power (j : Cell) (p : Point) (J : Vec ℝ) :
    dot (velocity j p) (cross J magnetic) = -dot J (fieldValue j p) := by
  calc
    _ = -dot J (cross (velocity j p) magnetic) := by
      simp [dot, cross, Fin.sum_univ_three]
      ring
    _ = _ := by rw [velocity_cross_magnetic]

def modeField (j : Cell) (p : Point) : ℝ := dot unitCurrentR (fieldValue j p)

theorem modeField_eq (j : Cell) (p : Point) :
    modeField j p = (2 / 3 : ℝ) * ((level j : ℝ) - coord p 0) := by
  norm_num [modeField, fieldValue, unitCurrentR, unitCurrent, magnetic, dot, cross,
    Fin.sum_univ_three, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
  ring

theorem modeField_continuous (j : Cell) : Continuous (modeField j) := by
  rw [show modeField j = fun p => (2 / 3 : ℝ) * ((level j : ℝ) - p.1) from funext (modeField_eq j)]
  fun_prop

theorem modal_lorentz_power (j : Cell) (p : Point) (I : ℚ) :
    dot (velocity j p) (cross (currentDensityR I) magnetic) = -(I : ℝ) * modeField j p := by
  rw [lorentz_power, currentDensityR_eq_smul]
  simp [modeField, dot, Finset.mul_sum, smul_eq_mul, ← mul_assoc]

/-! ## Work on the physical intersections -/

def overlapModeVoltage (i j : Cell) : ℝ :=
  ∫ p in carrier (Fixture.conductor i) ∩ carrier (Fixture.field j), modeField j p

/-- The child integral of the motional field paired with a unit branch mode. -/
def childModeVoltage (j : Cell) (k : Fin 5) : ℚ :=
  (2 / 3) * ((level j - centroidQ (Fixture.child k) 0) * volumeQ (Fixture.child k))

theorem child_mode_voltage (j : Cell) (k : Fin 5) :
    (∫ p in carrier (Fixture.child k), modeField j p) = (childModeVoltage j k : ℝ) := by
  have xCont : Continuous (fun p : Point => coord p 0) := continuous_fst
  have ix : IntegrableOn (fun p : Point => coord p 0) (carrier (Fixture.child k)) :=
    xCont.continuousOn.integrableOn_compact (compact_carrier _)
  have ic : IntegrableOn (fun _ : Point => (level j : ℝ)) (carrier (Fixture.child k)) :=
    continuous_const.continuousOn.integrableOn_compact (compact_carrier _)
  simp_rw [modeField_eq]
  rw [integral_const_mul, integral_sub ic ix, setIntegral_const, firstMoment, smul_eq_mul, realVolume]
  push_cast [childModeVoltage]
  ring

/-- The voltages in the circuit come from the actual intersections of the two meshes. -/
theorem motional_voltage_from_overlap (i : Cell) :
    (∑ j : Cell, overlapModeVoltage i j) = (modeVoltage i : ℝ) := by
  have evaluate : ∀ i : Cell,
      (∑ j : Cell, ∑ k ∈ Finset.univ.filter (fun k => Fixture.row k = i ∧ Fixture.col k = j),
        childModeVoltage j k) = modeVoltage i := by decide +kernel
  simp_rw [overlapModeVoltage, Fixture.overlapIntegral i _ _ (modeField_continuous _), child_mode_voltage]
  exact_mod_cast evaluate i

/-- The work integral pairs the velocity on its field mesh with the current on its conductor mesh. -/
def physicalFluidWork (s : ℚ) : ℝ :=
  ∑ i : Cell, ∑ j : Cell, ∫ p in carrier (Fixture.conductor i) ∩ carrier (Fixture.field j),
    dot (velocity j p) (cross (currentDensityR (branchCurrent s i)) magnetic)

theorem physical_fluid_work (s : ℚ) : physicalFluidWork s = (fluidWork s : ℝ) := by
  simp_rw [physicalFluidWork, modal_lorentz_power, integral_const_mul]
  change (∑ i : Cell, ∑ j : Cell, -(branchCurrent s i : ℝ) * overlapModeVoltage i j) = _
  simp_rw [← Finset.mul_sum, motional_voltage_from_overlap]
  rw [fluidWork, voltage_work_eq_branches, finiteSum, List.sum_ofFn, Rat.cast_neg, Rat.cast_sum,
    ← Finset.sum_neg_distrib]
  simp only [Rat.cast_mul, neg_mul]

/-- Both reported powers are evaluated on the same physical modes and exact steady circuit. -/
theorem signed_physical_powers :
    physicalFluidWork 1 = -756 ∧ physicalOhmicHeat 1 = 2106 ∧
    physicalFluidWork (-1) = 207 ∧ physicalOhmicHeat (-1) = 180 := by
  rw [physical_fluid_work, physical_ohmic_heat, physical_fluid_work, physical_ohmic_heat,
    signed_replays.2.1, signed_replays.2.2.2, ((steadyHeat 1 _).mp signed_replays.1).symm,
    ((steadyHeat (-1) _).mp signed_replays.2.2.1).symm]
  norm_num

/-! ## Integrals of the piecewise fields -/

open Set

def conductorDomain : Set Point := ⋃ i : Cell, carrier (Fixture.conductor i)

private def meshValue {E : Type} [Zero E] (mesh : Cell → Tet)
    (localValue : Cell → Point → E) (p : Point) : E := by
  classical
  exact if p ∈ carrier (mesh 0) then localValue 0 p else
    if p ∈ carrier (mesh 1) then localValue 1 p else 0

private theorem mesh_value_on_cell {E : Type} [Zero E] (mesh : Cell → Tet)
    (disjoint : AEDisjoint volume (carrier (mesh 0)) (carrier (mesh 1)))
    (localValue : Cell → Point → E) (i : Cell) :
    ∀ᵐ p ∂volume, p ∈ carrier (mesh i) → meshValue mesh localValue p = localValue i p := by
  fin_cases i
  · exact Filter.Eventually.of_forall fun p hp => by
      change p ∈ carrier (mesh 0) at hp
      change meshValue mesh localValue p = localValue 0 p
      simp [meshValue, hp]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp disjoint.eq] with p h hp
    exact if_neg (fun h₀ => h ⟨h₀, hp⟩) |>.trans (if_pos hp)

/-- Extend the two constant conductor modes by zero outside their cells. -/
def volumeCurrent (s : ℚ) : Point → Vec ℝ :=
  meshValue Fixture.conductor (fun i _ => currentDensityR (branchCurrent s i))

/-- Extend the field-mesh velocity by zero outside its cells. -/
def volumeVelocity : Point → Vec ℝ := meshValue Fixture.field velocity

theorem volume_current_ae (s : ℚ) (i : Cell) :
    volumeCurrent s =ᵐ[volume.restrict (carrier (Fixture.conductor i))]
      fun _ => currentDensityR (branchCurrent s i) :=
  (ae_restrict_iff' (compact_carrier _).measurableSet).mpr
    (mesh_value_on_cell _ (Fixture.conductorDisjoint (by decide)) _ i)

theorem volume_velocity_ae (j : Cell) :
    volumeVelocity =ᵐ[volume.restrict (carrier (Fixture.field j))] velocity j :=
  (ae_restrict_iff' (compact_carrier _).measurableSet).mpr
    (mesh_value_on_cell _ (Fixture.fieldDisjoint (by decide)) _ j)

private theorem union_two_regions (region : Cell → Set Point) :
    (⋃ i, region i) = region 0 ∪ region 1 := by
  ext p
  rw [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private theorem integral_two_regions (region : Cell → Set Point)
    (meas : MeasurableSet (region 1)) (disj : AEDisjoint volume (region 0) (region 1))
    (f : Point → ℝ) (h : ∀ i, IntegrableOn f (region i)) :
    (∫ p in ⋃ i, region i, f p) = ∑ i, ∫ p in region i, f p := by
  rw [union_two_regions, Fin.sum_univ_two,
    setIntegral_union₀ disj meas.nullMeasurableSet (h 0) (h 1)]

/-- The steady circuit heat is the Lebesgue integral of the physical Joule density. -/
theorem volume_current_heat (s : ℚ) :
    (∫ p in conductorDomain, dot (volumeCurrent s p) (volumeCurrent s p)) =
      ((circuit s).heat ((circuit s).replay (steadyPotential s)) : ℝ) := by
  have h (i : Cell) :
      (fun p => dot (volumeCurrent s p) (volumeCurrent s p)) =ᵐ[volume.restrict (carrier (Fixture.conductor i))]
        fun _ => jouleDensity (branchCurrent s i) :=
    (volume_current_ae s i).mono fun p eq => by
      change dot (volumeCurrent s p) (volumeCurrent s p) = jouleDensity (branchCurrent s i)
      simp only [jouleDensity, eq]
  have hi (i : Cell) :
      IntegrableOn (fun p => dot (volumeCurrent s p) (volumeCurrent s p))
        (carrier (Fixture.conductor i)) :=
    (continuous_const.continuousOn.integrableOn_compact (compact_carrier _)).congr (h i).symm
  rw [steady_heat, ← physical_ohmic_heat, physicalOhmicHeat, conductorDomain,
    integral_two_regions _ (compact_carrier _).measurableSet (Fixture.conductorDisjoint (by decide)) _ hi]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (h i)

/-- Ohm's law projected onto the unit-current mode, with its oriented electrode drop. -/
theorem projected_branch_law (s : ℚ) (i : Cell) :
    (∫ p in carrier (Fixture.conductor i), dot (volumeCurrent s p) unitCurrentR) =
      ((circuit s).electrodePotential (yLink i) : ℝ) -
      ((circuit s).electrodePotential (zLink i) : ℝ) + ∑ j, overlapModeVoltage i j := by
  calc
    _ = ∫ _ in carrier (Fixture.conductor i), dot (currentDensityR (branchCurrent s i)) unitCurrentR :=
      integral_congr_ae ((volume_current_ae s i).mono fun _ h => congrArg (fun J => dot J unitCurrentR) h)
    _ = (4 / 9 : ℝ) * (branchCurrent s i : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, realVolume, conductor_volume]
      norm_num [currentDensityR_eq_smul, unitCurrentR, unitCurrent, dot, Fin.sum_univ_three,
        Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [(electrode_voltages s i).1, (electrode_voltages s i).2, motional_voltage_from_overlap]
      push_cast [branchCurrent]
      ring

private theorem conductor_intersection_cover (i : Cell) :
    carrier (Fixture.conductor i) =ᵐ[volume] ⋃ j : Cell,
      carrier (Fixture.conductor i) ∩ carrier (Fixture.field j) := by
  filter_upwards [Fixture.domainsAgree] with p hp
  change (p ∈ carrier (Fixture.conductor i)) =
    (p ∈ ⋃ j : Cell, carrier (Fixture.conductor i) ∩ carrier (Fixture.field j))
  rw [mem_iUnion]
  apply propext
  constructor
  · intro hc
    have hu : p ∈ ⋃ j : Cell, carrier (Fixture.field j) :=
      (Iff.of_eq hp).mp (mem_iUnion.mpr ⟨i, hc⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    exact ⟨j, hc, hj⟩
  · rintro ⟨_, hc, _⟩
    exact hc

/-- The signed circuit work comes from integrating the physical Lorentz power density. -/
theorem volume_lorentz_work (s : ℚ) :
    (∫ p in conductorDomain, dot (volumeVelocity p) (cross (volumeCurrent s p) magnetic)) =
      (fluidWork s : ℝ) := by
  let region := fun i j => carrier (Fixture.conductor i) ∩ carrier (Fixture.field j)
  let f := fun p => dot (volumeVelocity p) (cross (volumeCurrent s p) magnetic)
  let localPower := fun i j p =>
    dot (velocity j p) (cross (currentDensityR (branchCurrent s i)) magnetic)
  have compact (i j : Cell) : IsCompact (region i j) :=
    (compact_carrier _).inter (compact_carrier _)
  have h (i j : Cell) : f =ᵐ[volume.restrict (region i j)] localPower i j := by
    have hc := (ae_restrict_iff' (compact_carrier _).measurableSet).mp (volume_current_ae s i)
    have hv := (ae_restrict_iff' (compact_carrier _).measurableSet).mp (volume_velocity_ae j)
    apply (ae_restrict_iff' (compact i j).measurableSet).mpr
    filter_upwards [hc, hv] with p hcp hvp hp
    change dot (volumeVelocity p) (cross (volumeCurrent s p) magnetic) =
      dot (velocity j p) (cross (currentDensityR (branchCurrent s i)) magnetic)
    rw [hcp hp.1, hvp hp.2]
  have hi (i j : Cell) : IntegrableOn f (region i j) := by
    have hContinuous : Continuous (localPower i j) := by
      change Continuous (fun p => dot (velocity j p) (cross (currentDensityR (branchCurrent s i)) magnetic))
      simp_rw [modal_lorentz_power]
      exact continuous_const.mul (modeField_continuous j)
    exact (hContinuous.continuousOn.integrableOn_compact (compact i j)).congr (h i j).symm
  have hiConductor (i : Cell) : IntegrableOn f (carrier (Fixture.conductor i)) := by
    rw [integrableOn_congr_set_ae (conductor_intersection_cover i)]
    change IntegrableOn f (⋃ j, region i j)
    rw [union_two_regions]
    exact (hi i 0).union (hi i 1)
  rw [← physical_fluid_work, physicalFluidWork, conductorDomain,
    integral_two_regions _ (compact_carrier _).measurableSet
      (Fixture.conductorDisjoint (by decide)) f hiConductor]
  apply Finset.sum_congr rfl
  intro i _
  rw [setIntegral_congr_set (conductor_intersection_cover i)]
  change (∫ p in ⋃ j : Cell, region i j, f p) = ∑ j, ∫ p in region i j, localPower i j p
  have hDisj : AEDisjoint volume (region i 0) (region i 1) :=
    (Fixture.fieldDisjoint (by decide : (0 : Cell) ≠ 1)).mono inter_subset_right inter_subset_right
  rw [integral_two_regions _ (compact i 1).measurableSet hDisj _ (hi i)]
  exact Finset.sum_congr rfl fun j _ => integral_congr_ae (h i j)

end
end Max.AffineTetrahedralSteady
