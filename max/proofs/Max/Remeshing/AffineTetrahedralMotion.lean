import Max.Remeshing.AffineTetrahedralOverlap

/-! Orientation of a labelled tetrahedron under affine vertex motion. -/

namespace Max.AffineTetrahedralMotion

set_option autoImplicit false

abbrev Point := Fin 3 → ℝ
abbrev Vertices := Fin 4 → Point

noncomputable section

/-- Each index follows the same material vertex throughout the step. -/
def interpolate (p q : Vertices) (t : ℝ) : Vertices :=
  fun i k => (1 - t) * p i k + t * q i k

def edge (v : Vertices) (i : Fin 3) : Point := v i.succ - v 0

def determinant (a b c : Point) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

def signedDet (v : Vertices) : ℝ := determinant (edge v 0) (edge v 1) (edge v 2)

/-- Evaluate the three edges at independently chosen times. -/
def mixedDet (p q : Vertices) (x y z : ℝ) : ℝ :=
  determinant (edge (interpolate p q x) 0) (edge (interpolate p q y) 1)
    (edge (interpolate p q z) 2)

theorem mixedDet_diagonal (p q : Vertices) (t : ℝ) :
    mixedDet p q t t t = signedDet (interpolate p q t) := rfl

theorem signedDet_cast (v : AffineTetrahedralOverlap.Vertices) :
    signedDet (fun i k => (v i k : ℝ)) = (AffineTetrahedralOverlap.signedDetQ v : ℝ) := by
  change _ = ((∑ k : Fin 3, _ * _ : ℚ) : ℝ)
  rw [Fin.sum_univ_three]
  simp only [signedDet, determinant, edge, Pi.sub_apply]
  norm_cast

def gridPoint (n j : ℕ) : ℝ := (j : ℝ) / (n : ℝ)

def gridEndpoint (n j : ℕ) (upper : Bool) : ℝ :=
  gridPoint n (if upper then j + 1 else j)

theorem gridPoint_mem_unit {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    gridPoint n j ∈ Set.Icc (0 : ℝ) 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨by dsimp [gridPoint]; positivity, (div_le_iff₀ hnR).mpr ?_⟩
  simpa only [one_mul] using (Nat.cast_le (α := ℝ)).mpr hj

/-- All eight corner determinants of each time cell have the prescribed strict sign. -/
def GridCertified (sign : ℝ) (p q : Vertices) (n : ℕ) : Prop :=
  0 < n ∧ ∀ j : ℕ, j < n → ∀ x y z : Bool,
    0 < sign * mixedDet p q (gridEndpoint n j x) (gridEndpoint n j y) (gridEndpoint n j z)

def PreservesOrientation (sign : ℝ) (p q : Vertices) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < sign * signedDet (interpolate p q t)

theorem not_preservesOrientation_of_nonpos {sign t : ℝ} {p q : Vertices}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hd : sign * signedDet (interpolate p q t) ≤ 0) :
    ¬ PreservesOrientation sign p q := fun h => (h t ht).not_ge hd

private theorem edge_interpolate (p q : Vertices) (t : ℝ) (i k : Fin 3) :
    edge (interpolate p q t) i k = (1 - t) * edge p i k + t * edge q i k := by
  simp [edge, interpolate]
  ring

private def IsAffine (f : ℝ → ℝ) : Prop := ∀ t, f t = f 0 + t * (f 1 - f 0)

private theorem mixedDet_affine (sign : ℝ) (p q : Vertices) :
    (∀ y z, IsAffine (fun x => sign * mixedDet p q x y z)) ∧
    (∀ x z, IsAffine (fun y => sign * mixedDet p q x y z)) ∧
    (∀ x y, IsAffine (fun z => sign * mixedDet p q x y z)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro a b t <;>
    simp only [mixedDet, determinant, edge_interpolate p q t, edge_interpolate p q 0,
      edge_interpolate p q 1] <;> ring

private theorem positive_between {f : ℝ → ℝ} (hf : IsAffine f) {t : ℝ}
    (e : Bool → ℝ) (ht : t ∈ Set.Icc (e false) (e true)) (h : ∀ b, 0 < f (e b)) :
    0 < f t := by
  by_cases hs : 0 ≤ f 1 - f 0
  · have le := mul_le_mul_of_nonneg_right ht.1 hs
    linarith only [le, h false, hf (e false), hf t]
  · have le := mul_le_mul_of_nonpos_right ht.2 (le_of_not_ge hs)
    linarith only [le, h true, hf (e true), hf t]

private theorem mem_grid_cell {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j < n, t ∈ Set.Icc (gridEndpoint n j false) (gridEndpoint n j true) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · have h0 := mul_nonneg ht.1 hnR.le
    have hlt : t * n < (n : ℝ) := by simpa using mul_lt_mul_of_pos_right h hnR
    refine ⟨⌊t * n⌋₊, (Nat.floor_lt h0).mpr hlt,
      (div_le_iff₀ hnR).mpr (Nat.floor_le h0), (le_div_iff₀ hnR).mpr ?_⟩
    exact (Nat.lt_succ_floor _).le
  · refine ⟨n - 1, by omega, (gridPoint_mem_unit hn (Nat.sub_le n 1)).2, ?_⟩
    change (1 : ℝ) ≤ ((n - 1 + 1 : ℕ) : ℝ) / n
    rw [Nat.sub_add_cancel hn, div_self hnR.ne']

/-- Separate affinity extends the eight strict corner inequalities to each closed cell. -/
theorem gridCertified_sound {sign : ℝ} {p q : Vertices} {n : ℕ}
    (h : GridCertified sign p q n) : PreservesOrientation sign p q := by
  intro t ht
  obtain ⟨j, hj, hcell⟩ := mem_grid_cell h.1 ht
  obtain ⟨aff₁, aff₂, aff₃⟩ := mixedDet_affine sign p q
  change 0 < sign * mixedDet p q t t t
  apply positive_between (aff₁ t t) (gridEndpoint n j) hcell
  intro x
  apply positive_between (aff₂ _ t) (gridEndpoint n j) hcell
  intro y
  exact positive_between (aff₃ _ _) (gridEndpoint n j) hcell (h.2 j hj x y)

/-- A strictly oriented affine motion admits a finite positive uniform grid. -/
theorem exists_gridCertified {sign : ℝ} {p q : Vertices} (h : PreservesOrientation sign p q) :
    ∃ n : ℕ, GridCertified sign p q n := by
  let I := Set.Icc (0 : ℝ) 1
  let F := fun w : ℝ × ℝ × ℝ => sign * mixedDet p q w.1 w.2.1 w.2.2
  have hc : Continuous F := by
    dsimp [F, mixedDet, determinant, edge, interpolate]
    fun_prop
  have hdiag : Continuous (fun t : ℝ => F (t, t, t)) :=
    hc.comp (continuous_id.prodMk (continuous_id.prodMk continuous_id))
  have hpos : ∀ t ∈ I, 0 < F (t, t, t) := h
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le' hdiag.continuousOn hpos
  have hK : IsCompact (I ×ˢ (I ×ˢ I)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) m hm
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnR : 0 < (n : ℝ) := lt_trans (one_div_pos.mpr hδ) hn
  have hsmall : 1 / (n : ℝ) < δ := (div_lt_iff₀ hnR).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hn)
  have hnN : 0 < n := by exact_mod_cast hnR
  refine ⟨n, hnN, ?_⟩
  intro j hj x y z
  let e := gridEndpoint n j
  have within (b : Bool) : e b ∈ I := by
    apply gridPoint_mem_unit hnN
    cases b <;> simp <;> omega
  have close (b : Bool) : dist (e false) (e b) < δ := by
    cases b with
    | false => simpa using hδ
    | true =>
      rw [dist_comm, Real.dist_eq]
      change |gridPoint n (j + 1) - gridPoint n j| < δ
      have step : gridPoint n (j + 1) - gridPoint n j = 1 / n := by
        simp only [gridPoint, Nat.cast_add_one]
        ring
      rwa [step, abs_of_pos (one_div_pos.mpr hnR)]
  have distance : dist (e false, e false, e false) (e x, e y, e z) < δ := by
    simpa only [Prod.dist_eq, max_lt_iff] using And.intro (close x) ⟨close y, close z⟩
  have diff := hclose _ ⟨within false, within false, within false⟩ _ ⟨within x, within y, within z⟩
    distance
  rw [Real.dist_eq, abs_lt] at diff
  change 0 < F (e x, e y, e z)
  linarith only [diff.2, hmin _ (within false)]

/-- Both endpoints and the midpoint are positive, while the interior time 7/24 is inverted. -/
theorem interior_inversion :
    let p : Vertices := fun j => ![2 * (j : ℝ), (j : ℝ) ^ 2, (j : ℝ) ^ 3]
    let q : Vertices := fun j => ![-4 * (j : ℝ), -3 * (j : ℝ) ^ 2, (j : ℝ) ^ 3]
    let d := fun t => signedDet (interpolate p q t)
    d 0 = 24 ∧ d (1/2) = 12 ∧ d 1 = 144 ∧ d (7/24) = -1/2 := by
  norm_num [signedDet, determinant, edge, interpolate, Matrix.cons_val, Matrix.cons_val_two]

/-- A constant-volume shear fails the first mixed sign on every native grid. -/
theorem shear_exceeds_u16_grid (n : ℕ) (hn : n ≤ 65535) :
    let p : Vertices := ![![0, 0, 0], ![1, 0, 0], ![0, 3, 1], ![1, -1, 0]]
    let q : Vertices := ![![0, 0, 0], ![1, 0, 32767], ![0, 3, 1], ![1, -1, 32767]]
    PreservesOrientation 1 p q ∧ ¬ GridCertified 1 p q n := by
  intro p q
  have mixed (x y z : ℝ) : mixedDet p q x y z = 1 + 98301 * (z - x) := by
    norm_num [p, q, mixedDet, determinant, edge, interpolate, Matrix.cons_val, Matrix.cons_val_two]
    ring
  constructor
  · intro t _
    rw [← mixedDet_diagonal, mixed]
    simp
  · intro cert
    have passed := cert.2 0 cert.1 true false false
    simp [mixed, gridEndpoint, gridPoint] at passed
    have npos : (0 : ℝ) < n := by exact_mod_cast cert.1
    have nmax : (n : ℝ) ≤ 65535 := by exact_mod_cast hn
    have bad : 1 < (98301 : ℝ) / n := by
      rw [lt_div_iff₀ npos, one_mul]
      linarith
    rw [div_eq_mul_inv] at bad
    linarith

end

end Max.AffineTetrahedralMotion

/-- info: 'Max.AffineTetrahedralMotion.gridCertified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralMotion.gridCertified_sound

/-- info: 'Max.AffineTetrahedralMotion.exists_gridCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralMotion.exists_gridCertified

/-- info: 'Max.AffineTetrahedralMotion.not_preservesOrientation_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralMotion.not_preservesOrientation_of_nonpos

/-- info: 'Max.AffineTetrahedralMotion.signedDet_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralMotion.signedDet_cast

/-- info: 'Max.AffineTetrahedralMotion.interior_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralMotion.interior_inversion

/-- info: 'Max.AffineTetrahedralMotion.shear_exceeds_u16_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralMotion.shear_exceeds_u16_grid
