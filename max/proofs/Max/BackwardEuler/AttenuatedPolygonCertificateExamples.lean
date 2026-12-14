import Max.BackwardEuler.AttenuatedPolygonCertificate

/-! # Exact replay controls for the attenuated polygon witnesses -/

namespace Max.AttenuatedPolygonCertificate

set_option autoImplicit false

namespace Examples

def triangle : Candidate where
  precision := 1
  vertices := #[
    (⟨1, 4⟩, ⟨0, 1⟩), (⟨-33, 260⟩, ⟨14, 65⟩), (⟨-33, 260⟩, ⟨-14, 65⟩)]
  rotation := #[
    #[⟨0, ⟨15, 28⟩⟩, ⟨1, ⟨0, 1⟩⟩, ⟨2, ⟨13, 28⟩⟩],
    #[⟨0, ⟨13, 28⟩⟩, ⟨1, ⟨15, 28⟩⟩, ⟨2, ⟨0, 1⟩⟩],
    #[⟨0, ⟨1, 140⟩⟩, ⟨1, ⟨13, 28⟩⟩, ⟨2, ⟨37, 70⟩⟩]]

def diamond : Candidate where
  precision := 1
  vertices := #[
    (⟨1, 4⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨1, 4⟩), (⟨-1, 4⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨-1, 4⟩)]
  rotation := #[
    #[⟨0, ⟨9, 20⟩⟩, ⟨2, ⟨3, 20⟩⟩, ⟨3, ⟨2, 5⟩⟩],
    #[⟨0, ⟨11, 20⟩⟩, ⟨1, ⟨3, 10⟩⟩, ⟨2, ⟨3, 20⟩⟩],
    #[⟨0, ⟨3, 20⟩⟩, ⟨1, ⟨2, 5⟩⟩, ⟨2, ⟨9, 20⟩⟩],
    #[⟨0, ⟨3, 20⟩⟩, ⟨2, ⟨11, 20⟩⟩, ⟨3, ⟨3, 10⟩⟩]]

def budget : Budget := ⟨2, 4, 9⟩

theorem triangle_accepted : triangle.accepts budget 1 = true := by decide +kernel

theorem triangle_four_pieces : triangle.pieceCount = 4 := rfl

theorem diamond_accepted : diamond.accepts budget 1 = true := by decide +kernel

theorem triangle_wrong_precision : triangle.accepts budget 2 = false := by decide +kernel

/-- Scaling all vertices inward preserves the row equations and loses the literal anchor. -/
theorem triangle_missing_anchor :
    ({ triangle with vertices := #[
      (⟨1, 8⟩, ⟨0, 1⟩), (⟨-33, 520⟩, ⟨7, 65⟩), (⟨-33, 520⟩, ⟨-7, 65⟩)] } : Candidate).accepts
      { budget with coefficientBits := 10 } 1 = false := by decide +kernel

private def triangleWithFirstRow (r : Array Entry) : Candidate :=
  { triangle with rotation := triangle.rotation.set! 0 r }

theorem triangle_out_of_range :
    (triangleWithFirstRow #[⟨0, ⟨15, 28⟩⟩, ⟨3, ⟨0, 1⟩⟩, ⟨2, ⟨13, 28⟩⟩]).accepts budget 1 = false := by
  decide +kernel

/-- The substituted weights still sum to one but fail the exact affine check. -/
theorem triangle_wrong_weights :
    (triangleWithFirstRow #[⟨0, ⟨1, 1⟩⟩, ⟨1, ⟨0, 1⟩⟩, ⟨2, ⟨0, 1⟩⟩]).accepts budget 1 = false := by
  decide +kernel

/-- The two entries at vertex zero preserve both affine coordinates and the weight sum. -/
theorem triangle_negative_weight :
    (triangleWithFirstRow #[⟨0, ⟨16, 28⟩⟩, ⟨0, ⟨-1, 28⟩⟩, ⟨2, ⟨13, 28⟩⟩]).accepts budget 1 = false := by
  decide +kernel

theorem triangle_narrow_budget :
    triangle.accepts { budget with coefficientBits := 8 } 1 = false := by decide +kernel

theorem diamond_substituted_precision :
    ({ diamond with precision := 2 } : Candidate).accepts budget 2 = false := by decide +kernel


/-- At precision two the specified diamond fails with every choice of rotation records. -/
theorem diamond_at_two_rejected (records : Array (Array Entry)) :
    ({ diamond with precision := 2, rotation := records } : Candidate).accepts budget 2 = false := by
  let c : Candidate := { diamond with precision := 2, rotation := records }
  change c.accepts budget 2 = false
  by_contra hn
  have h : c.accepts budget 2 = true := Bool.eq_true_of_not_eq_false hn
  let x : NeutralQuadraticEnvelope.State := (⟨1 / 8, -(1 / 8)⟩, 1)
  have hsize : c.coordinates.size = 4 := by simp [c, diamond]
  have atVertex (j : Fin 4) : form c.coordinates[j.cast hsize.symm] x ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by
    fin_cases j <;> norm_num [form, Candidate.coordinates, c, diamond, EncodedRat.value, x]
  have bound : envelope c x ≤ (33 / 32 : ℝ) ^ 2 := by
    apply (RemeshingQuadraticEnvelope.maxValue_le_iff (piece c) x _).2
    intro i
    cases i with
    | none =>
      norm_num [piece, x, NeutralQuadraticEnvelope.energy, Complex.sq_norm, Complex.normSq_apply]
    | some i =>
      simpa [piece] using atVertex (i.cast hsize)
  have hpiece := RemeshingQuadraticEnvelope.piece_le_maxValue (piece c)
    (AttenuatedRotationReset.rotate (damping 2 : ℝ) x) (some ⟨0, by rw [hsize]; decide⟩)
  have bad : (661 / 640 : ℝ) ^ 2 ≤ envelope c (AttenuatedRotationReset.rotate (damping 2 : ℝ) x) := by
    convert hpiece using 1 <;>
      norm_num [envelope, piece, form, Candidate.coordinates, c, diamond, EncodedRat.value, x, damping,
        AttenuatedRotationReset.rotate_coordinates]
  have impossible := bad.trans ((rotation_descent h x).trans bound)
  norm_num at impossible

end Examples

end Max.AttenuatedPolygonCertificate
