import Max.Remeshing.AffineTetrahedralMotion
import Max.Remeshing.TetrahedronMotionNativeArithmetic

/-! The captured uniform-grid scan and its verdicts on the original affine motion. -/

namespace Max.TetrahedronMotionNative

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxTetrahedronMotionSource
open MaxTetrahedronMotionSource.tetrahedral.motion (TetrahedronMotionError)
open TetrahedronMotionNativeArithmetic

set_option autoImplicit false

abbrev MotionAnswer := core.result.Result Unit tetrahedral.motion.TetrahedronMotionError
private abbrev EdgeValues := Fin 3 → Fin 3 → ℤ

private def volume (v : EdgeValues) : ℤ :=
  detInt (v 0) (v 1) (v 2)

private def onGrid (p q : EdgeValues) (n j : ℕ) : EdgeValues :=
  scaledEdges p q n j

private def intervalOK (p q : EdgeValues) (n j : ℕ) (positive : Bool) : Prop :=
  let lower := onGrid p q n j
  let upper := onGrid p q n (j + 1)
  Oriented positive (volume lower) ∧ Oriented positive (volume upper) ∧
    MixedSigns positive lower upper

private def positiveStart (start : EdgeValues) : Bool := decide (0 < volume start)

private def IntVerdict (p q : EdgeValues) (n : ℕ) (positive : Bool) : MotionAnswer → Prop
  | .Ok _ => ∀ j : ℕ, j < n → intervalOK p q n j positive
  | .Err .DegenerateStart => volume p = 0
  | .Err (.OrientationAtGridPoint j) =>
    j.val ≤ n ∧ ¬ Oriented positive (volume (onGrid p q n j.val))
  | .Err (.UncertifiedInterval j) =>
    j.val < n ∧ ¬ intervalOK p q n j.val positive

private theorem table_det (w : EdgesWords) (bound : EdgesBound (2^33) w) :
    ∃ d, tetrahedral.motion.determinant w.1 w.2.1 w.2.2 = ok d ∧
      d.val = volume (decodeEdges w) := by
  simpa [volume, decodeEdges, edgeWord] using
    (determinant_spec w.1 w.2.1 w.2.2 (bound 0) (bound 1) (bound 2))

private def scan (s e : EdgesWords) (n : U16) (positive : Bool)
    (i : U16) (lower : EdgesWords) : Result MotionAnswer :=
  tetrahedral.motion.replay_loop n s.1 s.2.1 s.2.2 e.1 e.2.1 e.2.2 positive i lower

private theorem scan_spec (s e : EdgesWords) (n : U16) (positive : Bool)
    (hs : EdgesBound (2^16) s) (he : EdgesBound (2^16) e)
    (i : U16) (lower : EdgesWords) (inside : i.val ≤ n.val)
    (lower_bound : EdgesBound (2^33) lower)
    (lower_dec : decodeEdges lower = onGrid (decodeEdges s) (decodeEdges e) n.val i.val)
    (lower_sign : Oriented positive (volume (decodeEdges lower)))
    (prior : ∀ j : ℕ, j < i.val → intervalOK (decodeEdges s) (decodeEdges e) n.val j positive) :
    ∃ ans, scan s e n positive i lower = ok ans ∧
      IntVerdict (decodeEdges s) (decodeEdges e) n.val positive ans := by
  by_cases more : i.val < n.val
  · have bound : i.val + (1#u16 : U16).val ≤ U16.max := by
      have limit := U16.le_max n
      have one : (1#u16 : U16).val = 1 := rfl
      rw [one, U16.max_eq]
      omega
    obtain ⟨j, j_run, j_val⟩ := spec_imp_exists (U16.add_spec bound)
    change j.val = i.val + 1 at j_val
    obtain ⟨upper, upper_run, upper_dec, upper_bound⟩ :=
      edges_at_spec s e n j hs he (by omega)
    have upper_grid : decodeEdges upper =
        onGrid (decodeEdges s) (decodeEdges e) n.val j.val := upper_dec
    obtain ⟨d, d_run, d_val⟩ := table_det upper upper_bound
    obtain ⟨point_pass, point_run, point_iff⟩ := has_orientation_spec d positive
    obtain ⟨pass, pass_run, pass_iff⟩ := mixed_pass_spec lower upper positive lower_bound upper_bound
    have unfolded :
        scan s e n positive i lower =
          (if point_pass then
            if pass then scan s e n positive j upper
            else ok (core.result.Result.Err (.UncertifiedInterval i))
          else ok (core.result.Result.Err (.OrientationAtGridPoint j))) := by
      rcases upper with ⟨a, b, c⟩
      unfold scan tetrahedral.motion.replay_loop
      rw [loop.eq_1]
      cases point_pass <;> cases pass <;>
        simp [tetrahedral.motion.replay_loop.body, UScalar.lt_equiv, more,
          j_run, upper_run, d_run, point_run, pass_run]
    cases point_pass with
    | false =>
      refine ⟨.Err (.OrientationAtGridPoint j), by simp [unfolded], ?_⟩
      refine ⟨by omega, ?_⟩
      intro good
      have : false = true := point_iff.mpr (by simpa [d_val, upper_grid] using good)
      cases this
    | true =>
      have upper_sign : Oriented positive (volume (decodeEdges upper)) := by
        simpa [d_val] using point_iff.mp (by rfl)
      have interval_iff : intervalOK (decodeEdges s) (decodeEdges e) n.val i.val positive ↔
          MixedSigns positive (decodeEdges lower) (decodeEdges upper) := by
        simp only [intervalOK]
        rw [← lower_dec, ← j_val, ← upper_grid]
        simp [lower_sign, upper_sign]
      cases pass with
      | false =>
        refine ⟨.Err (.UncertifiedInterval i), by simp [unfolded], more, ?_⟩
        intro good
        have : false = true := pass_iff.mpr (interval_iff.mp good)
        cases this
      | true =>
        have checked := interval_iff.mpr (pass_iff.mp rfl)
        have next_prefix (k : ℕ) (below : k < j.val) :
            intervalOK (decodeEdges s) (decodeEdges e) n.val k positive := by
          by_cases earlier : k < i.val
          · exact prior k earlier
          · have same : k = i.val := by omega
            simpa [same] using checked
        obtain ⟨answer, answer_run, spec⟩ :=
          scan_spec s e n positive hs he j upper (by omega) upper_bound upper_grid
            upper_sign next_prefix
        exact ⟨answer, by simp [unfolded, answer_run], spec⟩
  · refine ⟨.Ok (), ?_, ?_⟩
    · unfold scan tetrahedral.motion.replay_loop
      rw [loop.eq_1]
      simp [tetrahedral.motion.replay_loop.body, UScalar.lt_equiv, more]
    · exact fun j hj => prior j (by omega)
termination_by n.val - i.val
decreasing_by omega

private theorem scaled_volume (v : EdgeValues) (factor : ℤ) :
    volume (fun i j => factor * v i j) = factor ^ 3 * volume v := by
  unfold volume detInt
  ring

private theorem start_grid (s e : EdgeValues) (n : ℕ) :
    volume (onGrid s e n 0) = (n : ℤ)^3 * volume s := by
  have h : onGrid s e n 0 = fun i j => (n : ℤ) * s i j := by
    funext i j
    simp [onGrid, scaledEdges]
  rw [h, scaled_volume]

private theorem end_grid (s e : EdgeValues) (n : ℕ) :
    volume (onGrid s e n n) = (n : ℤ)^3 * volume e := by
  have h : onGrid s e n n = fun i j => (n : ℤ) * e i j := by
    funext i j
    simp [onGrid, scaledEdges]
  rw [h, scaled_volume]

private theorem oriented_mul (positive : Bool) {factor value : ℤ} (pos : 0 < factor) :
    Oriented positive (factor * value) ↔ Oriented positive value := by
  cases positive with
  | false => simp [Oriented, mul_neg_iff, pos, pos.not_gt]
  | true => exact mul_pos_iff_of_pos_left pos

private theorem int_spec (start end1 : VertexWords) (n : U16) (nonzero : 0 < n.val) :
    ∃ ans, tetrahedral.motion.replay start end1 n = ok ans ∧
      IntVerdict (tickEdges start) (tickEdges end1) n.val (positiveStart (tickEdges start)) ans := by
  obtain ⟨s, s_run, s_dec, hs⟩ := edges_spec start
  obtain ⟨e, e_run, e_dec, he⟩ := edges_spec end1
  have wider : (2^16 : ℤ) ≤ 2^33 := by norm_num
  have wide_s := edgesBound_mono hs wider
  have wide_e := edgesBound_mono he wider
  obtain ⟨d, d_run, d_val⟩ := table_det s wide_s
  obtain ⟨f, f_run, f_val⟩ := table_det e wide_e
  let positive := positiveStart (tickEdges start)
  have positive_eq : (decide (d > 0#i128)) = positive := by
    simp [positive, positiveStart, IScalar.lt_equiv, d_val, s_dec]
  have run_eq :
      tetrahedral.motion.replay start end1 n =
        (if d = 0#i128 then ok (core.result.Result.Err TetrahedronMotionError.DegenerateStart) else
          do
            let pass ← tetrahedral.motion.has_orientation f positive
            if pass then
              let lower ← tetrahedral.motion.edges_at s e n 0#u16
              scan s e n positive 0#u16 lower
            else ok (core.result.Result.Err (TetrahedronMotionError.OrientationAtGridPoint n))) := by
    rcases s with ⟨a, b, c⟩
    rcases e with ⟨u, v, w⟩
    simp only [tetrahedral.motion.replay, scan, s_run, e_run, d_run, f_run, bind_tc_ok,
      uncurry_apply_pair, positive_eq]
  by_cases zero : d = 0#i128
  · refine ⟨.Err .DegenerateStart, by simp [run_eq, zero], ?_⟩
    have z : d.val = 0 := by simp [zero]
    simpa [IntVerdict, d_val, s_dec] using z
  simp only [zero, if_false] at run_eq
  obtain ⟨pass, pass_run, pass_iff⟩ := has_orientation_spec f positive
  have n_pos : 0 < (n.val : ℤ) ^ 3 := by positivity
  cases pass with
  | false =>
    refine ⟨.Err (.OrientationAtGridPoint n), by simp [run_eq, pass_run], le_rfl, ?_⟩
    rw [end_grid, oriented_mul _ n_pos]
    intro good
    have : false = true := pass_iff.mpr (by simpa [f_val, e_dec] using good)
    cases this
  | true =>
    obtain ⟨lower, lower_run, lower_dec, lower_bound⟩ :=
      edges_at_spec s e n 0#u16 hs he (Nat.zero_le _)
    have zero_val : (0#u16 : U16).val = 0 := rfl
    have lower_grid : decodeEdges lower =
        onGrid (decodeEdges s) (decodeEdges e) n.val (0#u16 : U16).val := lower_dec
    have lower_sign : Oriented positive (volume (decodeEdges lower)) := by
      rw [lower_grid, zero_val, start_grid, oriented_mul _ n_pos, s_dec]
      have d_nonzero : d.val ≠ 0 := by simpa [IScalar.eq_equiv] using zero
      unfold positive positiveStart
      by_cases p : 0 < volume (tickEdges start)
      · simp [Oriented, p]
      · have neg : volume (tickEdges start) < 0 := by
          rw [d_val, s_dec] at d_nonzero
          omega
        simp [Oriented, p, neg]
    have empty (j : ℕ) (less : j < (0#u16 : U16).val) :
        intervalOK (decodeEdges s) (decodeEdges e) n.val j positive := by
      omega
    obtain ⟨answer, answer_run, spec⟩ :=
      scan_spec s e n positive hs he 0#u16 lower (Nat.zero_le _) lower_bound
        lower_grid lower_sign empty
    refine ⟨answer, by simp [run_eq, pass_run, lower_run, answer_run], ?_⟩
    simpa [s_dec, e_dec, positive] using spec

open AffineTetrahedralMotion (Vertices gridPoint gridEndpoint interpolate
  signedDet mixedDet GridCertified PreservesOrientation gridCertified_sound gridPoint_mem_unit)

noncomputable section

/-- Decode the two stored vertex arrays without changing their order. -/
def decodeVertices (v : VertexWords) : Vertices := fun i k => (decodeVertex v i k : ℝ)

def startingSign (p : Vertices) : ℝ := if 0 < signedDet p then 1 else -1

private theorem cast_tick_edge (v : VertexWords) (i k : Fin 3) :
    (tickEdges v i k : ℝ) = AffineTetrahedralMotion.edge (decodeVertices v) i k := by
  simp [tickEdges, AffineTetrahedralMotion.edge, decodeVertices]

private theorem cast_initial (v : VertexWords) :
    (volume (tickEdges v) : ℝ) = signedDet (decodeVertices v) := by
  simp only [volume, detInt, Int.cast_add, Int.cast_mul, Int.cast_sub, cast_tick_edge,
    signedDet, AffineTetrahedralMotion.determinant]

private theorem cast_grid_edge (p q : VertexWords) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (i k : Fin 3) :
    (onGrid (tickEdges p) (tickEdges q) n j i k : ℝ) =
      (n : ℝ) * AffineTetrahedralMotion.edge
        (interpolate (decodeVertices p) (decodeVertices q) (gridPoint n j)) i k := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [onGrid, scaledEdges, tickEdges, AffineTetrahedralMotion.edge, decodeVertices,
    gridPoint, interpolate]
  field_simp
  ring

private def mixedGrid (p q : EdgeValues) (n x y z : ℕ) : ℤ :=
  detInt (onGrid p q n x 0) (onGrid p q n y 1) (onGrid p q n z 2)

private theorem cast_mixed (p q : VertexWords) {n : ℕ} (hn : 0 < n) (x y z : ℕ) :
    (mixedGrid (tickEdges p) (tickEdges q) n x y z : ℝ) = (n : ℝ)^3 *
      mixedDet (decodeVertices p) (decodeVertices q)
        (gridPoint n x) (gridPoint n y) (gridPoint n z) := by
  simp only [mixedGrid, detInt, Int.cast_add, Int.cast_mul, Int.cast_sub, cast_grid_edge p q hn,
    mixedDet, AffineTetrahedralMotion.determinant]
  ring

private theorem oriented_cast (p : VertexWords) (d : ℤ) :
    Oriented (positiveStart (tickEdges p)) d ↔
      0 < startingSign (decodeVertices p) * (d : ℝ) := by
  unfold Oriented positiveStart startingSign
  rw [← cast_initial]
  by_cases positive : 0 < volume (tickEdges p)
  · have positiveReal : (0 : ℝ) < (volume (tickEdges p) : ℝ) := by exact_mod_cast positive
    simp [positive, positiveReal]
  · have notPositiveReal : ¬(0 : ℝ) < (volume (tickEdges p) : ℝ) := by exact_mod_cast positive
    simp [positive, notPositiveReal]

private theorem oriented_mixed_iff (p q : VertexWords) {n : ℕ} (hn : 0 < n) (x y z : ℕ) :
    Oriented (positiveStart (tickEdges p)) (mixedGrid (tickEdges p) (tickEdges q) n x y z) ↔
      0 < startingSign (decodeVertices p) * mixedDet (decodeVertices p) (decodeVertices q)
        (gridPoint n x) (gridPoint n y) (gridPoint n z) := by
  have factor_pos : 0 < (n : ℝ)^3 := by positivity
  rw [oriented_cast, cast_mixed p q hn, mul_left_comm, mul_pos_iff_of_pos_left factor_pos]

private theorem oriented_grid_iff (p q : VertexWords) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Oriented (positiveStart (tickEdges p)) (volume (onGrid (tickEdges p) (tickEdges q) n j)) ↔
      0 < startingSign (decodeVertices p) *
        signedDet (interpolate (decodeVertices p) (decodeVertices q) (gridPoint n j)) := by
  simpa only [mixedGrid, volume, AffineTetrahedralMotion.mixedDet_diagonal] using
    oriented_mixed_iff p q hn j j j

private theorem for_bool (P : Bool → Prop) : (∀ b, P b) ↔ P false ∧ P true := by
  exact ⟨fun h => ⟨h false, h true⟩, fun h b => by cases b; exacts [h.1, h.2]⟩

private theorem interval_iff (p q : VertexWords) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    intervalOK (tickEdges p) (tickEdges q) n j (positiveStart (tickEdges p)) ↔
      ∀ x y z : Bool, 0 < startingSign (decodeVertices p) * mixedDet (decodeVertices p)
        (decodeVertices q) (gridEndpoint n j x) (gridEndpoint n j y) (gridEndpoint n j z) := by
  have corners :
      intervalOK (tickEdges p) (tickEdges q) n j (positiveStart (tickEdges p)) ↔
        ∀ x y z : Bool, Oriented (positiveStart (tickEdges p))
          (mixedGrid (tickEdges p) (tickEdges q) n
            (if x then j + 1 else j) (if y then j + 1 else j) (if z then j + 1 else j)) := by
    simp only [for_bool, Bool.false_eq_true, ↓reduceIte, intervalOK, volume, MixedSigns,
      mixedGrid]
    tauto
  simp only [corners, oriented_mixed_iff p q hn, gridEndpoint]

/-- The successful check certifies the supplied grid. Definite refusals locate a
zero or reversed determinant. Mixed-sign refusals refute that grid certificate. -/
def ReplaySpec (p q : Vertices) (n : ℕ) : MotionAnswer → Prop
  | .Ok _ => GridCertified (startingSign p) p q n
  | .Err .DegenerateStart => signedDet p = 0
  | .Err (.OrientationAtGridPoint j) =>
    j.val ≤ n ∧ startingSign p * signedDet (interpolate p q (gridPoint n j.val)) ≤ 0
  | .Err (.UncertifiedInterval j) =>
    j.val < n ∧ ¬ ∀ x y z : Bool,
      0 < startingSign p *
        mixedDet p q (gridEndpoint n j.val x) (gridEndpoint n j.val y) (gridEndpoint n j.val z)

/-- The extracted check terminates on every admitted grid and returns the specified verdict. -/
theorem replay_spec (start finish : VertexWords) (n : U16) (hn : 0 < n.val) :
    ∃ answer, tetrahedral.motion.replay start finish n = ok answer ∧
      ReplaySpec (decodeVertices start) (decodeVertices finish) n.val answer := by
  obtain ⟨answer, run, result⟩ := int_spec start finish n hn
  refine ⟨answer, run, ?_⟩
  cases answer with
  | Ok u =>
    exact ⟨hn, fun j hj => (interval_iff start finish hn j).mp (result j hj)⟩
  | Err error =>
    cases error with
    | DegenerateStart =>
      change signedDet (decodeVertices start) = 0
      change volume (tickEdges start) = 0 at result
      rw [← cast_initial]
      exact_mod_cast result
    | OrientationAtGridPoint j =>
      exact ⟨result.1, le_of_not_gt (fun h => result.2 ((oriented_grid_iff start finish hn j.val).mpr h))⟩
    | UncertifiedInterval j =>
      exact ⟨result.1, fun h => result.2 ((interval_iff start finish hn j.val).mpr h)⟩

theorem replay_accepts_iff (start finish : VertexWords) (n : U16) (hn : 0 < n.val) :
    tetrahedral.motion.replay start finish n = ok (.Ok ()) ↔
      GridCertified (startingSign (decodeVertices start)) (decodeVertices start)
        (decodeVertices finish) n.val := by
  obtain ⟨answer, run, spec⟩ := replay_spec start finish n hn
  constructor
  · intro success
    rw [success] at run
    cases run
    exact spec
  · intro cert
    have preserves := gridCertified_sound cert
    cases answer with
    | Ok u => cases u; exact run
    | Err error =>
      exfalso
      cases error with
      | DegenerateStart =>
        have start_pos := preserves 0 ⟨le_rfl, zero_le_one⟩
        have initial : interpolate (decodeVertices start) (decodeVertices finish) 0 =
            decodeVertices start := by
          funext i k
          simp [interpolate]
        rw [initial, spec, mul_zero] at start_pos
        exact lt_irrefl 0 start_pos
      | OrientationAtGridPoint j =>
        exact (preserves _ (gridPoint_mem_unit hn spec.1)).not_ge spec.2
      | UncertifiedInterval j =>
        exact spec.2 (cert.2 j.val spec.1)

theorem replay_preserves_orientation {start finish : VertexWords} {n : U16}
    (hn : 0 < n.val) (run : tetrahedral.motion.replay start finish n = ok (.Ok ())) :
    PreservesOrientation (startingSign (decodeVertices start)) (decodeVertices start)
      (decodeVertices finish) :=
  gridCertified_sound ((replay_accepts_iff start finish n hn).mp run)

/-- info: 'Max.TetrahedronMotionNative.replay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_spec

/-- info: 'Max.TetrahedronMotionNative.replay_preserves_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replay_preserves_orientation

end

end Max.TetrahedronMotionNative
