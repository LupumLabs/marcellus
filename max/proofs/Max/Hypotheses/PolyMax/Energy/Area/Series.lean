import Max.Hypotheses.PolyMax.Energy.Area.Charts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Adding oriented images of disjoint charts

Each regular fiber has at most one representative per chart. The signs
of the corresponding image indicators give the signed fiber sum, and
the absolute values record the unsigned count.
-/

namespace Max.Hypotheses.PolyMax.Energy.Area.Charts

open Electrostatics Set Filter MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} (C : Charts p q)
variable {a x : Space} {w : Space → ℝ}

theorem regular {i : ℕ} (hx : x ∈ C.piece i) : x ∈ regularSet p q :=
  C.cover ▸ (show x ∈ ⋃ i, C.piece i from mem_iUnion.mpr ⟨i, hx⟩)

theorem on_piece (i : ℕ) (x : Space) (hx : x ∈ C.piece i) :
    HasFDerivWithinAt (level p q) (fderiv ℝ (level p q) x) (C.piece i) x :=
  ((diff_level (C.regular hx).1.1 (C.regular hx).1.2).hasFDerivAt).hasFDerivWithinAt

theorem measurable_image (i : ℕ) : MeasurableSet (level p q '' C.piece i) :=
  measurable_image_of_fderivWithin (C.measurable i) (C.on_piece i) (C.inj i)

/-- Signed test function restricted to one image. -/
def term (w : Space → ℝ) (i : ℕ) : Space → ℝ :=
  (level p q '' C.piece i).indicator (fun a => C.sign i * w a)

theorem integrable_term (hw : Integrable w) (i : ℕ) : Integrable (C.term w i) :=
  (hw.const_mul _).indicator (C.measurable_image i)

private theorem term_on_piece (w : Space → ℝ) (i : ℕ) (x : Space) (hx : x ∈ C.piece i) :
    |(fderiv ℝ (level p q) x).det| • (C.sign i * w (level p q x)) =
      w (level p q x) * density p q x := by
  change |density p q x| * (C.sign i * w (level p q x)) = _
  rw [← C.orient i x hx]
  rcases (C.regular hx).2.lt_or_gt with h | h
  · simp [Index.orientation, h, h.not_gt, abs_of_neg h, mul_comm]
  · simp [Index.orientation, h, h.not_gt, abs_of_pos h, mul_comm]

theorem integrable_piece (hw : Integrable w) (i : ℕ) :
    IntegrableOn (fun x => w (level p q x) * density p q x) (C.piece i) := by
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (C.measurable i) (C.on_piece i) (C.inj i)
    (fun a => C.sign i * w a)).mp (hw.const_mul _).integrableOn
  exact h.congr_fun (C.term_on_piece w i) (C.measurable i)

theorem integral_term (w : Space → ℝ) (i : ℕ) :
    ∫ a, C.term w i a = ∫ x in C.piece i, w (level p q x) * density p q x := by
  rw [term, integral_indicator (C.measurable_image i),
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (C.measurable i) (C.on_piece i) (C.inj i)]
  exact setIntegral_congr_fun (C.measurable i) (C.term_on_piece w i)

theorem integral_norm_term (w : Space → ℝ) (i : ℕ) :
    ∫ a, ‖C.term w i a‖ = ∫ x in C.piece i, ‖w (level p q x) * density p q x‖ := by
  simp_rw [term, norm_indicator_eq_indicator_norm]
  rw [integral_indicator (C.measurable_image i),
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (C.measurable i) (C.on_piece i) (C.inj i)]
  simp only [density, smul_eq_mul, norm_mul, Real.norm_eq_abs, C.abs_sign, one_mul, mul_comm]

/-- The image indices meeting a finite regular fiber are exactly a
finite injective reindexing of that fiber. -/
private theorem fiber_index (ha : RegularLevel p q a) (fin : (fiber p q a).Finite) :
    ∃ I : Space → ℕ, InjOn I ↑fin.toFinset ∧
      (∀ x ∈ fin.toFinset, x ∈ C.piece (I x)) ∧
      ∀ i, a ∈ level p q '' C.piece i → i ∈ fin.toFinset.image I := by
  classical
  have cover (x : Space) : ∃ i, x ∈ fin.toFinset → x ∈ C.piece i := by
    by_cases h : x ∈ fin.toFinset
    · have hx := fin.mem_toFinset.mp h
      have mem : x ∈ regularSet p q := ⟨⟨hx.1, hx.2.1⟩,
        (det_ne_iff_bijective _).mpr (ha x hx)⟩
      rw [← C.cover, mem_iUnion] at mem
      exact mem.imp fun _ hi _ => hi
    · exact ⟨0, fun hx => (h hx).elim⟩
  choose I hI using cover
  refine ⟨I, ?_, hI, ?_⟩
  · intro x hx y hy eq
    apply C.inj (I x) (hI x hx) (eq.symm ▸ hI y hy)
    exact (fin.mem_toFinset.mp hx).2.2.trans (fin.mem_toFinset.mp hy).2.2.symm
  · rintro i ⟨x, hx, eq⟩
    have mem := (C.regular hx).1
    have h := fin.mem_toFinset.mpr ⟨mem.1, mem.2, eq⟩
    exact Finset.mem_image.mpr ⟨x, h, by
      by_contra ne
      exact disjoint_left.mp (C.disjoint ne) (hI x h) hx⟩

theorem tsum_term (w : Space → ℝ) (ha : RegularLevel p q a) (fin : (fiber p q a).Finite) :
    ∑' i, C.term w i a = signedFiber p q a * w a := by
  classical
  obtain ⟨I, inj, hit, cover⟩ := C.fiber_index ha fin
  rw [tsum_eq_sum (s := fin.toFinset.image I), Finset.sum_image inj,
    signedFiber, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have mem : a ∈ level p q '' C.piece (I x) := ⟨x, hit x hx, (fin.mem_toFinset.mp hx).2.2⟩
    rw [term, indicator_of_mem mem, ← C.orient (I x) x (hit x hx)]
    rfl
  · exact fun i hi => indicator_of_notMem (mt (cover i) hi) _

theorem summable_norm_term (w : Space → ℝ) (ha : RegularLevel p q a)
    (fin : (fiber p q a).Finite) : Summable fun i => ‖C.term w i a‖ := by
  obtain ⟨I, _, _, cover⟩ := C.fiber_index ha fin
  refine summable_of_ne_finset_zero (s := fin.toFinset.image I) fun i hi => ?_
  rw [term, indicator_of_notMem (mt (cover i) hi), norm_zero]

theorem tsum_norm_term (w : Space → ℝ) (ha : RegularLevel p q a)
    (fin : (fiber p q a).Finite) :
    ∑' i, ‖C.term w i a‖ = ((fiber p q a).ncard : ℝ) * ‖w a‖ := by
  classical
  obtain ⟨I, inj, hit, cover⟩ := C.fiber_index ha fin
  rw [tsum_eq_sum (s := fin.toFinset.image I), Finset.sum_image inj,
    Set.ncard_eq_toFinset_card _ fin, ← nsmul_eq_mul, ← Finset.sum_const]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have mem : a ∈ level p q '' C.piece (I x) := ⟨x, hit x hx, (fin.mem_toFinset.mp hx).2.2⟩
    rw [term, indicator_of_mem mem, norm_mul, Real.norm_eq_abs (C.sign _), C.abs_sign, one_mul]
  · exact fun i hi => by rw [term, indicator_of_notMem (mt (cover i) hi), norm_zero]

end
end Max.Hypotheses.PolyMax.Energy.Area.Charts
