import Navier.Analysis.ShearJetCheck
import Navier.Analysis.ShearJetEquation
import Navier.Analysis.ShearJetVector

/-! # Interpreting a finite jet on the whole signed lattice -/

namespace Navier.Shear.Nonlinear.Fourier.Jet

open Set

set_option autoImplicit false
noncomputable section

variable {T : ℝ} {a b force initial : Table} {back : Bool}

def Represents (a : Table) (c : ℂ) (x : Series T) : Prop :=
  ∀ k (t : Icc (0 : ℝ) T), coeff k x t = (row a k).val c T t.val

private theorem convolve_val (back : Bool) (a b : Table) (k : K) (T t : ℝ) :
    (convolve back a b k).val Complex.I T t =
      ∑' l, (if back then Amode l (k-l) else Bmode l (k-l))
        ((row a l).val 1 T t) ((row b (k-l)).val 1 T t) := by
  rw [tsum_eq_sum (s := (keys a).toFinset)]
  · rw [List.sum_toFinset _ (keys_nodup a), convolve]
    generalize keys a = ks
    induction ks with
    | nil => simp [V.val_zero]
    | cons l ls ih => rw [List.foldr_cons, V.val_add, val_triad, ih, List.map_cons, List.sum_cons]
  · intro l hl
    rw [row_off (a := a) (k := l) (by simpa using hl), V.val_zero, map_zero,
      LinearMap.zero_apply]

private theorem convolve_off {k : K} (h : k ∉ outputs a b force) (back : Bool) (T t : ℝ) :
    (convolve back a b k).val Complex.I T t = 0 := by
  rw [convolve_val]
  refine (tsum_congr (g := fun _ => (0 : Vec)) ?_).trans tsum_zero
  intro l
  by_cases hl : l ∈ keys a
  · have hkl : k-l ∉ keys b := by
      intro hm
      apply h
      exact List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨l, hl, List.mem_map.mpr ⟨k-l, hm, add_sub_cancel _ _⟩⟩))
    rw [row_off hkl, V.val_zero, map_zero]
  · rw [row_off hl, V.val_zero, map_zero, LinearMap.zero_apply]

theorem forcing_sound {x y : Series T} (h : forcing exactSymbol back a b force = true)
    (hx : Represents a 1 x) (hy : Represents b 1 y) (k : K) (t : Icc (0 : ℝ) T) :
    pressure (source back x y) k t = (row force k).val Complex.I T t.val := by
  have hc : (source back x y) k t = (convolve back a b k).val Complex.I T t.val := by
    rw [convolve_val]
    unfold Represents at hx hy
    cases back <;> simp only [source, Bool.false_eq_true, ↓reduceIte, A_apply, B_apply, hx, hy]
  rw [pressure_apply, hc]
  by_cases hk : k ∈ outputs a b force
  · exact (val_project _ _ _ _ _).symm.trans
      (V.val_same (List.all_eq_true.mp h k hk) _ _ _).symm
  · have off : k ∉ keys force := fun h' => hk (List.mem_dedup.mpr (List.mem_append_left _ h'))
    rw [convolve_off hk, map_zero, row_off off, V.val_zero]

private theorem val_rhs (back : Bool) (a force : Table) (k : K) (c : ℂ) (T t : ℝ) :
    (rhs (symbol k) back a force k).val c T t = heatDir back •
      ((-d k) • (row a k).val c T t + (pointShift back (fun j => (row a j).val c T t) k +
        (row force k).val c T t)) := by
  cases back <;> simp [rhs, V.val_scale, V.val_add, symbol_rate, val_shear, heatDir, pointShift]

private theorem wave_off {k : K} (h : k ∉ waves a initial force) :
    row a k = 0 ∧ row initial k = 0 ∧ row force k = 0 ∧
    row a (k-(0,1)) = 0 ∧ row a (k+(0,1)) = 0 := by
  simp only [waves, List.mem_dedup, List.mem_append, not_or] at h
  exact ⟨row_off h.1.1.2, row_off h.1.1.1.1, row_off h.1.1.1.2,
    row_off (fun hj => h.1.2 (List.mem_map.mpr ⟨_, hj, sub_add_cancel _ _⟩)),
    row_off (fun hj => h.2 (List.mem_map.mpr ⟨_, hj, add_sub_cancel_right _ _⟩))⟩

theorem flow_sound (hT : T ∈ Icc (0.598 : ℝ) 0.7) {x f : Series T} {c : ℂ}
    (h : flow exactSymbol back a initial force = true) (hx : Equation hT back x f)
    (hi : ∀ k, coeff k x (heatTime hT back) = (row initial k).val c T (heatTime hT back).val)
    (hf : ∀ k (t : Icc (0 : ℝ) T), f k t = (row force k).val c T t.val) :
    Represents a c x := by
  have checked := List.all_eq_true.mp h
  apply equation_unique hT back hx (fun k => (row a k).val c T)
  · intro k
    rw [hi]
    by_cases hk : k ∈ waves a initial force
    · have eq := V.val_same (Bool.and_eq_true_iff.mp (checked k hk)).1 c T T
      cases back <;> simpa only [heatTime, Bool.false_eq_true, ↓reduceIte, V.val_start,
        V.val_finish] using eq
    · obtain ⟨ha, hi, _⟩ := wave_off hk
      rw [ha, hi]
  · intro k t ht
    rw [hf, ← val_rhs]
    by_cases hk : k ∈ waves a initial force
    · exact ((row a k).val_diff c T t).congr_deriv
        (V.val_same (Bool.and_eq_true_iff.mp (checked k hk)).2 _ _ _)
    · obtain ⟨ha, _, hf, hm, hp⟩ := wave_off hk
      simp only [val_rhs, pointShift, ha, hf, hm, hp, V.val_zero, map_zero, smul_zero, add_zero]
      rw [show V.val 0 c T = fun _ => 0 from funext (V.val_zero c T)]
      exact hasDerivAt_const _ _

private theorem terminal_val (k : K) (T t : ℝ) : (row terminal k).val 1 T t = detector k := by
  have hs : streak.val 1 T t = !₂[1, 0, 0] := by
    simp [streak, V.val, eval_cons, Mon.eval]
  by_cases hp : k = (1,1)
  · simp [hp, terminal, row, hs, detector]
  by_cases hm : k = (-1,-1)
  · simp [hm, terminal, row, hs, detector]
  simp [terminal, row, hp, hm, detector, V.val_zero]

theorem sensor_sound (hT : T ∈ Icc (0.598 : ℝ) 0.7)
    (h : flow exactSymbol true a terminal [] = true) :
    Represents a 1 (seed hT).p.val := by
  apply flow_sound hT h (detector_equation hT)
  · intro k
    rw [detectorPath_terminal, terminal_val]
  · intro k t
    rw [row, V.val_zero]
    rfl

theorem primal_sound (hT : T ∈ Icc (0.598 : ℝ) 0.7)
    (h : flow exactSymbol false b a [] = true) (ha : Represents a 1 (seed hT).p.val) :
    Represents b 1 ((seed hT).free (seed hT).p).val := by
  apply flow_sound hT h (linear_equation hT false (seed hT).p.val)
  · intro k
    rw [linear_start, ha]
  · intro k t
    rw [row, V.val_zero]
    rfl

theorem interaction_sound (hT : T ∈ Icc (0.598 : ℝ) 0.7) {x y : Trajectory T}
    (h : flow exactSymbol back a [] force = true)
    (hf : ∀ k (t : Icc (0 : ℝ) T), pressure (source back x.val y.val) k t =
      (row force k).val Complex.I T t.val) :
    Represents a Complex.I (interaction hT back x y).val := by
  apply flow_sound hT h (duhamel_equation hT back (source back x.val y.val)) _ hf
  intro k
  rw [duhamel_start, row, V.val_zero]

end
end Navier.Shear.Nonlinear.Fourier.Jet
