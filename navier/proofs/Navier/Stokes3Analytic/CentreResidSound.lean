import Navier.Stokes3Analytic.CentreResid
import Navier.Stokes3Analytic.CentreFactsSound
import Navier.Stokes3Analytic.DefectRefSound

/-! `residOk` bounds the residual of the centre, and the centre facts of `chain_production`.

Fields. `zf ys` is `-(i/2) w(m)` at every mode, `w = wAt ys`; the sine field of rows `rs` is
`zf (signedRows rs)` (`rfield_eq_zf`), a sum over the signed rows of single modes (`zf_expand`).
The convolution of `zf ys` with itself is then a finite sum over the signed rows `y`,
`i (kappa_y . zf(t - y)) zf(y)` (`convolve_zf`), which is `-(i/4)(pi/15) Z(t)`, and `zAt` is that
`Z(t)` by `joinF_sum` when the signed rows are strictly sorted and the shifted list is
nondecreasing (`zAt_vec`). The Leray projector of a rational vector is `projQ` (`leray_vecC`).

Residual. At an output `t ≠ 0` the residual `ν A z + B(z, z) - ν A U` is
`-i (pi^2 γ + pi β)` with the rationals of `slots` (`residual_at`), so its squared norm is the sum
of the three slots' squares at `pi`, each at most `slotBound^2` (`pi_encl`) and rounded up by
`upNat` (`norm_sq_le_outTerm`). Off the outputs (the signed keys and the sums of two signed keys
of `z`, `mem_outputs`) the residual vanishes (`residual_zero`), and at `0` it vanishes too. So
`E(r_z) <= sum_t U(t)/wD <= 1/480000000` (`residOk_spec`), that is `sqrt E(r_z) <= (1/4000)/sqrt
30`.

`centre_facts`: the native residual verdict, with the record verdicts already used by
`chain_production`, gives the six centre facts: lattice support, the residual bound, the mass
`11/10`, the endpoint mismatch `1/2500`, the vanishing residual tail at `N = 100` and the vanishing
high part of `v(b) - z`. -/

namespace Navier.Stokes3Analytic.CentreFacts

open Finset Lattice Energy EnergyBasis Bilinear EnergyIdentity TailBarrier BernsteinDefect
  BernsteinDefect.BRecord
open SchurReplay (Q3 qdot qsq piLo piHi piLo_nonneg piLo_lt lt_piHi)
open SchurSparse (lt3 strict nondec joinF negT add3z sub3z strict_pairwise nondec_pairwise
  joinF_sum add3z_eq sub3z_eq negT_eq)

set_option maxHeartbeats 1000000

/-! ### Rational triples -/

theorem vec_zeroQ : SchurReplay.Q3.vec ((0, 0, 0) : Q3) = 0 := by
  funext i
  fin_cases i <;> rfl

theorem vec_addQ (a b : Q3) : (addQ a b).vec = a.vec + b.vec := by
  funext i
  fin_cases i <;> rfl

theorem vec_smulQ (c : ℚ) (v : Q3) : (smulQ c v).vec = c • v.vec := by
  funext i
  fin_cases i <;> rfl

theorem vec_sumQ (l : List Q3) : (sumQ l).vec = (l.map Q3.vec).sum := by
  induction l with
  | nil => exact vec_zeroQ
  | cons a l ih =>
    show (addQ a (sumQ l)).vec = _
    rw [vec_addQ, ih, List.map_cons, List.sum_cons]

theorem qdot_zeroQ (n : SchurReplay.Z3) : qdot n (0, 0, 0) = 0 := by simp [qdot]

theorem qdot_addQ (n : SchurReplay.Z3) (a b : Q3) : qdot n (addQ a b) = qdot n a + qdot n b := by
  simp only [qdot, addQ]
  ring

theorem qdot_sumQ (n : SchurReplay.Z3) (l : List Q3) : qdot n (sumQ l) = (l.map (qdot n)).sum := by
  induction l with
  | nil => exact qdot_zeroQ n
  | cons a l ih =>
    show qdot n (addQ a (sumQ l)) = _
    rw [qdot_addQ, ih, List.map_cons, List.sum_cons]

theorem wAt_vec (ys : List (SchurReplay.Z3 × Q3)) (t : SchurReplay.Z3) :
    (wAt ys t).vec = (ys.map fun y => if y.1 = t then y.2.vec else 0).sum := by
  rw [wAt, vec_sumQ, List.map_map]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rfl
  · exact vec_zeroQ

theorem wAt_zero {ys : List (SchurReplay.Z3 × Q3)} {t : SchurReplay.Z3} (h : ∀ y ∈ ys, y.1 ≠ t) :
    (wAt ys t).vec = 0 := by
  rw [wAt_vec]
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simp [h y hy]

theorem vecC_zero' : vecC 0 = 0 := by
  ext i
  simp [vecC]

theorem vecC_add (v w : Fin 3 → ℚ) : vecC (v + w) = vecC v + vecC w := by
  ext i
  simp [vecC]

theorem vecC_smul (c : ℚ) (v : Fin 3 → ℚ) : vecC (c • v) = (c : ℂ) • vecC v := by
  ext i
  simp [vecC]

theorem vecC_list_sum (l : List (Fin 3 → ℚ)) : vecC l.sum = (l.map vecC).sum := by
  induction l with
  | nil => exact vecC_zero'
  | cons a l ih => rw [List.sum_cons, vecC_add, ih, List.map_cons, List.sum_cons]

/-! ### Fields of signed rows -/

/-- `-(i/2) w(m)` at every mode. -/
noncomputable def zf (ys : List (SchurReplay.Z3 × Q3)) : Coeff := fun μ =>
  (-(Complex.I / 2)) • vecC (wAt ys (ofMode μ)).vec

theorem toMode_eq_iff {l : SchurReplay.Z3} {μ : Mode} : toMode l = μ ↔ l = ofMode μ :=
  ⟨fun h => by rw [← h, ofMode_toMode], fun h => by rw [h, toMode_ofMode]⟩

/-- `zf ys` is a sum of single modes over the signed rows. -/
theorem zf_expand (ys : List (SchurReplay.Z3 × Q3)) (μ : Mode) :
    zf ys μ = (ys.map fun y => if toMode y.1 = μ then (-(Complex.I / 2)) • vecC y.2.vec else 0).sum := by
  rw [zf, wAt_vec, vecC_list_sum, List.map_map, List.smul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply, toMode_eq_iff]
  split_ifs
  · rfl
  · rw [vecC_zero', smul_zero]

theorem toMode_negT (l : SchurReplay.Z3) : toMode (negT l) = -toMode l := toMode_neg3 l

/-- The sine field of rows is the field of their signed rows. -/
theorem rfield_eq_zf (rs : List (SchurReplay.Z3 × Q3)) : rfield rs = zf (signedRows rs) := by
  funext μ
  rw [zf_expand, signedRows, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_map, rfield_apply, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, rowField_apply, toMode_negT, vec_negQ, vecC_neg, smul_neg,
    mode_eq, rowAmp]
  have h1 : (Complex.I * ((-1 / 2 : ℚ) : ℂ)) = -(Complex.I / 2) := by push_cast; ring
  have h2 : (Complex.I * ((1 / 2 : ℚ) : ℂ)) • vecC x.2.vec = -((-(Complex.I / 2)) • vecC x.2.vec) := by
    rw [← neg_smul]; congr 1; push_cast; ring
  rw [h1, h2]
  simp only [@eq_comm _ μ]
  split_ifs <;> abel

theorem zf_zero {ys : List (SchurReplay.Z3 × Q3)} {μ : Mode} (h : ∀ y ∈ ys, y.1 ≠ ofMode μ) :
    zf ys μ = 0 := by
  rw [zf, wAt_zero h, vecC_zero', smul_zero]

/-! ### The convolution -/

theorem tsum_list_ite {α : Type*} (l : List α) (key : α → Mode)
    (T : Mode → α → EuclideanSpace ℂ (Fin 3)) :
    ∑' m, (l.map fun y => if key y = m then T m y else 0).sum = (l.map fun y => T (key y) y).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have s1 : Summable fun m => if key a = m then T m a else 0 :=
      summable_of_ne_finset_zero (s := {key a}) fun m hm => by
        rw [if_neg]
        exact fun e => hm (Finset.mem_singleton.2 e.symm)
    have s2 : Summable fun m => (l.map fun y => if key y = m then T m y else 0).sum :=
      summable_of_ne_finset_zero (s := (l.map key).toFinset) fun m hm => by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [if_neg]
        exact fun e => hm (List.mem_toFinset.2 (List.mem_map.2 ⟨y, hy, e⟩))
    rw [Summable.tsum_add s1 s2, ih, tsum_eq_single (key a) fun m hm => if_neg (Ne.symm hm),
      if_pos rfl]

/-- The convolution of `zf ys` is a sum over the signed rows. -/
theorem convolve_zf (ys : List (SchurReplay.Z3 × Q3)) (μ : Mode) :
    convolve fixtureLengths (zf ys) (zf ys) μ = (ys.map fun y => Complex.I •
      (dot fixtureLengths (toMode y.1) (zf ys (μ - toMode y.1)) •
        ((-(Complex.I / 2)) • vecC y.2.vec))).sum := by
  have e : ∀ m, Bilinear.term fixtureLengths (zf ys) (zf ys) μ m = (ys.map fun y => if toMode y.1 = m then
      Complex.I • (dot fixtureLengths m (zf ys (μ - m)) • ((-(Complex.I / 2)) • vecC y.2.vec))
      else 0).sum := by
    intro m
    rw [Bilinear.term, zf_expand ys m, List.smul_sum, List.smul_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  rw [convolve]
  simp_rw [e]
  exact tsum_list_ite ys (fun y => toMode y.1) fun m y => Complex.I •
    (dot fixtureLengths m (zf ys (μ - m)) • ((-(Complex.I / 2)) • vecC y.2.vec))

theorem dot_vecC_toMode (l : SchurReplay.Z3) (Q : Q3) :
    dot fixtureLengths (toMode l) (vecC Q.vec) =
      ((Real.pi / 15 : ℝ) : ℂ) * ((qdot (wave l) Q : ℚ) : ℂ) := by
  simp only [dot, kappa_wave, Fin.sum_univ_three, vecC, SchurReplay.Q3.vec, qdot,
    BernsteinDefect.cmp, problem, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  ring

theorem ofMode_sub (μ : Mode) (l : SchurReplay.Z3) : ofMode (μ - toMode l) = sub3z (ofMode μ) l := by
  rw [sub3z_eq]
  rfl

/-- `conv(zf ys)(μ) = -(i/4)(pi/15) Z`, `Z = sum_y (n_y . w(t - y)) v_y`. -/
theorem convolve_zf_eq (ys : List (SchurReplay.Z3 × Q3)) (μ : Mode) :
    convolve fixtureLengths (zf ys) (zf ys) μ = ((-(Complex.I / 4)) * ((Real.pi / 15 : ℝ) : ℂ)) •
      vecC (ys.map fun y => qdot (wave y.1) (wAt ys (sub3z (ofMode μ) y.1)) • y.2.vec).sum := by
  rw [convolve_zf, vecC_list_sum, List.smul_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply, zf, dot_smul, dot_vecC_toMode, ofMode_sub, vecC_smul, smul_smul]
  congr 1
  ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

/-- `zAt` is `Z` when the signed rows are strictly sorted and the shifted list nondecreasing. -/
theorem zAt_vec {sc : List (SchurReplay.Z3 × Q3)} {t : SchurReplay.Z3}
    (hs : strict Prod.fst sc = true) (hn : nondec Prod.fst (shifted sc t) = true) :
    (zAt sc t).vec = (sc.map fun m => qdot (wave m.1) (wAt sc (sub3z t m.1)) • m.2.vec).sum := by
  simp only [zAt]
  rw [vec_sumQ, List.map_map, joinF_sum Prod.fst Prod.fst _ _ _ _ le_rfl
    (nondec_pairwise _ _ hn) (strict_pairwise _ _ hs)]
  simp only [shifted, List.map_map, List.map_reverse, List.sum_reverse]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, wAt, qdot_sumQ, List.map_map, List.sum_smul]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply, vec_smulQ, @eq_comm _ (sub3z t m.1) y.1]
  split_ifs
  · rfl
  · rw [qdot_zeroQ, zero_smul]

/-! ### The Leray projector and the residual at an output -/

theorem toMode_ne_zero {t : SchurReplay.Z3} (ht : t ≠ (0, 0, 0)) : toMode t ≠ 0 := fun h =>
  ht (toMode_injective (h.trans toMode_zero.symm))

/-- The Leray projector of a rational vector at `t ≠ 0` is `projQ`. -/
theorem leray_vecC {t : SchurReplay.Z3} (ht : t ≠ (0, 0, 0)) (a : ℂ) (Q : Q3) :
    leray fixtureLengths (toMode t) (a • vecC Q.vec) = a • vecC (projQ (wave t) Q).vec := by
  have hn : (0 : ℝ) < nn t := by exact_mod_cast nn_pos ht
  have hpi := Real.pi_pos
  ext i
  rw [leray_apply _ (toMode_ne_zero ht), dot_smul, dot_vecC_toMode, kappa_sq, kappa_wave]
  have hD : (problem.D : ℝ) = 15 := by norm_num [problem]
  rw [hD]
  have hn' : ((nn t : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  fin_cases i <;>
  · simp [vecC, projQ, SchurReplay.Q3.vec, BernsteinDefect.cmp, nn, BernsteinDefect.dot3]
    field_simp

/-- The slot rationals at `t`: `γ = |n|^2 (w_z - w_U)/9000`, `β = Pi Z/60`. -/
def slotG (sc sb : List (SchurReplay.Z3 × Q3)) (t : SchurReplay.Z3) (i : Fin 3) : ℚ :=
  (nn t : ℚ) * (subQ (wAt sc t) (wAt sb t)).vec i / 9000

/-- `β`. -/
def slotB (sc : List (SchurReplay.Z3 × Q3)) (t : SchurReplay.Z3) (i : Fin 3) : ℚ :=
  (projQ (wave t) (zAt sc t)).vec i / 60

theorem slots_eq (sc sb : List (SchurReplay.Z3 × Q3)) (t : SchurReplay.Z3) :
    slots sc sb t = [(0, slotB sc t 0, slotG sc sb t 0), (0, slotB sc t 1, slotG sc sb t 1),
      (0, slotB sc t 2, slotG sc sb t 2)] := rfl

/-- At an output `t ≠ 0` the residual is `-i (pi^2 γ + pi β)`. -/
theorem residual_at {C B : List (SchurReplay.Z3 × Q3)} {t : SchurReplay.Z3} (ht : t ≠ (0, 0, 0))
    (hs : strict Prod.fst (signedRows C) = true)
    (hn : nondec Prod.fst (shifted (signedRows C) t) = true) :
    residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (rfield B)) (rfield C)
        (toMode t) = WithLp.toLp 2 fun i : Fin 3 => -Complex.I *
          ((Real.pi ^ 2 * (slotG (signedRows C) (signedRows B) t i : ℝ) +
            Real.pi * (slotB (signedRows C) t i : ℝ) : ℝ) : ℂ) := by
  have hconv : convolve fixtureLengths (zf (signedRows C)) (zf (signedRows C)) (toMode t) =
      ((-(Complex.I / 4)) * ((Real.pi / 15 : ℝ) : ℂ)) • vecC (zAt (signedRows C) t).vec := by
    rw [convolve_zf_eq, ofMode_toMode, zAt_vec hs hn]
  have hB : Bilinear.B fixtureLengths (zf (signedRows C)) (zf (signedRows C)) (toMode t) =
      ((-(Complex.I / 4)) * ((Real.pi / 15 : ℝ) : ℂ)) •
        vecC (projQ (wave t) (zAt (signedRows C) t)).vec := by
    rw [Bilinear.B, hconv, leray_vecC ht]
  have hk : ‖kappa fixtureLengths (toMode t)‖ ^ 2 = (Real.pi / 15) ^ 2 * nn t := by
    rw [kappa_sq]; norm_num [problem]
  rw [rfield_eq_zf, rfield_eq_zf]
  have hr : residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (zf (signedRows B)))
      (zf (signedRows C)) (toMode t) = viscous (1 / 20) fixtureLengths (zf (signedRows C)) (toMode t) +
        Bilinear.B fixtureLengths (zf (signedRows C)) (zf (signedRows C)) (toMode t) -
          viscous (1 / 20) fixtureLengths (zf (signedRows B)) (toMode t) := rfl
  rw [hr, hB]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, viscous, PiLp.smul_apply, smul_eq_mul, hk, zf,
    ofMode_toMode, vecC, slotG, slotB, vec_subQ, Pi.sub_apply]
  push_cast
  ring

theorem norm_sq_negI (x : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 fun i : Fin 3 => -Complex.I * (x i : ℂ) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 =
      ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem slot_sq_le (b g : ℚ) :
    (Real.pi ^ 2 * (g : ℝ) + Real.pi * (b : ℝ)) ^ 2 ≤
      (upNat (slotBound (0, b, g) * slotBound (0, b, g)) wD : ℝ) / wD := by
  have h := pi_encl 0 b g
  have hx : |Real.pi ^ 2 * (g : ℝ) + Real.pi * (b : ℝ)| ≤ (slotBound (0, b, g) : ℝ) := by
    rw [slotBound_cast]
    have e : Real.pi ^ 2 * (g : ℝ) + Real.pi * (b : ℝ) =
        0 + (b : ℝ) * Real.pi + (g : ℝ) * Real.pi ^ 2 := by ring
    rw [e]
    simpa using h
  have hsq : (Real.pi ^ 2 * (g : ℝ) + Real.pi * (b : ℝ)) ^ 2 ≤ (slotBound (0, b, g) : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hu := upNat_spec (slotBound (0, b, g) * slotBound (0, b, g)) (D := wD) (by norm_num [wD])
  push_cast at hu
  nlinarith

/-- Over slots `(0, β, γ)`, the squares at `pi` are at most the rounded `slotBound^2`. -/
theorem slots_sum_le : ∀ L : List (ℚ × ℚ × ℚ), (∀ s ∈ L, s.1 = 0) →
    (L.map fun s => (Real.pi ^ 2 * (s.2.2 : ℝ) + Real.pi * (s.2.1 : ℝ)) ^ 2).sum ≤
      ((L.map fun s => upNat (slotBound s * slotBound s) wD).sum : ℝ) / wD
  | [], _ => by simp
  | s :: L, h => by
    obtain ⟨a, b, g⟩ := s
    have ha : a = 0 := h _ List.mem_cons_self
    subst ha
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (slot_sq_le b g) (slots_sum_le L fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The squared residual at an output `t ≠ 0` is at most `outTerm/wD`. -/
theorem norm_sq_le_outTerm {C B : List (SchurReplay.Z3 × Q3)} {t : SchurReplay.Z3}
    (ht : t ≠ (0, 0, 0)) (hs : strict Prod.fst (signedRows C) = true)
    (hn : nondec Prod.fst (shifted (signedRows C) t) = true) :
    ‖residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (rfield B)) (rfield C)
        (toMode t)‖ ^ 2 ≤ (outTerm (signedRows C) (signedRows B) t : ℝ) / wD := by
  rw [residual_at ht hs hn, norm_sq_negI, outTerm]
  have e : ∑ i : Fin 3, (Real.pi ^ 2 * (slotG (signedRows C) (signedRows B) t i : ℝ) +
      Real.pi * (slotB (signedRows C) t i : ℝ)) ^ 2 =
      ((slots (signedRows C) (signedRows B) t).map fun s =>
        (Real.pi ^ 2 * (s.2.2 : ℝ) + Real.pi * (s.2.1 : ℝ)) ^ 2).sum := by
    rw [slots_eq, Fin.sum_univ_three]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  rw [e]
  exact slots_sum_le _ fun s hs => by
    rw [slots_eq] at hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> rfl

/-! ### The outputs -/

theorem mem_unionF : ∀ (n : ℕ) (xs ys : List SchurReplay.Z3) (x : SchurReplay.Z3),
    x ∈ xs ∨ x ∈ ys → x ∈ unionF n xs ys
  | 0, xs, ys, x, h => by rw [unionF]; exact List.mem_append.2 h
  | _ + 1, [], ys, x, h => by simpa [unionF] using h
  | _ + 1, a :: xs, [], x, h => by simpa [unionF] using h
  | n + 1, a :: xs, b :: ys, x, h => by
    unfold unionF
    split_ifs with h1 h2
    · rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_unionF n xs (b :: ys) x (Or.inl h))
      · exact List.mem_cons_of_mem _ (mem_unionF n xs (b :: ys) x (Or.inr h))
    · rcases h with h | h
      · exact List.mem_cons_of_mem _ (mem_unionF n (a :: xs) ys x (Or.inl h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_unionF n (a :: xs) ys x (Or.inr h))
    · have e : a = b := SchurSparse.eq_of_not_lt3 h1 h2
      subst e
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_unionF n xs ys x (Or.inl h))
      · rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_unionF n xs ys x (Or.inr h))

theorem mem_unite {acc ys : List SchurReplay.Z3} {x : SchurReplay.Z3} (h : x ∈ acc ∨ x ∈ ys) :
    x ∈ unite acc ys :=
  mem_unionF _ _ _ _ h

theorem mem_foldl_unite (sc : List (SchurReplay.Z3 × Q3)) :
    ∀ (ms : List (SchurReplay.Z3 × Q3)) (acc : List SchurReplay.Z3) (x : SchurReplay.Z3),
      (x ∈ acc ∨ ∃ m ∈ ms, ∃ p ∈ sc, add3z m.1 p.1 = x) →
        x ∈ ms.foldl (fun acc m => unite acc (sc.map fun p => add3z m.1 p.1)) acc
  | [], acc, x, h => by
    rcases h with h | ⟨m, hm, -⟩
    · exact h
    · simp at hm
  | m :: ms, acc, x, h => by
    rw [List.foldl_cons]
    refine mem_foldl_unite sc ms _ x ?_
    rcases h with h | ⟨m', hm', p, hp, e⟩
    · exact Or.inl (mem_unite (Or.inl h))
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · exact Or.inl (mem_unite (Or.inr (List.mem_map.2 ⟨p, hp, e⟩)))
      · exact Or.inr ⟨m', hm', p, hp, e⟩

/-- The outputs hold the signed keys of both lists and every sum of two signed keys of `sc`. -/
theorem mem_outputs {sc sb : List (SchurReplay.Z3 × Q3)} {t : SchurReplay.Z3}
    (h : (∃ y ∈ sc, y.1 = t) ∨ (∃ y ∈ sb, y.1 = t) ∨ ∃ m ∈ sc, ∃ p ∈ sc, add3z m.1 p.1 = t) :
    t ∈ outputs sc sb := by
  refine mem_foldl_unite sc sc _ t ?_
  rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | h
  · exact Or.inl (mem_unite (Or.inl (List.mem_map_of_mem hy)))
  · exact Or.inl (mem_unite (Or.inr (List.mem_map_of_mem hy)))
  · exact Or.inr h

theorem leray_zero (L : Lengths) (l : Mode) : leray L l 0 = 0 := by
  unfold leray
  split_ifs <;> simp

/-- Off the outputs the residual vanishes. -/
theorem residual_zero {C B : List (SchurReplay.Z3 × Q3)} {t : SchurReplay.Z3}
    (ht : t ∉ outputs (signedRows C) (signedRows B)) :
    residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (rfield B)) (rfield C)
      (toMode t) = 0 := by
  rw [rfield_eq_zf, rfield_eq_zf]
  have hC : zf (signedRows C) (toMode t) = 0 := zf_zero fun y hy e => ht (mem_outputs
    (Or.inl ⟨y, hy, by rw [e, ofMode_toMode]⟩))
  have hB : zf (signedRows B) (toMode t) = 0 := zf_zero fun y hy e => ht (mem_outputs
    (Or.inr (Or.inl ⟨y, hy, by rw [e, ofMode_toMode]⟩)))
  have hv : convolve fixtureLengths (zf (signedRows C)) (zf (signedRows C)) (toMode t) = 0 := by
    rw [convolve_zf]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    have hz : zf (signedRows C) (toMode t - toMode m.1) = 0 := zf_zero fun p hp e => ht
      (mem_outputs (Or.inr (Or.inr ⟨m, hm, p, hp, by
        rw [e, ofMode_sub, ofMode_toMode, add3z_eq, sub3z_eq, add_sub_cancel]⟩)))
    simp only [hz]
    simp [dot]
  have hr : residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (zf (signedRows B)))
      (zf (signedRows C)) (toMode t) = viscous (1 / 20) fixtureLengths (zf (signedRows C)) (toMode t) +
        Bilinear.B fixtureLengths (zf (signedRows C)) (zf (signedRows C)) (toMode t) -
          viscous (1 / 20) fixtureLengths (zf (signedRows B)) (toMode t) := rfl
  rw [hr, Bilinear.B, hv, leray_zero]
  simp [viscous, hC, hB]

/-- The residual vanishes at the mean mode. -/
theorem residual_mean (nu : ℝ) (L : Lengths) (g z : Coeff) :
    residual nu L (viscous nu L g) z 0 = 0 := by
  simp [EnergyIdentity.residual, viscous, kappa_zero, Bilinear.B, leray]

/-! ### The energy -/

theorem sum_toFinset_le {g : Mode → ℝ} (hg : ∀ μ, 0 ≤ g μ) :
    ∀ l : List SchurReplay.Z3, ∑ μ ∈ (l.map toMode).toFinset, g μ ≤ (l.map fun t => g (toMode t)).sum
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.toFinset_cons, List.map_cons, List.sum_cons]
    have ih := sum_toFinset_le hg l
    by_cases h : toMode a ∈ (l.map toMode).toFinset
    · rw [Finset.insert_eq_of_mem h]
      linarith [hg (toMode a)]
    · rw [Finset.sum_insert h]
      linarith

/-- `residOk C B` bounds the energy of the residual of `rfield C` against the datum `rfield B`. -/
theorem residOk_spec {C B : List (SchurReplay.Z3 × Q3)} (h : residOk C B = true) :
    energy (residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (rfield B))
      (rfield C)) ≤ 1 / 480000000 := by
  simp only [residOk, ResidReport.ok, residReport, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hs, hn⟩, htot⟩ := h
  set os := outputs (signedRows C) (signedRows B)
  set r := residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (rfield B)) (rfield C)
  have hz : ∀ μ ∉ (os.map toMode).toFinset, ‖r μ‖ ^ 2 = 0 := fun μ hμ => by
    have : ofMode μ ∉ os := fun hm => hμ (List.mem_toFinset.2 (List.mem_map.2
      ⟨ofMode μ, hm, toMode_ofMode μ⟩))
    have e := residual_zero this
    rw [toMode_ofMode] at e
    have e' : r μ = 0 := e
    rw [e', norm_zero]
    norm_num
  have hD : (0 : ℝ) < wD := by norm_num [wD]
  rw [energy, tsum_eq_sum hz]
  refine (sum_toFinset_le (fun μ => by positivity) os).trans ?_
  refine (List.sum_le_sum (g := fun t => (outTerm (signedRows C) (signedRows B) t : ℝ) / wD)
    fun t ht => ?_).trans ?_
  · by_cases h0 : t = (0, 0, 0)
    · subst h0
      have e : r (toMode (0, 0, 0)) = 0 := by rw [toMode_zero]; exact residual_mean _ _ _ _
      rw [e, norm_zero, sq, mul_zero]
      positivity
    · exact norm_sq_le_outTerm h0 hs (hn t ht)
  · rw [sum_div_nat, div_le_iff₀ hD]
    have := (Nat.cast_le (α := ℝ)).2 htot
    rw [Nat.cast_mul, Nat.cast_ofNat] at this
    linarith

/-- `sqrt E(r_z) <= (1/4000)/sqrt 30`. -/
theorem residOk_sqrt {C B : List (SchurReplay.Z3 × Q3)} (h : residOk C B = true) :
    Real.sqrt (energy (residual (1 / 20) fixtureLengths (viscous (1 / 20) fixtureLengths (rfield B))
      (rfield C))) ≤ 1 / 4000 / Real.sqrt 30 := by
  rw [show (1 : ℝ) / 4000 / Real.sqrt 30 = Real.sqrt ((1 / 4000) ^ 2 / 30) by
    rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt ((residOk_spec h).trans_eq ?_)
  norm_num

/-! ### The centre facts -/

/-- The centre facts of `chain_production` from the record verdicts and the native residual
verdict: lattice support, `sqrt E(r_z) <= (1/4000)/sqrt 30` against `g0 = ν A (control 0 0)`,
`A_σ(z) <= 11/10`, `sqrt E(v(b) - z) <= (1/2500)/sqrt 30`, the residual tail at `N = 100` and the
high part of `v(b) - z` above `100`, both zero. -/
theorem centre_facts {R : BRecord} {F : Frame} (hF : buildFrame R = some F)
    (h_defect : checkAll F = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true)
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (h_resid : residOk SchurSparse.Centre.centreData.rows SchurSparse.Decay.anchor0Data.rows = true) :
    Supported fixtureLattice (sineRows SchurSparse.Centre.centreData.toSchur.l
        SchurSparse.Centre.centreData.toSchur.v) ∧
      Real.sqrt (energy (residual (1 / 20) fixtureLengths
        (viscous (1 / 20) fixtureLengths (R.control 0 0)) (sineRows
          SchurSparse.Centre.centreData.toSchur.l SchurSparse.Centre.centreData.toSchur.v))) ≤
        1 / 4000 / Real.sqrt 30 ∧
      normRho (1 / 50) fixtureLengths (sineRows SchurSparse.Centre.centreData.toSchur.l
        SchurSparse.Centre.centreData.toSchur.v) ≤ 11 / 10 ∧
      Real.sqrt (energy (R.curve R.span - sineRows SchurSparse.Centre.centreData.toSchur.l
        SchurSparse.Centre.centreData.toSchur.v)) ≤ 1 / 2500 / Real.sqrt 30 ∧
      residualTail (1 / 20) (1 / 50) fixtureLengths 100 (residual (1 / 20) fixtureLengths
        (viscous (1 / 20) fixtureLengths (R.control 0 0)) (sineRows
          SchurSparse.Centre.centreData.toSchur.l SchurSparse.Centre.centreData.toSchur.v)) = 0 ∧
      highPart fixtureLengths 100 (R.curve R.span - sineRows SchurSparse.Centre.centreData.toSchur.l
        SchurSparse.Centre.centreData.toSchur.v) = 0 := by
  refine ⟨centre_supported, ?_, centre_mass, centre_mismatch hF h_defect h_anchors h_decay,
    residual_tail hNv, endpoint_high hNv⟩
  rw [datum_eq h_decay, centre_eq]
  exact residOk_sqrt h_resid

end Navier.Stokes3Analytic.CentreFacts

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.CentreFacts.rfield_eq_zf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.rfield_eq_zf

/-- info: 'Navier.Stokes3Analytic.CentreFacts.convolve_zf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.convolve_zf_eq

/-- info: 'Navier.Stokes3Analytic.CentreFacts.zAt_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.zAt_vec

/-- info: 'Navier.Stokes3Analytic.CentreFacts.leray_vecC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.leray_vecC

/-- info: 'Navier.Stokes3Analytic.CentreFacts.residual_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.residual_at

/-- info: 'Navier.Stokes3Analytic.CentreFacts.norm_sq_le_outTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.norm_sq_le_outTerm

/-- info: 'Navier.Stokes3Analytic.CentreFacts.mem_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.mem_outputs

/-- info: 'Navier.Stokes3Analytic.CentreFacts.residual_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.residual_zero

/-- info: 'Navier.Stokes3Analytic.CentreFacts.residOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.residOk_spec

/-- info: 'Navier.Stokes3Analytic.CentreFacts.residOk_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.residOk_sqrt

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_facts
