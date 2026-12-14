import Navier.Stokes3Analytic.CentreFacts
import Navier.Stokes3Analytic.CentreEnergy
import Navier.Stokes3Analytic.DecayAnchors
import Navier.Stokes3Analytic.DefectBoundsSound
import Navier.Stokes3Analytic.ChildTail

/-! The steady centre's support, band, mass and endpoint mismatch, from kernel checks.

`z = sineRows centreData` is the sum of the row fields of its rows (`rfield`). A row field is
`-(i/2) v` at `l` and `(i/2) v` at `-l`, so `z` vanishes off the rows and their negatives:
`supportOk` puts it in `Λ_K` (`mem_of_module`, the converse of `module_of_mem`, since
`K (adj K t / 7) = t`) and `bandOk` below `|kappa| = 24` (`kappa_sq`). For rows nonzero and
distinct up to sign, every weighted sum over modes of a function of `|z_m|` is a sum over rows
(`tsum_rfield`): `normRho` is `sum_j e^(σ |kappa_j|) |v_j|`, bounded by `massOk` through
`qUp_spec`, `expUp_spec`, the roots of `rootsOk` and `upNat_spec`; `energy` is
`(1/2) sum_j |v_j|^2`. `diffRows` is linear in the row fields (`rfield_diffRows`), so
`mismatchOk` bounds `E(F(xs) - F(ys))`.

On the support-32 record, `tiles` fixes `C = 800`; the curve at `b = C h` is the end control of
cell `799`, which is control `0` of cell `800` (`amp_join`), the anchor centre of boundary `800`,
whose Schur rows are `anchor800Data` (`sineRows_eq_control` from `decayVerdicts`). The record's
rows lie below `32` (`hNv`) and `z` below `24`, so the residual `ν A z + B(z, z) - ν A U` vanishes
above `100` (`B_eq_zero_of_low`), with it the residual tail, and so does `v(b) - z`. The four checks
are decided by `decide +kernel`, about 10 s with the module. -/

namespace Navier.Stokes3Analytic.CentreFacts

open Finset Lattice Energy EnergyBasis Bilinear EnergyIdentity TailBarrier BernsteinDefect
  BernsteinDefect.BRecord
open SchurReplay (Q3 Module module_of_mem piHi qsq rowsOk rootsOk lt_piHi)
open SchurSparse (lt3 strict pos3 lt3_ne eq_of_not_lt3 strict_pairwise pos3_iff)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-! ### The kernel decisions -/

/-- The centre rows lie in `Λ_K`. -/
theorem centre_supportOk : supportOk SchurSparse.Centre.centreData.rows = true := by
  decide +kernel

/-- The centre rows lie below `|kappa| = 24`. -/
theorem centre_bandOk : bandOk SchurSparse.Centre.centreData.rows = true := by decide +kernel

/-- The centre's mass at `σ = 1/50` is at most `11/10`. -/
theorem centre_massOk :
    massOk SchurSparse.Centre.centreData.rows SchurSparse.Centre.centreData.roots (11 / 10) =
      true := by
  decide +kernel

/-- The centre is within `E = (1/2500)^2/30` of the anchor centre of boundary `800`. -/
theorem centre_mismatchOk :
    mismatchOk SchurSparse.Decay.anchor800Data.rows SchurSparse.Centre.centreData.rows
      (1 / 187500000) = true := by
  decide +kernel

/-! ### Row fields -/

/-- The sine field of a row list. -/
noncomputable def rfield (rs : List (SchurReplay.Z3 × Q3)) : Coeff := (rs.map rowField).sum

theorem rowField_apply (x : SchurReplay.Z3 × Q3) (μ : Mode) :
    rowField x μ = (if μ = x.1.mode then rowAmp (-1 / 2) x.2.vec else 0) +
      (if μ = -x.1.mode then rowAmp (1 / 2) x.2.vec else 0) := by
  simp only [rowField, Pi.add_apply, single]

theorem rfield_apply (rs : List (SchurReplay.Z3 × Q3)) (μ : Mode) :
    rfield rs μ = (rs.map fun x => rowField x μ).sum := by
  rw [rfield, Pi.list_sum_apply, List.map_map]
  rfl

theorem rfield_eq_zero {rs : List (SchurReplay.Z3 × Q3)} {μ : Mode}
    (h : ∀ x ∈ rs, μ ≠ x.1.mode ∧ μ ≠ -x.1.mode) : rfield rs μ = 0 := by
  rw [rfield_apply]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  simp [rowField_apply, (h x hx).1, (h x hx).2]

theorem rfield_supported {Λ : AddSubgroup Mode} {rs : List (SchurReplay.Z3 × Q3)}
    (h : ∀ x ∈ rs, x.1.mode ∈ Λ) : Supported Λ (rfield rs) := fun _ hμ =>
  rfield_eq_zero fun x hx => ⟨fun e => hμ (e ▸ h x hx), fun e => hμ (e ▸ neg_mem (h x hx))⟩

theorem rfield_band {L : Lengths} {N : ℝ} {rs : List (SchurReplay.Z3 × Q3)}
    (h : ∀ x ∈ rs, ‖kappa L x.1.mode‖ ≤ N) : ∀ μ, N < ‖kappa L μ‖ → rfield rs μ = 0 :=
  fun μ hμ => rfield_eq_zero fun x hx =>
    ⟨fun e => by rw [e] at hμ; linarith [h x hx],
      fun e => by rw [e, kappa_neg, norm_neg] at hμ; linarith [h x hx]⟩

theorem rfield_cons (x : SchurReplay.Z3 × Q3) (rs : List (SchurReplay.Z3 × Q3)) :
    rfield (x :: rs) = rowField x + rfield rs := by
  simp [rfield]

theorem rfield_append (xs ys : List (SchurReplay.Z3 × Q3)) :
    rfield (xs ++ ys) = rfield xs + rfield ys := by
  simp [rfield]

theorem vec_negQ (q : Q3) : (negQ q).vec = -q.vec := by
  funext i
  fin_cases i <;> rfl

theorem vec_subQ (a b : Q3) : (subQ a b).vec = a.vec - b.vec := by
  funext i
  fin_cases i <;> rfl

theorem vecC_neg (v : Fin 3 → ℚ) : vecC (-v) = -vecC v := by
  ext i
  simp [vecC]

theorem vecC_sub (v w : Fin 3 → ℚ) : vecC (v - w) = vecC v - vecC w := by
  ext i
  simp [vecC]

theorem rowField_neg (l : SchurReplay.Z3) (q : Q3) : rowField (l, negQ q) = -rowField (l, q) := by
  funext μ
  simp only [rowField_apply, Pi.neg_apply, vec_negQ, rowAmp, vecC_neg, smul_neg]
  split_ifs <;> abel

theorem rowField_sub (l : SchurReplay.Z3) (a b : Q3) :
    rowField (l, subQ a b) = rowField (l, a) - rowField (l, b) := by
  funext μ
  simp only [rowField_apply, Pi.sub_apply, vec_subQ, rowAmp, vecC_sub, smul_sub]
  split_ifs <;> abel

theorem rfield_negRows (ys : List (SchurReplay.Z3 × Q3)) :
    rfield (ys.map fun y => (y.1, negQ y.2)) = -rfield ys := by
  induction ys with
  | nil => simp [rfield]
  | cons y ys ih =>
    rw [List.map_cons, rfield_cons, rfield_cons, ih, rowField_neg, neg_add]

/-- The merge is the difference of the row fields, whatever the order. -/
theorem rfield_diffRows : ∀ (n : ℕ) (xs ys : List (SchurReplay.Z3 × Q3)),
    rfield (diffRows n xs ys) = rfield xs - rfield ys
  | 0, xs, ys => by rw [diffRows, rfield_append, rfield_negRows, sub_eq_add_neg]
  | _ + 1, [], ys => by rw [diffRows, rfield_negRows]; simp [rfield]
  | _ + 1, x :: xs, [] => by simp [diffRows, rfield]
  | n + 1, x :: xs, y :: ys => by
    unfold diffRows
    split_ifs with h1 h2
    · rw [rfield_cons, rfield_diffRows n xs (y :: ys)]; simp only [rfield_cons]; abel
    · rw [rfield_cons, rfield_diffRows n (x :: xs) ys, rowField_neg]; simp only [rfield_cons]
      abel
    · have e : x.1 = y.1 := eq_of_not_lt3 h1 h2
      rw [rfield_cons, rfield_diffRows n xs ys, rowField_sub, rfield_cons, rfield_cons]
      obtain ⟨xl, xv⟩ := x
      obtain ⟨yl, yv⟩ := y
      simp only at e
      subst e
      abel

/-! ### Sums over modes as sums over rows -/

/-- The rows are nonzero and distinct up to sign. -/
def Distinct (rs : List (SchurReplay.Z3 × Q3)) : Prop :=
  (∀ x ∈ rs, x.1 ≠ 0) ∧ (rs.map Prod.fst).Pairwise fun a b => a ≠ b ∧ a ≠ -b

theorem distinct_of_rowsOk {S : SchurReplay.SchurData} (h : rowsOk S = true) : Distinct S.rows := by
  simp only [rowsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun x hx => (h.1 x hx).1, h.2⟩

theorem tsum_sineRows {r : ℕ} {l : Fin r → Mode} (v : Fin r → Fin 3 → ℚ)
    (nonzero : ∀ j, l j ≠ 0) (distinct : ∀ j j', j ≠ j' → l j ≠ l j' ∧ l j ≠ -l j')
    (φ : Mode → ℝ → ℝ) (h0 : ∀ m, φ m 0 = 0) :
    ∑' m, φ m ‖sineRows l v m‖ =
      ∑ j, (φ (l j) (‖vecC (v j)‖ / 2) + φ (-l j) (‖vecC (v j)‖ / 2)) := by
  have point : ∀ m, φ m ‖sineRows l v m‖ =
      ∑ j, ((if m = l j then φ m (‖vecC (v j)‖ / 2) else 0) +
        (if m = -l j then φ m (‖vecC (v j)‖ / 2) else 0)) := by
    intro m
    by_cases h : ∃ j, m = l j ∨ m = -l j
    · obtain ⟨j, hj⟩ := h
      rw [Finset.sum_eq_single j]
      · rcases hj with rfl | rfl
        · rw [sineRows_at v nonzero distinct, norm_rowAmp, if_pos rfl,
            if_neg (neg_ne_self (nonzero j)).symm,
            show |((-1 / 2 : ℚ) : ℝ)| = 1 / 2 by norm_num [abs_div], add_zero]
          ring_nf
        · rw [sineRows_at_neg v nonzero distinct, norm_rowAmp, if_pos rfl,
            if_neg (neg_ne_self (nonzero j)),
            show |((1 / 2 : ℚ) : ℝ)| = 1 / 2 by norm_num [abs_div], zero_add]
          ring_nf
      · intro j' _ hj'
        rcases hj with rfl | rfl
        · simp [(distinct j j' (Ne.symm hj')).1, (distinct j j' (Ne.symm hj')).2]
        · have h1 : -l j ≠ l j' := fun e => (distinct j' j hj').2 e.symm
          have h2 : -l j ≠ -l j' := fun e => (distinct j j' (Ne.symm hj')).1 (neg_inj.mp e)
          simp [h1, h2]
      · simp
    · simp only [not_exists, not_or] at h
      rw [Finset.sum_eq_zero (fun j _ => (by simp [(h j).1, (h j).2] :
        ((if m = l j then φ m (‖vecC (v j)‖ / 2) else 0) +
          (if m = -l j then φ m (‖vecC (v j)‖ / 2) else 0)) = 0))]
      have : sineRows l v m = 0 := by
        rw [sineRows_apply]
        exact Finset.sum_eq_zero fun j _ => by simp [(h j).1, (h j).2]
      rw [this, norm_zero, h0]
  have hs : ∀ m ∉ centreSupport l, φ m ‖sineRows l v m‖ = 0 := fun m hm => by
    rw [sineRows_finiteSupport l v m hm, norm_zero, h0]
  rw [tsum_eq_sum hs]
  simp only [point]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_centreSupport l, if_true]

theorem rfield_eq_sineRows (rs : List (SchurReplay.Z3 × Q3)) :
    rfield rs = sineRows (fun j : Fin rs.length => (rs.get j).1.mode)
      (fun j => (rs.get j).2.vec) := by
  rw [rfield, ← Fin.sum_univ_fun_getElem]
  rfl

/-- A weighted sum over modes of a function of `|z_m|` vanishing at `0` is a sum over rows. -/
theorem tsum_rfield {rs : List (SchurReplay.Z3 × Q3)} (hd : Distinct rs) (φ : Mode → ℝ → ℝ)
    (h0 : ∀ m, φ m 0 = 0) :
    ∑' m, φ m ‖rfield rs m‖ = (rs.map fun x =>
      φ x.1.mode (‖vecC x.2.vec‖ / 2) + φ (-x.1.mode) (‖vecC x.2.vec‖ / 2)).sum := by
  obtain ⟨hnz, pw⟩ := hd
  have nonzero : ∀ j : Fin rs.length, (rs.get j).1.mode ≠ 0 := fun j => by
    rw [Ne, SchurReplay.Z3.mode_eq_zero]
    exact hnz _ (List.get_mem _ _)
  have key : ∀ a b : Fin rs.length, a < b →
      (rs.get a).1 ≠ (rs.get b).1 ∧ (rs.get a).1 ≠ -(rs.get b).1 := by
    intro a b hab
    have := List.pairwise_iff_getElem.mp pw a b (by simp) (by simp) hab
    simpa using this
  have distinct : ∀ j j' : Fin rs.length, j ≠ j' → (rs.get j).1.mode ≠ (rs.get j').1.mode ∧
      (rs.get j).1.mode ≠ -(rs.get j').1.mode := by
    intro j j' hj
    rw [Ne, SchurReplay.Z3.mode_inj, Ne, ← SchurReplay.Z3.mode_neg, SchurReplay.Z3.mode_inj]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact key j j' hlt
    · obtain ⟨a, b⟩ := key j' j hgt
      refine ⟨fun e => a e.symm, fun e => b ?_⟩
      rw [e, neg_neg]
  rw [rfield_eq_sineRows, tsum_sineRows _ nonzero distinct φ h0]
  exact Fin.sum_univ_fun_getElem rs (fun x =>
    φ x.1.mode (‖vecC x.2.vec‖ / 2) + φ (-x.1.mode) (‖vecC x.2.vec‖ / 2))

theorem norm_vecC_vec (q : Q3) : ‖vecC q.vec‖ = Real.sqrt (qsq q : ℝ) := by
  rw [norm_vecC, SchurReplay.dotQ_vec]

theorem qsq_nonneg (q : Q3) : 0 ≤ qsq q := by
  simp only [qsq]
  nlinarith [mul_self_nonneg q.1, mul_self_nonneg q.2.1, mul_self_nonneg q.2.2]

/-- The energy of distinct rows: `(1/2) sum |v|^2`. -/
theorem energy_rfield {rs : List (SchurReplay.Z3 × Q3)} (hd : Distinct rs) :
    energy (rfield rs) = (rs.map fun x => (qsq x.2 : ℝ) / 2).sum := by
  rw [energy, tsum_rfield hd (fun _ x => x ^ 2) fun _ => by ring]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [norm_vecC_vec, div_pow, Real.sq_sqrt (by exact_mod_cast qsq_nonneg x.2)]
  ring

/-- The weighted norm of distinct rows: `sum e^(ρ |kappa_l|) |v|`. -/
theorem normRho_rfield {ρ : ℝ} {L : Lengths} {rs : List (SchurReplay.Z3 × Q3)} (hd : Distinct rs) :
    normRho ρ L (rfield rs) = (rs.map fun x => weight ρ L x.1.mode * ‖vecC x.2.vec‖).sum := by
  rw [normRho, tsum_rfield hd (fun m x => weight ρ L m * x) fun _ => mul_zero _]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [weight_neg]
  ring

/-! ### The centre -/

/-- The converse of `module_of_mem`: `K (adj K t / 7) = t`. -/
theorem mem_of_module {t : SchurReplay.Z3} (h : Module t) : t.mode ∈ fixtureLattice := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  refine mem_latticeOf.mpr ⟨![a, b, c], ?_⟩
  funext i
  fin_cases i <;>
    simp [fixtureK, Matrix.mulVec, dotProduct, Fin.sum_univ_three, SchurReplay.Z3.mode] <;> omega

theorem mode_eq (t : SchurReplay.Z3) : t.mode = toMode t := rfl

/-- `|n(l)|^2 piHi^2 ≤ (15 · 24)^2` gives `|kappa_l| ≤ 24`. -/
theorem kappa_le_of_band {l : BernsteinDefect.Z3} (h : (nn l : ℚ) * (piHi * piHi) ≤ 129600) :
    ‖kappa fixtureLengths (toMode l)‖ ≤ 24 := by
  have hn : (0 : ℝ) ≤ nn l := by exact_mod_cast nn_nonneg l
  have hq : (nn l : ℝ) * ((piHi : ℝ) * piHi) ≤ 129600 := by exact_mod_cast h
  have hpi : Real.pi ^ 2 ≤ (piHi : ℝ) * piHi := by
    rw [sq]; exact mul_self_le_mul_self Real.pi_pos.le lt_piHi.le
  have sq24 : ‖kappa fixtureLengths (toMode l)‖ ^ 2 ≤ 24 ^ 2 := by
    rw [kappa_sq, show (problem.D : ℝ) = 15 by norm_num [problem], div_pow]
    have := mul_le_mul_of_nonneg_left hpi hn
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp sq24

/-- The centre is the sum of its row fields. -/
theorem centre_eq : sineRows SchurSparse.Centre.centreData.toSchur.l
    SchurSparse.Centre.centreData.toSchur.v = rfield SchurSparse.Centre.centreData.rows :=
  sineRows_rows _

theorem centre_distinct : Distinct SchurSparse.Centre.centreData.rows := by
  have h := SchurSparse.Centre.centre_gates
  simp only [SchurSparse.SparseData.gatesOk, Bool.and_eq_true] at h
  exact distinct_of_rowsOk h.1.1.1.1.2

/-- The centre lies in `Λ_K`. -/
theorem centre_supported : Supported fixtureLattice (sineRows
    SchurSparse.Centre.centreData.toSchur.l SchurSparse.Centre.centreData.toSchur.v) := by
  have h := centre_supportOk
  simp only [supportOk, List.all_eq_true, decide_eq_true_eq] at h
  rw [centre_eq]
  exact rfield_supported fun x hx => mem_of_module (h x hx)

/-- The centre vanishes above `|kappa| = 24`. -/
theorem centre_band : ∀ μ, 24 < ‖kappa fixtureLengths μ‖ →
    sineRows SchurSparse.Centre.centreData.toSchur.l SchurSparse.Centre.centreData.toSchur.v μ =
      0 := by
  have h := centre_bandOk
  simp only [bandOk, List.all_eq_true, decide_eq_true_eq] at h
  rw [centre_eq]
  exact rfield_band fun x hx => kappa_le_of_band (h x hx)

theorem sum_div_nat {α : Type*} (l : List α) (f : α → ℕ) (D : ℝ) :
    (l.map fun x => (f x : ℝ) / D).sum = ((l.map f).sum : ℕ) / D := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

/-- `A_σ(z) ≤ 11/10` at `σ = 1/50`. -/
theorem centre_mass : normRho (1 / 50) fixtureLengths (sineRows
    SchurSparse.Centre.centreData.toSchur.l SchurSparse.Centre.centreData.toSchur.v) ≤ 11 / 10 := by
  set S := SchurSparse.Centre.centreData
  have hg := SchurSparse.Centre.centre_gates
  simp only [SchurSparse.SparseData.gatesOk, Bool.and_eq_true] at hg
  have hr := hg.1.1.1.2
  simp only [rootsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨hlen, each⟩, -⟩ := hr
  have hm := centre_massOk
  simp only [massOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
  obtain ⟨hx1, hsum⟩ := hm
  rw [centre_eq, normRho_rfield centre_distinct]
  have hz : (S.rows.map fun x => weight (1 / 50) fixtureLengths x.1.mode * ‖vecC x.2.vec‖).sum =
      ((S.rows.zip S.roots).map fun x =>
        weight (1 / 50) fixtureLengths x.1.1.mode * ‖vecC x.1.2.vec‖).sum := by
    conv_lhs => rw [← List.map_fst_zip (l₂ := S.roots) (le_of_eq hlen.symm)]
    rw [List.map_map]
    rfl
  have hD : (0 : ℝ) < wD := by norm_num [wD]
  rw [hz]
  refine (List.sum_le_sum (g := fun x => (upNat (expUp (xOf x.1.1) * x.2.2) wD : ℝ) / wD)
    fun x hx => ?_).trans ?_
  · obtain ⟨-, -, hu0, hu⟩ := each x hx
    have hx0 : (0 : ℚ) ≤ xOf x.1.1 := by
      have : (0 : ℝ) ≤ (xOf x.1.1 : ℝ) := by
        rw [xOf, Rat.cast_mul]
        exact mul_nonneg (by norm_num [sigB]) (qUp_nonneg _)
      exact_mod_cast this
    have hw : weight (1 / 50) fixtureLengths x.1.1.mode ≤ (expUp (xOf x.1.1) : ℝ) := by
      refine (Real.exp_le_exp.2 ?_).trans (expUp_spec hx0 (hx1 x hx))
      rw [xOf, Rat.cast_mul, show ((sigB : ℚ) : ℝ) = 1 / 50 by norm_num [sigB], mode_eq]
      exact mul_le_mul_of_nonneg_left (qUp_spec _) (by norm_num)
    have hv : ‖vecC x.1.2.vec‖ ≤ (x.2.2 : ℝ) := by
      rw [norm_vecC_vec]
      have hu' : (qsq x.1.2 : ℝ) ≤ (x.2.2 : ℝ) ^ 2 := by exact_mod_cast hu
      exact (Real.sqrt_le_sqrt hu').trans_eq (Real.sqrt_sq (by exact_mod_cast hu0))
    have hU := upNat_spec (expUp (xOf x.1.1) * x.2.2) (D := wD) (by norm_num [wD])
    push_cast at hU
    exact (mul_le_mul hw hv (norm_nonneg _) ((weight_pos _ _ _).le.trans hw)).trans hU
  · rw [sum_div_nat, div_le_iff₀ hD]
    have : ((massSum S.rows S.roots : ℚ) : ℝ) ≤ ((11 / 10 * (wD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hsum
    push_cast at this
    exact this

/-! ### The record's fields above `32` -/

theorem sfield_band {R : BRecord} (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (A : ℕ → ℕ → ℝ) : ∀ μ, 32 < ‖kappa fixtureLengths μ‖ → R.sfield A μ = 0 := by
  intro μ hμ
  refine R.sfield_finite A μ fun hm => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
  linarith [R.kappa_sig_le hNv (Finset.mem_range.1 hi)]

theorem curve_band {R : BRecord} (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32)
    (t : ℝ) : ∀ μ, 32 < ‖kappa fixtureLengths μ‖ → R.curve t μ = 0 := by
  intro μ hμ
  unfold curve
  split_ifs
  · rfl
  · exact sfield_band hNv _ μ hμ

/-- The residual of the centre against the datum of the record vanishes above `100`. -/
theorem residual_high {R : BRecord}
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32) :
    highPart fixtureLengths 100 (residual (1 / 20) fixtureLengths
      (viscous (1 / 20) fixtureLengths (R.control 0 0)) (sineRows
        SchurSparse.Centre.centreData.toSchur.l SchurSparse.Centre.centreData.toSchur.v)) = 0 := by
  funext μ
  simp only [highPart, Pi.zero_apply]
  split_ifs with h
  · rfl
  · have hμ : 100 < ‖kappa fixtureLengths μ‖ := not_le.1 h
    have hz := centre_band μ (by linarith)
    have hB : B fixtureLengths (sineRows SchurSparse.Centre.centreData.toSchur.l
        SchurSparse.Centre.centreData.toSchur.v) (sineRows SchurSparse.Centre.centreData.toSchur.l
          SchurSparse.Centre.centreData.toSchur.v) μ = 0 :=
      ChildTail.B_eq_zero_of_low (A := 24) (C := 24) centre_band centre_band (by linarith)
    have hg : R.control 0 0 μ = 0 := sfield_band hNv _ μ (by linarith)
    simp only [EnergyIdentity.residual, viscous, Pi.add_apply, Pi.sub_apply, hz, hB, hg, smul_zero,
      add_zero, sub_zero]

/-- The residual tail of the centre at `N = 100` vanishes. -/
theorem residual_tail {R : BRecord}
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32) :
    residualTail (1 / 20) (1 / 50) fixtureLengths 100 (residual (1 / 20) fixtureLengths
      (viscous (1 / 20) fixtureLengths (R.control 0 0)) (sineRows
        SchurSparse.Centre.centreData.toSchur.l SchurSparse.Centre.centreData.toSchur.v)) = 0 := by
  rw [residualTail, residual_high hNv]
  simp

/-- The endpoint mismatch vanishes above `100`. -/
theorem endpoint_high {R : BRecord}
    (hNv : ∀ r < R.R, ‖kappa fixtureLengths (toMode (R.row r))‖ ≤ 32) :
    highPart fixtureLengths 100 (R.curve R.span - sineRows
      SchurSparse.Centre.centreData.toSchur.l SchurSparse.Centre.centreData.toSchur.v) = 0 := by
  funext μ
  simp only [highPart, Pi.zero_apply]
  split_ifs with h
  · rfl
  · have hμ : 100 < ‖kappa fixtureLengths μ‖ := not_le.1 h
    rw [Pi.sub_apply, curve_band hNv _ μ (by linarith), centre_band μ (by linarith), sub_zero]

/-! ### The endpoint -/

/-- The last stop of a tiling. -/
def lastStop : ℕ → List Anchor → ℕ
  | n, [] => n
  | _, A :: as => lastStop A.stop as

theorem tiles_last {C : ℕ} : ∀ {as : List Anchor} {n : ℕ}, tiles C n as = true → C = lastStop n as
  | [], n, h => by simp only [tiles, beq_iff_eq] at h; exact h.symm
  | A :: as, _, h => by
    simp only [tiles, Bool.and_eq_true] at h
    show C = lastStop A.stop as
    exact tiles_last h.2

/-- The decay anchors stop at `800`. -/
theorem decay_last : lastStop 0 (decayAnchors.map Prod.fst) = 800 := by decide

/-- The verdicts of the first and last decay anchors. -/
theorem decay_ends {R : BRecord} (h : decayVerdicts R = true) :
    anchorVerdict R 0 SchurSparse.Decay.anchor0Data = true ∧
      anchorVerdict R 800 SchurSparse.Decay.anchor800Data = true := by
  simp only [decayVerdicts, decayAnchors, List.all_cons, List.all_nil, Bool.and_eq_true] at h
  exact ⟨h.1, h.2.2.2.2.2.2.2.2.1⟩

theorem centreOk_of_verdict {R : BRecord} {b : ℕ} {S : SchurSparse.SparseData}
    (h : anchorVerdict R b S = true) : centreOk R b S.rows = true := by
  simp only [anchorVerdict, Bool.and_eq_true] at h
  exact h.2

/-- On the support-32 record the curve ends at the anchor centre of boundary `800`. -/
theorem curve_end {R : BRecord} {F : Frame} (hF : buildFrame R = some F)
    (h_defect : checkAll F = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true) :
    R.curve R.span = rfield SchurSparse.Decay.anchor800Data.rows := by
  obtain ⟨hh, -, -, -⟩ := frame_record hF h_defect
  obtain ⟨lk, H⟩ := frame_facts hF
  have ht := ((checkAnchors_iff F _).1 h_anchors).1
  rw [H.record] at ht
  have hC : R.cells = 800 := (tiles_last ht).trans decay_last
  have hspan : R.span = R.τ (799 + 1) := by simp [BRecord.τ, BRecord.span, hC]
  have hc : 799 < R.cells := by omega
  have hj : R.control 800 0 = R.control 799 6 := by
    show R.sfield (R.amp (799 + 1) 0) = R.sfield (R.amp 799 6)
    rw [R.amp_join]
  rw [hspan, R.curve_eq hh hc ⟨R.tau_mono hh 799, le_rfl⟩, R.coord_succ hh, poly_one, ← hj, rfield,
    ← sineRows_rows, sineRows_eq_control (centreOk_of_verdict (decay_ends h_decay).2)]

/-- The anchor centre of boundary `0` is the datum's control. -/
theorem datum_eq {R : BRecord} (h_decay : decayVerdicts R = true) :
    R.control 0 0 = rfield SchurSparse.Decay.anchor0Data.rows := by
  rw [rfield, ← sineRows_rows, sineRows_eq_control (centreOk_of_verdict (decay_ends h_decay).1)]

theorem distinct_of_sorted {D : List (SchurReplay.Z3 × Q3)} (hs : strict Prod.fst D = true)
    (hp : D.all (fun d => pos3 d.1) = true) : Distinct D := by
  have pw := strict_pairwise Prod.fst D hs
  simp only [List.all_eq_true] at hp
  refine ⟨fun x hx h0 => ?_, ?_⟩
  · have := (pos3_iff x.1).1 (hp x hx)
    rw [h0, SchurReplay.Z3.mode_zero] at this
    simp [Positive] at this
  · rw [List.pairwise_map]
    refine pw.imp_of_mem fun {a b} ha hb hab => ⟨lt3_ne hab, fun e => ?_⟩
    have pa := (pos3_iff a.1).1 (hp a ha)
    have pb := (pos3_iff b.1).1 (hp b hb)
    rw [e, SchurReplay.Z3.mode_neg] at pa
    exact not_positive_neg pb pa

/-- `mismatchOk xs ys J` bounds the energy of `F(xs) - F(ys)` by `J`. -/
theorem energy_le_of_mismatchOk {xs ys : List (SchurReplay.Z3 × Q3)} {J : ℚ}
    (h : mismatchOk xs ys J = true) : energy (rfield xs - rfield ys) ≤ J := by
  simp only [mismatchOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hp⟩, hsum⟩ := h
  set D := diffRows (xs.length + ys.length) xs ys
  rw [← rfield_diffRows (xs.length + ys.length), energy_rfield (distinct_of_sorted hs hp)]
  have hD : (0 : ℝ) < wD := by norm_num [wD]
  refine (List.sum_le_sum (g := fun x => (upNat (qsq x.2) wD : ℝ) / wD / 2) fun x _ => ?_).trans ?_
  · have := upNat_spec (qsq x.2) (D := wD) (by norm_num [wD])
    linarith
  · have e : (D.map fun x => (upNat (qsq x.2) wD : ℝ) / wD / 2).sum =
        (D.map fun x => (upNat (qsq x.2) wD : ℝ) / (2 * wD)).sum := by
      congr 1
      exact List.map_congr_left fun x _ => by rw [div_div, mul_comm]
    rw [e, sum_div_nat, div_le_iff₀ (by positivity)]
    have : ((gapSum D : ℚ) : ℝ) ≤ ((2 * J * (wD : ℚ) : ℚ) : ℝ) := by exact_mod_cast hsum
    push_cast at this
    simp only [gapSum] at this
    linarith

/-- `√E(v(b) - z) ≤ j/√30`, `j = 1/2500`: the centre against the curve at `b = C h`. -/
theorem centre_mismatch {R : BRecord} {F : Frame} (hF : buildFrame R = some F)
    (h_defect : checkAll F = true)
    (h_anchors : checkAnchors F (decayAnchors.map Prod.fst) = true)
    (h_decay : decayVerdicts R = true) :
    Real.sqrt (energy (R.curve R.span - sineRows SchurSparse.Centre.centreData.toSchur.l
      SchurSparse.Centre.centreData.toSchur.v)) ≤ 1 / 2500 / Real.sqrt 30 := by
  rw [curve_end hF h_defect h_anchors h_decay, centre_eq]
  have h := energy_le_of_mismatchOk centre_mismatchOk
  rw [show (1 : ℝ) / 2500 / Real.sqrt 30 = Real.sqrt ((1 / 2500) ^ 2 / 30) by
    rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]]
  refine Real.sqrt_le_sqrt (h.trans_eq ?_)
  norm_num

end Navier.Stokes3Analytic.CentreFacts

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_supportOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_supportOk

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_bandOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_bandOk

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_massOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_massOk

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_mismatchOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_mismatchOk

/-- info: 'Navier.Stokes3Analytic.CentreFacts.mem_of_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.mem_of_module

/-- info: 'Navier.Stokes3Analytic.CentreFacts.rfield_diffRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.rfield_diffRows

/-- info: 'Navier.Stokes3Analytic.CentreFacts.tsum_rfield' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.tsum_rfield

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_supported

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_band

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_mass

/-- info: 'Navier.Stokes3Analytic.CentreFacts.residual_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.residual_high

/-- info: 'Navier.Stokes3Analytic.CentreFacts.residual_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.residual_tail

/-- info: 'Navier.Stokes3Analytic.CentreFacts.endpoint_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.endpoint_high

/-- info: 'Navier.Stokes3Analytic.CentreFacts.curve_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.curve_end

/-- info: 'Navier.Stokes3Analytic.CentreFacts.datum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.datum_eq

/-- info: 'Navier.Stokes3Analytic.CentreFacts.energy_le_of_mismatchOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.energy_le_of_mismatchOk

/-- info: 'Navier.Stokes3Analytic.CentreFacts.centre_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.CentreFacts.centre_mismatch
