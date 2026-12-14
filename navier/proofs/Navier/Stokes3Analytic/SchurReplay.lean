import Navier.Stokes3Analytic.EnergyBasis
import Navier.Stokes3Analytic.SchurSparseDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-! Kernel replay of a signed Schur witness.

`SchurData` is the record that `src/cartesian/stokes3/certificate/energy/lean.rs` emits: the wave
scale `D`, `c`, the scalars `nu`, `alpha`, `H*`, `d`, `N`, the integer thresholds `F_hi`, `F_lo`
and the enumeration box, the translated sine rows `(l, v)` with upper roots of `|n(l)|^2` and
`|v|^2`, the low representatives, the signed high columns and, per parity sector, the witness rows
`(E_i, c_i)` with `C_ik = c_ik 2^E_i`. Nothing in it is believed. `verifySchur` decides every
hypothesis of `coercive_of_sineRows_leray` on the fixture torus: `Scaled`, the tail and gap,
`Admitted`, divergence, the `H₀` bound through `pi_hi` and the roots, completeness by enumerating
the box with the membership test `7 ∣ adj K t`, the high columns through
`crossColumns_eq_filter`, and positive semidefiniteness of the Schur matrix by the enclosure of
`a pi^2 + b pi + e` on `[pi_lo, pi_hi]` and Gershgorin dominance of the residual against the exact
`2 C Cᵀ` of the block-diagonal witness. The coefficient matrices are recomputed: `sEval` and
`pEval` evaluate `strainQ` and `projCrossQ` on triples, zero off the neighbours of a pair
(`sEval_eq`, `pEval_eq`), and `viscousQ`, `gramQ` are the definitions themselves. The factor `2`:
every Lean matrix is twice the Rust one, so the Rust witness `C` of `M_rust - C Cᵀ` is checked as
`M_lean - 2 C Cᵀ`. `2 C Cᵀ` is computed exactly by column packing (`packs`, `accum`, `cdotPk_eq`):
column `t` offset by `o = max |c|` is one natural number in base `X = 2^B > 2 n o^2`, and each
entry of a row is one digit of two scalar combinations. `verifySchur_sound` holds for all data.
`tiny` is a one-pair instance without rows: the zero witness passes and a witness entry of `1000`
fails, both by `decide +kernel`; the elaborator's `decide` gets stuck in the rational
arithmetic. -/

namespace Navier.Stokes3Analytic.SchurReplay

open Bilinear Lattice Energy EnergyBasis Matrix

/-! ### Integer triples -/

/-- The mode of a triple. -/
def Z3.mode (t : Z3) : Mode := ![t.1, t.2.1, t.2.2]

/-- The vector of a triple. -/
def Q3.vec (q : Q3) : Fin 3 → ℚ := ![q.1, q.2.1, q.2.2]

theorem Z3.mode_apply (t : Z3) : t.mode 0 = t.1 ∧ t.mode 1 = t.2.1 ∧ t.mode 2 = t.2.2 :=
  ⟨rfl, rfl, rfl⟩

theorem Z3.mode_injective : Function.Injective Z3.mode := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Z3.mode, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rw [h0, h1, h2]

theorem Z3.mode_inj {a b : Z3} : a.mode = b.mode ↔ a = b := Z3.mode_injective.eq_iff

theorem Z3.mode_neg (t : Z3) : (-t).mode = -t.mode := by
  funext i
  fin_cases i <;> rfl

theorem Z3.mode_add (a b : Z3) : (a + b).mode = a.mode + b.mode := by
  funext i
  fin_cases i <;> rfl

theorem Z3.mode_sub (a b : Z3) : (a - b).mode = a.mode - b.mode := by
  funext i
  fin_cases i <;> rfl

theorem Z3.mode_zero : (0 : Z3).mode = 0 := by
  funext i
  fin_cases i <;> rfl

theorem Z3.mode_eq_zero {t : Z3} : t.mode = 0 ↔ t = 0 := by
  rw [← Z3.mode_zero, Z3.mode_inj]

theorem wave_mode (c t : Z3) : wave c.mode t.mode = (c * t).mode := by
  funext i
  fin_cases i <;> rfl

theorem dotZ_mode (a b : Z3) : dotZ a.mode b.mode = dot3 a b := by
  simp [dotZ, dot3, Fin.sum_univ_three, Z3.mode]

theorem normSq_mode (a : Z3) : normSq a.mode = dot3 a a := dotZ_mode a a

theorem dotQ_mode (a : Z3) (q : Q3) : dotQ (toQ a.mode) q.vec = qdot a q := by
  simp [dotQ, qdot, toQ, Fin.sum_univ_three, Z3.mode, Q3.vec]

theorem dotQ_vec (q : Q3) : dotQ q.vec q.vec = qsq q := by
  simp [dotQ, qsq, Fin.sum_univ_three, Q3.vec]

/-- The representative of a triple. -/
def repT (t : Z3) : Z3 := if Positive t.mode then t else -t

theorem repT_mode (t : Z3) : (repT t).mode = rep t.mode := by
  unfold repT rep
  split_ifs <;> simp [Z3.mode_neg]

theorem mem_ints {B : ℕ} {x : ℤ} (lo : -(B : ℤ) ≤ x) (hi : x ≤ B) : x ∈ ints B := by
  refine List.mem_map.mpr ⟨(x + B).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

theorem module_of_mem {t : Z3} (member : t.mode ∈ fixtureLattice) : Module t := by
  obtain ⟨m, hm⟩ := mem_latticeOf.mp member
  have e : ∀ i, t.mode i = ∑ j, fixtureK i j * m j := fun i => by rw [← hm]; rfl
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  simp only [Z3.mode, fixtureK, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.vecHead] at h0 h1 h2
  refine ⟨⟨m 0, ?_⟩, ⟨m 1, ?_⟩, ⟨m 2, ?_⟩⟩ <;> linarith

/-! ### The pinned `pi` -/

theorem piLo_lt : (piLo : ℝ) < Real.pi := by
  have := Real.pi_gt_d20
  rw [piLo]
  push_cast
  norm_num at this ⊢
  linarith

theorem lt_piHi : Real.pi < (piHi : ℝ) := by
  have := Real.pi_lt_d20
  rw [piHi]
  push_cast
  norm_num at this ⊢
  linarith

theorem piLo_nonneg : (0 : ℝ) ≤ piLo := by
  rw [piLo]
  positivity

/-! ### The data -/

namespace SchurData

variable (S : SchurData)

/-- The wave scale `c`. -/
def cv : Fin 3 → ℤ := S.c.mode

/-- Row frequencies. -/
def l (j : Fin S.rows.length) : Mode := (S.rows.get j).1.mode

/-- Row amplitudes. -/
def v (j : Fin S.rows.length) : Fin 3 → ℚ := (S.rows.get j).2.vec

/-- Low representatives. -/
def rp (p : Fin S.reps.length) : Mode := (S.reps.get p).mode

/-- The high columns. -/
def T : Finset Mode := (S.columns.map Z3.mode).toFinset

/-- `|n(t)|^2`. -/
def nsq (t : Z3) : ℤ := dot3 (S.c * t) (S.c * t)

/-- The four `±p ± m` of a low triple `p` and each row frequency `m`. -/
def cands (p : Z3) : List Z3 := S.rows.flatMap fun r => [p + r.1, p - r.1, -p + r.1, -p - r.1]

end SchurData

/-! ### Cheap gates -/

open SchurData

/-- Wave scale, viscosity, cutoff, level, tail, gap and the integer thresholds. -/
def scalarsOk (S : SchurData) : Bool :=
  decide (0 < S.D ∧ S.c.1 * 2 = 2 * (S.D : ℤ) ∧ S.c.2.1 * 3 = 2 * (S.D : ℤ) ∧
    S.c.2.2 * 5 = 2 * (S.D : ℤ) ∧ 0 ≤ S.ν ∧ 0 ≤ S.N ∧ 0 < S.α ∧
    S.d ≤ S.ν * S.N ^ 2 - S.Hs / 2 ∧ S.α < S.d ∧ 0 ≤ S.Fhi ∧
    (S.Fhi : ℚ) * piHi ^ 2 ≤ ((S.D : ℚ) * S.N) ^ 2 ∧
    ((S.D : ℚ) * S.N) ^ 2 < ((S.Flo : ℚ) + 1) * piLo ^ 2)

/-- Nonzero canonical distinct representatives. -/
def repsOk (S : SchurData) : Bool :=
  S.reps.all (fun t => decide (t ≠ 0 ∧ Positive t.mode)) && decide S.reps.Nodup

/-- Nonzero solenoidal rows, distinct up to sign. -/
def rowsOk (S : SchurData) : Bool :=
  S.rows.all (fun r => decide (r.1 ≠ 0 ∧ qdot (S.c * r.1) r.2 = 0)) &&
    decide ((S.rows.map Prod.fst).Pairwise fun a b => a ≠ b ∧ a ≠ -b)

/-- Upper roots and `pi_hi / D sum_j s_j u_j ≤ H*`. -/
def rootsOk (S : SchurData) : Bool :=
  decide (S.roots.length = S.rows.length) &&
    (S.rows.zip S.roots).all (fun x => decide (0 ≤ x.2.1 ∧ (S.nsq x.1.1 : ℚ) ≤ x.2.1 ^ 2 ∧
      0 ≤ x.2.2 ∧ qsq x.1.2 ≤ x.2.2 ^ 2)) &&
    decide (piHi / S.D * (S.roots.map fun s => s.1 * s.2).sum ≤ S.Hs)

/-- Every nonzero module point of the box with `|n|^2 ≤ F_lo` has its representative among
`reps`, and the box holds every such point. -/
def completeOk (S : SchurData) : Bool :=
  decide (S.Flo < S.c.1 ^ 2 * ((S.box.1 : ℤ) + 1) ^ 2 ∧
    S.Flo < S.c.2.1 ^ 2 * ((S.box.2.1 : ℤ) + 1) ^ 2 ∧
    S.Flo < S.c.2.2 ^ 2 * ((S.box.2.2 : ℤ) + 1) ^ 2) &&
  (ints S.box.1).all fun x => (ints S.box.2.1).all fun y => (ints S.box.2.2).all fun z =>
    decide (Module (x, y, z) → (x, y, z) ≠ 0 → S.nsq (x, y, z) ≤ S.Flo →
      repT (x, y, z) ∈ S.reps)

/-- The high columns: every reachable mode is low (`≤ F_hi`) or high (`> F_lo`), every high
one is listed, every listed one is high and reachable, and the list has no repeats. -/
def columnsOk (S : SchurData) : Bool :=
  S.reps.all (fun p => (S.cands p).all fun q =>
    decide ((S.nsq q ≤ S.Fhi ∨ S.Flo < S.nsq q) ∧ (S.Flo < S.nsq q → q ∈ S.columns))) &&
  S.columns.all (fun q => decide (S.Flo < S.nsq q) && S.reps.any fun p => decide (q ∈ S.cands p)) &&
  decide S.columns.Nodup


/-! ### Soundness of the cheap gates -/

section Gates

variable {S : SchurData}

theorem getD_of_lt {α : Type*} (l : List α) (x : α) {i : ℕ} (h : i < l.length) :
    l.getD i x = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem sum_fin_getD {α : Type*} (l : List α) (x : α) (f : α → ℝ) {n : ℕ} (hn : l.length = n) :
    ∑ j : Fin n, f (l.getD j x) = (l.map f).sum := by
  subst hn
  simp [Fin.sum_univ_fun_getElem]

theorem scalars_of (h : scalarsOk S = true) :
    0 < S.D ∧ S.c.1 * 2 = 2 * (S.D : ℤ) ∧ S.c.2.1 * 3 = 2 * (S.D : ℤ) ∧
    S.c.2.2 * 5 = 2 * (S.D : ℤ) ∧ 0 ≤ S.ν ∧ 0 ≤ S.N ∧ 0 < S.α ∧
    S.d ≤ S.ν * S.N ^ 2 - S.Hs / 2 ∧ S.α < S.d ∧ 0 ≤ S.Fhi ∧
    (S.Fhi : ℚ) * piHi ^ 2 ≤ ((S.D : ℚ) * S.N) ^ 2 ∧
    ((S.D : ℚ) * S.N) ^ 2 < ((S.Flo : ℚ) + 1) * piLo ^ 2 := by
  simpa [scalarsOk] using h

theorem scaled_of (h : scalarsOk S = true) : Scaled fixtureLengths S.D S.cv := by
  obtain ⟨hD, h1, h2, h3, -⟩ := scalars_of h
  refine ⟨hD, fun a => ?_⟩
  fin_cases a
  · have : ((S.c.1 * 2 : ℤ) : ℝ) = ((2 * (S.D : ℤ) : ℤ) : ℝ) := by rw [h1]
    push_cast at this
    simpa [SchurData.cv, Z3.mode, fixtureLengths] using this
  · have : ((S.c.2.1 * 3 : ℤ) : ℝ) = ((2 * (S.D : ℤ) : ℤ) : ℝ) := by rw [h2]
    push_cast at this
    simpa [SchurData.cv, Z3.mode, fixtureLengths] using this
  · have : ((S.c.2.2 * 5 : ℤ) : ℝ) = ((2 * (S.D : ℤ) : ℤ) : ℝ) := by rw [h3]
    push_cast at this
    simpa [SchurData.cv, Z3.mode, fixtureLengths] using this

/-- `F_hi pi^2 ≤ (D N)^2`. -/
theorem low_of (h : scalarsOk S = true) :
    ((S.Fhi : ℤ) : ℝ) * Real.pi ^ 2 ≤ ((S.D : ℝ) * (S.N : ℝ)) ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hF, hlo, -⟩ := scalars_of h
  have hq : ((S.Fhi : ℚ) : ℝ) * (piHi : ℝ) ^ 2 ≤ (((S.D : ℚ) * S.N : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast hlo
  have hF' : (0 : ℝ) ≤ (S.Fhi : ℝ) := by exact_mod_cast hF
  have pi2 : Real.pi ^ 2 ≤ (piHi : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le lt_piHi.le 2
  push_cast at hq
  calc ((S.Fhi : ℤ) : ℝ) * Real.pi ^ 2 ≤ (S.Fhi : ℝ) * (piHi : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left pi2 hF'
    _ ≤ _ := hq

/-- `(D N)^2 < (F_lo + 1) pi^2`. -/
theorem high_of (h : scalarsOk S = true) :
    ((S.D : ℝ) * (S.N : ℝ)) ^ 2 < (((S.Flo : ℤ) : ℝ) + 1) * Real.pi ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hhi⟩ := scalars_of h
  have hq : (((S.D : ℚ) * S.N : ℚ) : ℝ) ^ 2 < (((S.Flo : ℚ) + 1 : ℚ) : ℝ) * (piLo : ℝ) ^ 2 := by
    exact_mod_cast hhi
  push_cast at hq
  have pos : (0 : ℝ) < (S.Flo : ℝ) + 1 := by
    by_contra! neg
    have : ((S.Flo : ℝ) + 1) * (piLo : ℝ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg _)
    nlinarith [sq_nonneg ((S.D : ℝ) * (S.N : ℝ))]
  have pi2 : (piLo : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ piLo_nonneg piLo_lt.le 2
  calc _ < ((S.Flo : ℝ) + 1) * (piLo : ℝ) ^ 2 := hq
    _ ≤ _ := mul_le_mul_of_nonneg_left pi2 pos.le

theorem admitted_of (h : repsOk S = true) : Admitted S.rp := by
  simp only [repsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨each, nodup⟩ := h
  refine ⟨fun p => ?_, fun p => ?_, fun p q e => ?_⟩
  · rw [SchurData.rp, Ne, Z3.mode_eq_zero]
    exact (each _ (List.get_mem _ _)).1
  · rw [SchurData.rp, rep, if_pos (each _ (List.get_mem _ _)).2]
  · exact (nodup.get_inj_iff).mp (Z3.mode_injective e)

theorem nsq_mode (t : Z3) : normSq (wave S.cv t.mode) = S.nsq t := by
  rw [SchurData.cv, wave_mode, normSq_mode, SchurData.nsq]

theorem divergence_of (h : rowsOk S = true) :
    ∀ j, dotQ (toQ (wave S.cv (S.l j))) (S.v j) = 0 := by
  simp only [rowsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro j
  rw [SchurData.l, SchurData.v, SchurData.cv, wave_mode, dotQ_mode]
  exact (h.1 _ (List.get_mem _ _)).2

theorem rows_nonzero (h : rowsOk S = true) : ∀ j, S.l j ≠ 0 := by
  simp only [rowsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro j
  rw [SchurData.l, Ne, Z3.mode_eq_zero]
  exact (h.1 _ (List.get_mem _ _)).1

theorem rows_distinct (h : rowsOk S = true) :
    ∀ j j', j ≠ j' → S.l j ≠ S.l j' ∧ S.l j ≠ -S.l j' := by
  simp only [rowsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have pw := h.2
  intro j j' hj
  have key : ∀ a b : Fin S.rows.length, a < b →
      (S.rows.get a).1 ≠ (S.rows.get b).1 ∧ (S.rows.get a).1 ≠ -(S.rows.get b).1 := by
    intro a b hab
    have := List.pairwise_iff_getElem.mp pw a b (by simp) (by simp) hab
    simpa using this
  rw [SchurData.l, SchurData.l, Ne, Z3.mode_inj, Ne, ← Z3.mode_neg, Z3.mode_inj]
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact key j j' hlt
  · obtain ⟨a, b⟩ := key j' j hgt
    refine ⟨fun e => a e.symm, fun e => b ?_⟩
    rw [e, neg_neg]

theorem bound_of (hs : scalarsOk S = true) (hr : rowsOk S = true) (h : rootsOk S = true) :
    H 0 fixtureLengths (sineRows S.l S.v) ≤ S.Hs := by
  have scaled := scaled_of hs
  rw [H_sineRows scaled S.v (rows_nonzero hr) (rows_distinct hr)]
  simp only [rootsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨len, each⟩, total⟩ := h
  have term : ∀ j : Fin S.rows.length,
      √(normSq (wave S.cv (S.l j)) : ℝ) * √(dotQ (S.v j) (S.v j) : ℝ) ≤
        (((S.roots.getD j (0, 0)).1 * (S.roots.getD j (0, 0)).2 : ℚ) : ℝ) := by
    intro j
    have hj : j.1 < (S.rows.zip S.roots).length := by simp [len]
    have mem := each _ (List.getElem_mem hj)
    simp only [List.getElem_zip] at mem
    obtain ⟨s0, s1, u0, u1⟩ := mem
    have e : S.roots.getD j (0, 0) = S.roots[j.1]'(by rw [len]; exact j.2) :=
      getD_of_lt _ _ _
    rw [e]
    push_cast
    have a : √(normSq (wave S.cv (S.l j)) : ℝ) ≤ ((S.roots[j.1]'(by rw [len]; exact j.2)).1 : ℝ) := by
      rw [Real.sqrt_le_left (by exact_mod_cast s0)]
      rw [SchurData.l, nsq_mode]
      exact_mod_cast s1
    have b : √(dotQ (S.v j) (S.v j) : ℝ) ≤ ((S.roots[j.1]'(by rw [len]; exact j.2)).2 : ℝ) := by
      rw [Real.sqrt_le_left (by exact_mod_cast u0)]
      rw [SchurData.v, dotQ_vec]
      have : ((S.rows.get j).2 : Q3) = (S.rows[j.1]).2 := rfl
      rw [this]
      exact_mod_cast u1
    exact mul_le_mul a b (Real.sqrt_nonneg _) (by exact_mod_cast s0)
  have sum_le : ∑ j : Fin S.rows.length,
      √(normSq (wave S.cv (S.l j)) : ℝ) * √(dotQ (S.v j) (S.v j) : ℝ) ≤
        (((S.roots.map fun s => s.1 * s.2).sum : ℚ) : ℝ) := by
    refine (Finset.sum_le_sum fun j _ => term j).trans (le_of_eq ?_)
    rw [Rat.cast_list_sum, List.map_map]
    exact sum_fin_getD S.roots (0, 0) (fun s => ((s.1 * s.2 : ℚ) : ℝ)) len
  have hD : (0 : ℝ) < S.D := by exact_mod_cast scaled.1
  have nonneg : 0 ≤ ∑ j : Fin S.rows.length,
      √(normSq (wave S.cv (S.l j)) : ℝ) * √(dotQ (S.v j) (S.v j) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have htotal : ((piHi / S.D * (S.roots.map fun s => s.1 * s.2).sum : ℚ) : ℝ) ≤ (S.Hs : ℝ) := by
    exact_mod_cast total
  push_cast at htotal
  calc Real.pi / (S.D : ℕ) * _ ≤ (piHi : ℝ) / S.D *
        (((S.roots.map fun s => s.1 * s.2).sum : ℚ) : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right lt_piHi.le hD.le) sum_le nonneg
          (div_nonneg (by have := piLo_nonneg; linarith [piLo_lt, lt_piHi]) hD.le)
    _ ≤ _ := by simpa using htotal

theorem mode_triple (m : Mode) : Z3.mode (m 0, m 1, m 2) = m := by
  funext i
  fin_cases i <;> rfl

theorem nsq_eq (t : Z3) : S.nsq t = (S.c.1 * t.1) ^ 2 + (S.c.2.1 * t.2.1) ^ 2 + (S.c.2.2 * t.2.2) ^ 2 := by
  simp only [SchurData.nsq, dot3, Prod.fst_mul, Prod.snd_mul]
  ring

theorem box_of {c x : ℤ} {B : ℕ} {F : ℤ} (small : (c * x) ^ 2 ≤ F) (box : F < c ^ 2 * ((B : ℤ) + 1) ^ 2) :
    -(B : ℤ) ≤ x ∧ x ≤ B := by
  have h : c ^ 2 * x ^ 2 < c ^ 2 * ((B : ℤ) + 1) ^ 2 := by nlinarith
  have hc : 0 < c ^ 2 := by
    rcases (sq_nonneg c).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h
  have hx : x ^ 2 < ((B : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left h hc.le
  constructor <;> nlinarith [sq_nonneg (x + B + 1), sq_nonneg (x - B - 1)]

theorem complete_of (hs : scalarsOk S = true) (h : completeOk S = true) :
    ∀ m ∈ fixtureLattice, m ≠ 0 → ‖kappa fixtureLengths m‖ ≤ (S.N : ℝ) →
      ∃ p, S.rp p = rep m := by
  intro m member nonzero low
  simp only [completeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨b0, b1, b2⟩, each⟩ := h
  set t : Z3 := (m 0, m 1, m 2) with ht
  have tm : t.mode = m := mode_triple m
  have small : S.nsq t ≤ S.Flo := by
    by_contra! big
    have := lt_of_lt_normSq (scaled_of hs) (high_of hs) (l := m) (by rw [← tm, nsq_mode]; exact big)
    linarith
  have sq := nsq_eq (S := S) t
  have s0 : (S.c.1 * t.1) ^ 2 ≤ S.Flo := by nlinarith [sq_nonneg (S.c.2.1 * t.2.1), sq_nonneg (S.c.2.2 * t.2.2)]
  have s1 : (S.c.2.1 * t.2.1) ^ 2 ≤ S.Flo := by nlinarith [sq_nonneg (S.c.1 * t.1), sq_nonneg (S.c.2.2 * t.2.2)]
  have s2 : (S.c.2.2 * t.2.2) ^ 2 ≤ S.Flo := by nlinarith [sq_nonneg (S.c.1 * t.1), sq_nonneg (S.c.2.1 * t.2.1)]
  obtain ⟨l0, h0⟩ := box_of s0 b0
  obtain ⟨l1, h1⟩ := box_of s1 b1
  obtain ⟨l2, h2⟩ := box_of s2 b2
  have := each _ (mem_ints l0 h0) _ (mem_ints l1 h1) _ (mem_ints l2 h2)
    (module_of_mem (by rw [tm]; exact member))
    (fun e => nonzero (by rw [← tm, show t = 0 from e, Z3.mode_zero])) small
  obtain ⟨p, hp⟩ := List.mem_iff_get.mp this
  exact ⟨p, by rw [SchurData.rp, hp, show ((t.1, t.2.1, t.2.2) : Z3) = t from rfl, repT_mode, tm]⟩

theorem cands_mem (p : Z3) {r : Z3 × Q3} (hr : r ∈ S.rows) :
    p + r.1 ∈ S.cands p ∧ p - r.1 ∈ S.cands p ∧ -p + r.1 ∈ S.cands p ∧ -p - r.1 ∈ S.cands p := by
  simp only [SchurData.cands, List.mem_flatMap]
  exact ⟨⟨r, hr, by simp⟩, ⟨r, hr, by simp⟩, ⟨r, hr, by simp⟩, ⟨r, hr, by simp⟩⟩

/-- The reachable modes are the images of the candidates of the representatives. -/
theorem mem_crossSupport_iff {q : Mode} :
    q ∈ crossSupport (lowSupport S.rp) (centreSupport S.l) ↔
      ∃ p ∈ S.reps, ∃ t ∈ S.cands p, q = t.mode := by
  constructor
  · intro hq
    simp only [crossSupport, lowSupport, centreSupport, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩ <;>
      rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hb with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      refine ⟨S.reps.get i, List.get_mem _ _, ?_⟩ <;>
      have c := cands_mem (S := S) (S.reps.get i) (List.get_mem S.rows j) <;>
      simp only [SchurData.rp, SchurData.l] at e <;>
      first
        | (refine ⟨_, c.1, ?_⟩; rw [← e, Z3.mode_add]; first | done | abel1)
        | (refine ⟨_, c.2.1, ?_⟩; rw [← e, Z3.mode_sub]; first | done | abel1)
        | (refine ⟨_, c.2.2.1, ?_⟩; rw [← e, Z3.mode_add, Z3.mode_neg]; first | done | abel1)
        | (refine ⟨_, c.2.2.2, ?_⟩; rw [← e, Z3.mode_sub, Z3.mode_neg]; first | done | abel1)
  · rintro ⟨p, hp, t, ht, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    simp only [SchurData.cands, List.mem_flatMap] at ht
    obtain ⟨r, hr, ht⟩ := ht
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
    have hi := (Finset.mem_union_left _ (Finset.mem_image_of_mem S.rp (Finset.mem_univ i)) :
      S.rp i ∈ lowSupport S.rp)
    have hi' := (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p => -S.rp p)
      (Finset.mem_univ i)) : -S.rp i ∈ lowSupport S.rp)
    have hj := (mem_centreSupport S.l j).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [Z3.mode_add]; exact mem_crossSupport_add hi hj
    · rw [Z3.mode_sub]; exact mem_crossSupport_sub hi hj
    · rw [Z3.mode_add, Z3.mode_neg]; exact mem_crossSupport_add hi' hj
    · rw [Z3.mode_sub, Z3.mode_neg]; exact mem_crossSupport_sub hi' hj

theorem columns_of (hs : scalarsOk S = true) (h : columnsOk S = true) :
    crossColumns fixtureLengths (S.N : ℝ) (lowSupport S.rp) (centreSupport S.l) = S.T := by
  simp only [columnsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨forward, backward⟩, nodup⟩ := h
  have cutoff : (0 : ℝ) ≤ S.N := by exact_mod_cast (scalars_of hs).2.2.2.2.2.1
  rw [crossColumns_eq_filter (scaled_of hs) cutoff (low_of hs) (high_of hs)]
  · ext q
    rw [Finset.mem_filter, mem_crossSupport_iff, SchurData.T, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨p, hp, t, ht, rfl⟩, hq⟩
      rw [nsq_mode] at hq
      exact ⟨t, (forward p hp t ht).2 hq, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨big, p, hp, hc⟩ := backward t ht
      exact ⟨⟨p, hp, t, hc, rfl⟩, by rw [nsq_mode]; exact big⟩
  · intro q hq
    obtain ⟨p, hp, t, ht, rfl⟩ := mem_crossSupport_iff.mp hq
    rw [nsq_mode]
    exact (forward p hp t ht).1

end Gates


/-! ### The coefficient matrices -/

namespace SchurData

section Coefficients

variable (S : SchurData)

/-- Coordinates of the data. -/
abbrev Ix := Index S.reps.length

/-- The representative triple of a coordinate. -/
def rT (i : Ix S) : Z3 := S.reps.get i.2.1

/-- The transverse vector of a coordinate as a triple. -/
def bT (i : Ix S) : Z3 := (vector S.cv S.rp i 0, vector S.cv S.rp i 1, vector S.cv S.rp i 2)

/-- `phase` on triples. -/
def phaseT (σ : Sector) (r x : Z3) : ℚ × ℚ :=
  if x = r then σ.phase else if x = -r then conjQ σ.phase else 0

/-- One row's strain summand, `rowStrain` on triples. -/
def rowStrainT (i j : Ix S) (t : ℚ) (m0 : Z3) (w : Q3) (x : Z3) : ℚ :=
  if gdot (phaseT i.1 (S.rT i) x) (phaseT j.1 (S.rT j) (x - m0)) = 0 then 0 else
    -t / S.D * gdot (phaseT i.1 (S.rT i) x) (phaseT j.1 (S.rT j) (x - m0)) *
      (dot3 (S.c * m0) (S.bT j) : ℚ) * qdot (S.bT i) w

/-- The strain at output mode `x`, summed over the rows. -/
def strainRow (i j : Ix S) (x : Z3) : ℚ :=
  (S.rows.map fun r => S.rowStrainT i j (-1 / 2) r.1 r.2 x + S.rowStrainT i j (1 / 2) (-r.1) r.2 x).sum

/-- `strainS` on triples. -/
def strainT (i j : Ix S) : ℚ := S.strainRow i j (S.rT i) + S.strainRow i j (-S.rT i)

/-- Whether a mode `±p ± m` of pair `p` is `±q`. -/
def hitB (p q : ℕ) : Bool :=
  (S.cands (S.reps.getD p 0)).any fun y => decide (y = S.reps.getD q 0 ∨ y = -S.reps.getD q 0)

/-- The strain neighbours of pair `p`. -/
def nbS (p : ℕ) : List ℕ := (List.range S.reps.length).filter (S.hitB p)

/-- `strainQ`, zero off the neighbours. -/
def sEval (i j : Ix S) : ℚ :=
  if decide (j.2.1.1 ∈ S.nbS i.2.1) || decide (i.2.1.1 ∈ S.nbS j.2.1) then
    (S.strainT i j + S.strainT j i) / 2 else 0

/-- One row's cross coefficient, `rowCross` on triples. -/
def rowCrossT (i : Ix S) (t : ℚ) (m0 : Z3) (w : Q3) (k : Z3) : Fin 3 → ℚ × ℚ := fun a =>
  (-t * (dot3 (S.c * m0) (S.bT i) : ℚ) * w.vec a) • phaseT i.1 (S.rT i) (k - m0) +
    (-t * qdot (S.bT i) w * ((S.c * m0).mode a : ℚ)) • phaseT i.1 (S.rT i) (k + m0)

/-- `crossField` on triples. -/
def crossT (i : Ix S) (k : Z3) : Fin 3 → ℚ × ℚ :=
  (S.rows.map fun r => S.rowCrossT i (-1 / 2) r.1 r.2 k + S.rowCrossT i (1 / 2) (-r.1) r.2 k).sum

/-- The projected cross column of `i` at the high mode `k`. -/
def colT (i : Ix S) (k : Z3) : Fin 3 → ℚ × ℚ := transversePart (S.c * k).mode (S.crossT i k)

/-- The high columns reachable from pair `p`. -/
def sp (p : ℕ) : List Z3 := S.columns.filter fun t => decide (t ∈ S.cands (S.reps.getD p 0))

/-- The cross neighbours of pair `p`: pairs sharing a reachable high column. -/
def nbP (p : ℕ) : List ℕ :=
  (List.range S.reps.length).filter fun q => (S.sp p).any fun t => decide (t ∈ S.sp q)

/-- One column's contribution to `projCrossQ`, without `1/(4 D^2)`. -/
def gT (i j : Ix S) (t : Z3) : ℚ := ∑ a, gdot (S.colT i t a) (S.colT j t a)

/-- `projCrossQ`, summed over the shared reachable columns. -/
def pEval (i j : Ix S) : ℚ :=
  if j.2.1.1 ∈ S.nbP i.2.1 then 1 / (4 * (S.D : ℚ) ^ 2) *
    ((S.sp i.2.1).map fun t => if t ∈ S.sp j.2.1 then S.gT i j t else 0).sum else 0

variable {S}

theorem rT_mode (i : Ix S) : (S.rT i).mode = S.rp i.2.1 := rfl

theorem bT_mode (i : Ix S) : (S.bT i).mode = vector S.cv S.rp i := mode_triple _

theorem getD_rT (i : Ix S) : S.reps.getD i.2.1 0 = S.rT i := getD_of_lt _ _ i.2.1.2

theorem phase_eq (i : Ix S) (x : Z3) : phase S.rp i x.mode = phaseT i.1 (S.rT i) x := by
  simp only [phase, phaseT, ← rT_mode, ← Z3.mode_neg, Z3.mode_inj]

theorem sum_rows {M : Type*} [AddCommMonoid M] (F : Z3 × Q3 → M) :
    ∑ j : Fin S.rows.length, F (S.rows.get j) = (S.rows.map F).sum := by
  simp [Fin.sum_univ_fun_getElem]

theorem dotQ_toQ_mode (a b : Z3) : dotQ (toQ a.mode) (toQ b.mode) = dot3 a b := by
  rw [dotQ_toQ, dotZ_mode]

theorem rowStrain_eq (i j : Ix S) (t : ℚ) (m0 : Z3) (w : Q3) (x : Z3) :
    rowStrain S.D S.cv (phase S.rp i) (phase S.rp j) (toQ (vector S.cv S.rp i))
      (toQ (vector S.cv S.rp j)) t m0.mode w.vec x.mode = S.rowStrainT i j t m0 w x := by
  rw [rowStrain, rowStrainT, ← Z3.mode_sub, phase_eq, phase_eq, ← bT_mode, ← bT_mode,
    SchurData.cv, wave_mode, dotQ_toQ_mode, dotQ_mode]
  split_ifs with h
  · rw [h]; ring
  · rfl

theorem strainRow_eq (i j : Ix S) (x : Z3) :
    ∑ r : Fin S.rows.length, (rowStrain S.D S.cv (phase S.rp i) (phase S.rp j)
      (toQ (vector S.cv S.rp i)) (toQ (vector S.cv S.rp j)) (-1 / 2) (S.l r) (S.v r) x.mode +
      rowStrain S.D S.cv (phase S.rp i) (phase S.rp j) (toQ (vector S.cv S.rp i))
      (toQ (vector S.cv S.rp j)) (1 / 2) (-S.l r) (S.v r) x.mode) = S.strainRow i j x := by
  rw [strainRow, ← sum_rows]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [SchurData.l, SchurData.v, ← Z3.mode_neg, rowStrain_eq, rowStrain_eq]

theorem strainS_eq (adm : Admitted S.rp) (i j : Ix S) :
    strainS S.D S.cv S.l S.v S.rp i j = S.strainT i j := by
  rw [strainS, strainField, Finset.sum_pair (neg_ne_self (adm.nonzero i.2.1)).symm, strainT,
    ← rT_mode, ← Z3.mode_neg, strainRow_eq, strainRow_eq]

theorem phaseT_off {σ : Sector} {r y : Z3} (h1 : y ≠ r) (h2 : y ≠ -r) : phaseT σ r y = 0 := by
  simp [phaseT, h1, h2]

theorem strainRow_zero (i j : Ix S) {x : Z3} (hx : x = S.rT i ∨ x = -S.rT i)
    (miss : ∀ y ∈ S.cands (S.rT i), y ≠ S.rT j ∧ y ≠ -S.rT j) : S.strainRow i j x = 0 := by
  have term : ∀ m0, x - m0 ∈ S.cands (S.rT i) → ∀ t w, S.rowStrainT i j t m0 w x = 0 := by
    intro m0 hm t w
    have := miss _ hm
    rw [rowStrainT, phaseT_off this.1 this.2]
    simp [gdot]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  have c := cands_mem (S := S) (S.rT i) hr
  rcases hx with rfl | rfl
  · rw [term _ c.2.1, term _ (by rw [sub_neg_eq_add]; exact c.1), add_zero]
  · rw [term _ c.2.2.2, term _ (by rw [sub_neg_eq_add]; exact c.2.2.1), add_zero]

theorem strainT_zero (i j : Ix S) (miss : ∀ y ∈ S.cands (S.rT i), y ≠ S.rT j ∧ y ≠ -S.rT j) :
    S.strainT i j = 0 := by
  rw [strainT, strainRow_zero i j (Or.inl rfl) miss, strainRow_zero i j (Or.inr rfl) miss,
    add_zero]

theorem miss_of (i j : Ix S) (h : ¬ (j.2.1.1 ∈ S.nbS i.2.1)) :
    ∀ y ∈ S.cands (S.rT i), y ≠ S.rT j ∧ y ≠ -S.rT j := by
  intro y hy
  simp only [nbS, List.mem_filter, List.mem_range, j.2.1.2, true_and, hitB, getD_rT,
    List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_or] at h
  exact h y hy

theorem sEval_eq (adm : Admitted S.rp) (i j : Ix S) :
    S.sEval i j = strainQ S.D S.cv S.l S.v S.rp i j := by
  rw [sEval, strainQ, Matrix.of_apply, strainS_eq adm, strainS_eq adm]
  split_ifs with h
  · rfl
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    rw [strainT_zero i j (miss_of i j h.1), strainT_zero j i (miss_of j i h.2)]
    norm_num

theorem rowCross_eq (i : Ix S) (t : ℚ) (m0 : Z3) (w : Q3) (k : Z3) :
    rowCross S.cv (phase S.rp i) (toQ (vector S.cv S.rp i)) t m0.mode w.vec k.mode =
      S.rowCrossT i t m0 w k := by
  funext a
  rw [rowCross, rowCrossT, ← Z3.mode_sub, ← Z3.mode_add, phase_eq, phase_eq, ← bT_mode,
    SchurData.cv, wave_mode, dotQ_toQ_mode, dotQ_mode]

theorem colT_eq (i : Ix S) (k : Z3) :
    transversePart (wave S.cv k.mode)
      (crossField S.cv S.l S.v (phase S.rp i) (toQ (vector S.cv S.rp i)) k.mode) = S.colT i k := by
  rw [colT, crossT, SchurData.cv, wave_mode, crossField, ← sum_rows]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [SchurData.l, SchurData.v, ← Z3.mode_neg, ← SchurData.cv, rowCross_eq, rowCross_eq]

theorem crossT_zero (i : Ix S) {k : Z3} (hk : k ∉ S.cands (S.rT i)) : S.crossT i k = 0 := by
  have off : ∀ m0, k - m0 ≠ S.rT i ∧ k - m0 ≠ -S.rT i ∧ k + m0 ≠ S.rT i ∧ k + m0 ≠ -S.rT i →
      ∀ t w, S.rowCrossT i t m0 w k = 0 := by
    rintro m0 ⟨h1, h2, h3, h4⟩ t w
    funext a
    simp [rowCrossT, phaseT_off h1 h2, phaseT_off h3 h4]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  have c := cands_mem (S := S) (S.rT i) hr
  have ne : ∀ z ∈ S.cands (S.rT i), k ≠ z := fun z hz e => hk (e ▸ hz)
  rw [off r.1, off (-r.1), add_zero]
  · refine ⟨fun e => ne _ c.2.1 ?_, fun e => ne _ c.2.2.2 ?_, fun e => ne _ c.1 ?_,
      fun e => ne _ c.2.2.1 ?_⟩ <;> rw [← e] <;> abel1
  · refine ⟨fun e => ne _ c.1 ?_, fun e => ne _ c.2.2.1 ?_, fun e => ne _ c.2.1 ?_,
      fun e => ne _ c.2.2.2 ?_⟩ <;> rw [← e] <;> abel1

theorem colT_zero (i : Ix S) {k : Z3} (hk : k ∉ S.cands (S.rT i)) : S.colT i k = 0 := by
  rw [colT, crossT_zero i hk]
  funext a
  simp [transversePart]

theorem gT_zero_left (i j : Ix S) {k : Z3} (hk : k ∉ S.cands (S.rT i)) : S.gT i j k = 0 := by
  simp [gT, colT_zero i hk, gdot]

theorem gT_zero_right (i j : Ix S) {k : Z3} (hk : k ∉ S.cands (S.rT j)) : S.gT i j k = 0 := by
  simp [gT, colT_zero j hk, gdot]

theorem sum_filter_of_zero {α : Type*} (l : List α) (p : α → Bool) (f : α → ℚ)
    (zero : ∀ x ∈ l, p x = false → f x = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ih' := ih fun x hx => zero x (List.mem_cons_of_mem a hx)
    by_cases h : p a
    · simp [h, ih']
    · simp [h, ih', zero a List.mem_cons_self (by simpa using h)]

theorem pEval_eq (nodup : S.columns.Nodup) (i j : Ix S) :
    S.pEval i j = projCrossQ S.D S.cv S.l S.v S.rp S.T i j := by
  have sum : ∑ q ∈ S.T, ∑ a, gdot (transversePart (wave S.cv q)
      (crossField S.cv S.l S.v (phase S.rp i) (toQ (vector S.cv S.rp i)) q) a)
      (transversePart (wave S.cv q)
      (crossField S.cv S.l S.v (phase S.rp j) (toQ (vector S.cv S.rp j)) q) a) =
      ((S.sp i.2.1).map fun t => if t ∈ S.sp j.2.1 then S.gT i j t else 0).sum := by
    rw [SchurData.T, List.sum_toFinset _ (nodup.map Z3.mode_injective), List.map_map]
    have e : ((fun q => ∑ a, gdot (transversePart (wave S.cv q)
        (crossField S.cv S.l S.v (phase S.rp i) (toQ (vector S.cv S.rp i)) q) a)
        (transversePart (wave S.cv q)
        (crossField S.cv S.l S.v (phase S.rp j) (toQ (vector S.cv S.rp j)) q) a)) ∘ Z3.mode) =
        S.gT i j := by
      funext t
      simp only [Function.comp, colT_eq, gT]
    have hz : ∀ t ∈ S.columns, decide (t ∈ S.cands (S.reps.getD i.2.1 0)) = false →
        S.gT i j t = 0 := by
      intro t _ ht
      simp only [decide_eq_false_iff_not, getD_rT] at ht
      exact gT_zero_left i j ht
    rw [e, ← sum_filter_of_zero _ _ _ hz]
    change ((S.sp i.2.1).map (S.gT i j)).sum = _
    congr 1
    refine List.map_congr_left fun t ht => ?_
    split_ifs with h
    · rfl
    · refine gT_zero_right i j fun hm => h ?_
      simp only [sp, List.mem_filter, decide_eq_true_eq, getD_rT] at ht ⊢
      exact ⟨ht.1, hm⟩
  rw [pEval, projCrossQ, Matrix.of_apply, sum]
  split_ifs with h
  · rfl
  · simp only [nbP, List.mem_filter, List.mem_range, j.2.1.2, true_and, List.any_eq_true,
      decide_eq_true_eq, not_exists, not_and] at h
    rw [List.sum_eq_zero, mul_zero]
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    rw [if_neg (h t ht)]

end Coefficients

end SchurData


/-! ### Exact `C Cᵀ` by column packing

Column `t` of a sector's witness, offset by `o ≥ |c|`, is packed into one natural number in base
`X > 2 n o^2`; row `s` of `C Cᵀ` is then two scalar combinations of the packed columns, and each
entry is one digit of each. -/

section Packing

theorem digit_sum {X : ℕ} (hX : 0 < X) :
    ∀ (s n : ℕ) (g : ℕ → ℕ), (∀ j < n, g j < X) → s < n →
      (∑ j ∈ Finset.range n, g j * X ^ j) / X ^ s % X = g s := by
  intro s
  induction s with
  | zero =>
    intro n g small hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hs
    rw [zero_add, Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have : ∑ j ∈ Finset.range m, g (j + 1) * X ^ (j + 1) =
        X * ∑ j ∈ Finset.range m, g (j + 1) * X ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small 0 (by omega))]
  | succ s ih =>
    intro n g small hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have : ∑ j ∈ Finset.range m, g (j + 1) * X ^ (j + 1) =
        X * ∑ j ∈ Finset.range m, g (j + 1) * X ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, add_comm, Nat.add_mul_div_left _ _ hX,
      Nat.div_eq_of_lt (small 0 (by omega)), zero_add]
    exact ih m (fun j => g (j + 1)) (fun j hj => small (j + 1) (by omega)) (by omega)

theorem stepPack_length (o X : ℕ) : ∀ (row : List ℤ) (acc : List ℕ),
    (stepPack o X row acc).length = acc.length
  | _, [] => by simp [stepPack]
  | [], _ :: acc => by simp [stepPack, stepPack_length o X [] acc]
  | _ :: row, _ :: acc => by simp [stepPack, stepPack_length o X row acc]

theorem stepPack_getD (o X : ℕ) : ∀ (row : List ℤ) (acc : List ℕ) (t : ℕ), t < acc.length →
    (stepPack o X row acc).getD t 0 = (row.getD t 0 + o).toNat + X * acc.getD t 0
  | _, [], _, h => by simp at h
  | [], a :: acc, 0, _ => by simp [stepPack]
  | [], a :: acc, t + 1, h => by
    simp only [stepPack, List.getD_cons_succ]
    exact stepPack_getD o X [] acc t (by simpa using h)
  | c :: row, a :: acc, 0, _ => by simp [stepPack]
  | c :: row, a :: acc, t + 1, h => by
    simp only [stepPack, List.getD_cons_succ]
    exact stepPack_getD o X row acc t (by simpa using h)

theorem packs_length (o X n : ℕ) (W : List (ℤ × List ℤ)) : (packs o X n W).length = n := by
  induction W with
  | nil => simp [packs]
  | cons r W ih => simpa [packs, stepPack_length] using ih

theorem packs_getD (o X n : ℕ) (W : List (ℤ × List ℤ)) {t : ℕ} (ht : t < n) :
    (packs o X n W).getD t 0 = ∑ j ∈ Finset.range W.length, (ent W j t + o).toNat * X ^ j := by
  induction W with
  | nil => simp [packs, ht]
  | cons r W ih =>
    have len := packs_length o X n W
    change (stepPack o X r.2 (packs o X n W)).getD t 0 = _
    rw [stepPack_getD _ _ _ _ _ (by rw [len]; exact ht), ih, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [ent, List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The positive part of an integer as a natural number. -/
def posPart (c : ℤ) : ℕ := if 0 ≤ c then c.toNat else 0

/-- The negative part of an integer as a natural number. -/
def negPart (c : ℤ) : ℕ := if 0 ≤ c then 0 else (-c).toNat

theorem posPart_sub_negPart (c : ℤ) : (posPart c : ℤ) - negPart c = c := by
  unfold posPart negPart
  split_ifs with h <;> omega

theorem accum_eq : ∀ (row : List ℤ) (ps : List ℕ),
    accum row ps = (∑ t ∈ Finset.range ps.length, posPart (row.getD t 0) * ps.getD t 0,
      ∑ t ∈ Finset.range ps.length, negPart (row.getD t 0) * ps.getD t 0)
  | [], [] => by simp [accum]
  | _ :: _, [] => by simp [accum]
  | [], _ :: ps => by simp [accum, posPart, negPart]
  | c :: row, P :: ps => by
    have ih := accum_eq row ps
    rw [List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, accum, ih]
    unfold posPart negPart
    split_ifs <;> simp [add_comm]

end Packing

section Dot

theorem sum_getD_range : ∀ (R : List ℤ) (n : ℕ), R.length ≤ n →
    ∑ t ∈ Finset.range n, R.getD t 0 = R.sum
  | [], n, _ => by simp
  | c :: R, n + 1, h => by
    rw [Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_getD_range R n (by simpa using h), add_comm]
  | _ :: _, 0, h => by simp at h

theorem ent_natAbs_le {W : List (ℤ × List ℤ)} {o : ℕ} (bnd : ∀ r ∈ W, ∀ c ∈ r.2, c.natAbs ≤ o)
    (j t : ℕ) : (ent W j t).natAbs ≤ o := by
  unfold ent
  by_cases hj : j < W.length
  · rw [getD_of_lt _ _ hj]
    by_cases ht : t < (W[j]).2.length
    · rw [getD_of_lt _ _ ht]
      exact bnd _ (List.getElem_mem hj) _ (List.getElem_mem ht)
    · rw [List.getD_eq_default _ _ (by omega : (W[j]).2.length ≤ t)]
      simp
  · rw [List.getD_eq_default W (0, []) (by omega : W.length ≤ j)]
    simp

theorem cdotPk_eq {W : List (ℤ × List ℤ)} {o X n s s' : ℕ} (len : W.length = n)
    (rows : ∀ r ∈ W, r.2.length ≤ n) (bnd : ∀ r ∈ W, ∀ c ∈ r.2, c.natAbs ≤ o)
    (base : 2 * n * o * o < X) (hs : s < n) (hs' : s' < n) :
    cdotPk W o X (packs o X n W) s s' = ∑ t ∈ Finset.range n, ent W s t * ent W s' t := by
  have hX : 0 < X := by omega
  have eb := ent_natAbs_le bnd
  have dig : ∀ j t, (((ent W j t + o).toNat : ℕ) : ℤ) = ent W j t + o := fun j t =>
    Int.toNat_of_nonneg (by have := eb j t; omega)
  have pk : ∀ t ∈ Finset.range (packs o X n W).length, (packs o X n W).getD t 0 =
      ∑ j ∈ Finset.range n, (ent W j t + o).toNat * X ^ j := by
    intro t ht
    rw [packs_length, Finset.mem_range] at ht
    rw [packs_getD _ _ _ _ ht, len]
  have expand : ∀ f : ℤ → ℕ, ∑ t ∈ Finset.range (packs o X n W).length,
      f ((W.getD s (0, [])).2.getD t 0) * (packs o X n W).getD t 0 =
      ∑ j ∈ Finset.range n, (∑ t ∈ Finset.range n, f (ent W s t) * (ent W j t + o).toNat) *
        X ^ j := by
    intro f
    rw [Finset.sum_congr rfl fun t ht => by rw [pk t ht], packs_length]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by
      simp only [ent]; ring
  have small : ∀ f : ℤ → ℕ, (∀ c : ℤ, f c ≤ c.natAbs) → ∀ j < n,
      ∑ t ∈ Finset.range n, f (ent W s t) * (ent W j t + o).toNat < X := by
    intro f hf j _
    calc ∑ t ∈ Finset.range n, f (ent W s t) * (ent W j t + o).toNat
        ≤ ∑ _t ∈ Finset.range n, o * (2 * o) := Finset.sum_le_sum fun t _ =>
          Nat.mul_le_mul ((hf _).trans (eb s t)) (by have := eb j t; omega)
      _ = n * (o * (2 * o)) := by simp
      _ < X := by nlinarith
  have hpos : ∀ c : ℤ, posPart c ≤ c.natAbs := fun c => by unfold posPart; split_ifs <;> omega
  have hneg : ∀ c : ℤ, negPart c ≤ c.natAbs := fun c => by unfold negPart; split_ifs <;> omega
  unfold cdotPk
  rw [accum_eq, expand posPart, expand negPart, digit_sum hX s' n _ (small _ hpos) hs',
    digit_sum hX s' n _ (small _ hneg) hs']
  have rs : (W.getD s (0, [])).2.sum = ∑ t ∈ Finset.range n, ent W s t := by
    rw [← sum_getD_range _ n]
    · rfl
    · by_cases h : s < W.length
      · rw [getD_of_lt _ _ h]; exact rows _ (List.getElem_mem h)
      · rw [List.getD_eq_default W (0, []) (by omega : W.length ≤ s)]; simp
  push_cast
  simp only [dig, rs, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have := posPart_sub_negPart (ent W s t)
  linear_combination (ent W s' t + o) * this

end Dot

/-! ### Sectors, the witness and the residual check -/

namespace SchurData

section Residual

variable (S : SchurData)

/-- The coordinates of one sector, in witness row order `2 p + a`. -/
def idx (σ : Sector) : List S.Ix :=
  (List.finRange S.reps.length).flatMap fun p => [(σ, p, 0), (σ, p, 1)]

/-- The witness row of a coordinate. -/
def sidx (i : S.Ix) : ℕ := 2 * i.2.1 + i.2.2

/-- `2^e`. -/
def pow2 (e : ℤ) : ℚ := if 0 ≤ e then ((2 ^ e.toNat : ℕ) : ℚ) else 1 / ((2 ^ (-e).toNat : ℕ) : ℚ)

/-- The witness entry `C_st = c_t 2^E_s` of a sector. -/
def cq (σ : Sector) (s t : ℕ) : ℚ := (ent (S.wit σ) s t : ℚ) * pow2 ((S.wit σ).getD s (0, [])).1

/-- `2 (C Cᵀ)_ij` of the block-diagonal witness. -/
def kq (i j : S.Ix) : ℚ :=
  if i.1 = j.1 then 2 * ∑ t ∈ Finset.range S.dim, S.cq i.1 (S.sidx i) t * S.cq i.1 (S.sidx j) t
  else 0

/-- `kq` of sector `σ` from the packed columns `pk` with offset `o` and base `X`. -/
def kFast (σ : Sector) (o X : ℕ) (pk : List ℕ) (i j : S.Ix) : ℚ :=
  2 * pow2 ((S.wit σ).getD (S.sidx i) (0, [])).1 * pow2 ((S.wit σ).getD (S.sidx j) (0, [])).1 *
    (cdotPk (S.wit σ) o X pk (S.sidx i) (S.sidx j) : ℚ)

/-- The coefficient of `pi^2`. -/
def coefA (i j : S.Ix) : ℚ := viscousQ S.ν S.D S.cv S.rp i j - (S.d - S.α)⁻¹ * S.pEval i j

/-- The coefficient of `pi`. -/
def coefB (i j : S.Ix) : ℚ := S.sEval i j

/-- The constant coefficient. -/
def coefE (i j : S.Ix) : ℚ := -(S.α * gramQ S.cv S.rp i j)

/-- Lower end of `a pi^2 + b pi + e` on the pinned interval. -/
def qlo (a b e : ℚ) : ℚ := min (a * piLo ^ 2) (a * piHi ^ 2) + min (b * piLo) (b * piHi) + e

/-- Upper end of `a pi^2 + b pi + e` on the pinned interval. -/
def qhi (a b e : ℚ) : ℚ := max (a * piLo ^ 2) (a * piHi ^ 2) + max (b * piLo) (b * piHi) + e

/-- The enclosure of the Schur matrix. -/
def lo (i j : S.Ix) : ℚ := qlo (S.coefA i j) (S.coefB i j) (S.coefE i j)

/-- The enclosure of the Schur matrix. -/
def hi (i j : S.Ix) : ℚ := qhi (S.coefA i j) (S.coefB i j) (S.coefE i j)

/-- Gershgorin dominance of row `i` of sector `σ` against `2 C Cᵀ`. -/
def rowOk (σ : Sector) (o X : ℕ) (pk : List ℕ) (i : S.Ix) : Bool :=
  decide (((S.idx σ).map fun j => if j = i then 0 else
      max |S.lo i j - S.kFast σ o X pk i j| |S.hi i j - S.kFast σ o X pk i j|).sum ≤
    S.lo i i - S.kFast σ o X pk i i)

/-- The witness shape and every row of a sector, with the columns packed once. -/
def sectorOk (σ : Sector) : Bool :=
  S.packOk σ && (S.idx σ).all
    (S.rowOk σ (S.offset σ) (S.base σ) (packs (S.offset σ) (S.base σ) S.dim (S.wit σ)))

end Residual

end SchurData

/-- The cheap gates. -/
def gatesOk (S : SchurData) : Bool :=
  scalarsOk S && repsOk S && rowsOk S && rootsOk S && completeOk S && columnsOk S

/-- The replay of the Rust coercivity certificate: every gate, then the residual dominance of both
sectors. -/
def verifySchur (S : SchurData) : Bool := gatesOk S && S.sectorOk .cosine && S.sectorOk .sine

/-! ### Soundness -/

/-- Positive semidefiniteness from an entrywise enclosure and a dominated residual against any
positive semidefinite `K`. -/
theorem posSemidef_of_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {M Mlo Mhi K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (symm : Mᵀ = M) (lo : ∀ i j, Mlo i j ≤ M i j) (hi : ∀ i j, M i j ≤ Mhi i j)
    (dominant : ∀ i, ∑ j, (if j = i then 0 else max |Mlo i j - K i j| |Mhi i j - K i j|) ≤
      Mlo i i - K i i) : M.PosSemidef := by
  have hKs : Kᵀ = K := by
    have := hK.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have R : (M - K).PosSemidef := by
    refine posSemidef_of_diagonally_dominant ?_ fun i => ?_
    · rw [Matrix.transpose_sub, symm, hKs]
    · refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((dominant i).trans ?_)
      · split_ifs
        · rfl
        · rw [Matrix.sub_apply]
          exact abs_le_max_abs_abs (by linarith [lo i j]) (by linarith [hi i j])
      · rw [Matrix.sub_apply]
        linarith [lo i i]
  simpa using R.add hK

namespace SchurData

section Sound

variable {S : SchurData}

theorem sum_flatMap_map {α β : Type*} (L : List α) (f : α → List β) (F : β → ℝ) :
    ((L.flatMap f).map F).sum = (L.map fun a => ((f a).map F).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem sum_idx (F : S.Ix → ℝ) : ∑ j, F j = ∑ σ, ((S.idx σ).map F).sum := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_def, idx, sum_flatMap_map]
  simp [Fin.sum_univ_two]

theorem mem_idx {σ : Sector} {j : S.Ix} (h : j ∈ S.idx σ) : j.1 = σ := by
  simp only [idx, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨p, -, rfl | rfl⟩ := h <;> rfl

theorem self_mem_idx (i : S.Ix) : i ∈ S.idx i.1 := by
  simp only [idx, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨i.2.1, ?_⟩
  obtain ⟨σ, p, a⟩ := i
  fin_cases a <;> simp

theorem sidx_lt (i : S.Ix) : S.sidx i < S.dim := by
  have := i.2.1.2
  have := i.2.2.2
  unfold sidx dim
  omega

theorem kFast_eq {σ : Sector} {i j : S.Ix} (hp : S.packOk σ = true) (hi : i.1 = σ)
    (hj : j.1 = σ) :
    S.kFast σ (S.offset σ) (S.base σ) (packs (S.offset σ) (S.base σ) S.dim (S.wit σ)) i j =
      S.kq i j := by
  simp only [packOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨len, rows⟩, base⟩ := hp
  subst hi
  rw [kFast, kq, if_pos hj.symm, cdotPk_eq len (fun r hr => (rows r hr).1) (fun r hr => (rows r hr).2)
    base (sidx_lt i) (sidx_lt j)]
  simp only [cq, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The block-diagonal witness as a real matrix. -/
noncomputable def cR (S : SchurData) : Matrix S.Ix (Sector × Fin S.dim) ℝ :=
  Matrix.of fun i x => if i.1 = x.1 then (S.cq x.1 (S.sidx i) x.2 : ℝ) else 0

theorem kq_eq (S : SchurData) : (Matrix.of S.kq).map (fun q : ℚ => (q : ℝ)) = (2 : ℝ) • (S.cR * S.cRᵀ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, cR, kq, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · by_cases h : i.1 = j.1
    · rw [if_pos h]
      push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun t => (S.cq i.1 (S.sidx i) t : ℝ) * S.cq i.1 (S.sidx j) t)]
      simp [h]
    · simp [h, Ne.symm h]
  · intro τ _ hτ
    simp [Ne.symm hτ]
  · simp

theorem kq_posSemidef (S : SchurData) : ((Matrix.of S.kq).map (fun q : ℚ => (q : ℝ))).PosSemidef := by
  rw [kq_eq]
  have := Matrix.posSemidef_self_mul_conjTranspose S.cR
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact this.smul (by norm_num)

theorem phaseT_snd_cos (r x : Z3) : (phaseT .cosine r x).2 = 0 := by
  unfold phaseT; split_ifs <;> simp [Sector.phase, conjQ]

theorem phaseT_fst_sin (r x : Z3) : (phaseT .sine r x).1 = 0 := by
  unfold phaseT; split_ifs <;> simp [Sector.phase, conjQ]

theorem gdot_cross {σ τ : Sector} (h : σ ≠ τ) (x y : ℚ × ℚ)
    (hx : σ = .cosine → x.2 = 0) (hx' : σ = .sine → x.1 = 0)
    (hy : τ = .cosine → y.2 = 0) (hy' : τ = .sine → y.1 = 0) : gdot x y = 0 := by
  unfold gdot
  cases σ <;> cases τ
  · exact absurd rfl h
  · rw [hx rfl, hy' rfl]; ring
  · rw [hx' rfl, hy rfl]; ring
  · exact absurd rfl h

theorem strainT_cross {i j : S.Ix} (h : i.1 ≠ j.1) : S.strainT i j = 0 := by
  have g : ∀ x y, gdot (phaseT i.1 (S.rT i) x) (phaseT j.1 (S.rT j) y) = 0 := fun x y =>
    gdot_cross h _ _ (fun e => by rw [e]; exact phaseT_snd_cos _ _)
      (fun e => by rw [e]; exact phaseT_fst_sin _ _) (fun e => by rw [e]; exact phaseT_snd_cos _ _)
      (fun e => by rw [e]; exact phaseT_fst_sin _ _)
  have row : ∀ x, S.strainRow i j x = 0 := fun x =>
    List.sum_eq_zero fun y hy => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
      simp [rowStrainT, g]
  rw [strainT, row, row, add_zero]

theorem list_sum_apply {α : Type*} (L : List α) (f : α → Fin 3 → ℚ × ℚ) (a : Fin 3) :
    (L.map f).sum a = (L.map fun r => f r a).sum := by
  induction L with
  | nil => rfl
  | cons r L ih => simp [ih]

theorem colT_part (i : S.Ix) (k : Z3) (part : ℚ × ℚ → ℚ) (hadd : ∀ x y, part (x + y) = part x + part y)
    (hsmul : ∀ (c : ℚ) x, part (c • x) = c * part x) (hsub : ∀ x y, part (x - y) = part x - part y)
    (zero : ∀ x, part (phaseT i.1 (S.rT i) x) = 0) (a : Fin 3) : part (S.colT i k a) = 0 := by
  have hz : part 0 = 0 := by simpa using hsmul 0 0
  have hl : ∀ (L : List (Z3 × Q3)) (f : Z3 × Q3 → ℚ × ℚ), (∀ r, part (f r) = 0) →
      part (L.map f).sum = 0 := by
    intro L f hf
    induction L with
    | nil => simpa using hz
    | cons r L ih => rw [List.map_cons, List.sum_cons, hadd, hf, ih, add_zero]
  have hc : ∀ b, part (S.crossT i k b) = 0 := by
    intro b
    rw [crossT, list_sum_apply]
    refine hl _ _ fun r => ?_
    simp only [Pi.add_apply, rowCrossT, hadd, hsmul, zero]
    ring
  have hs : ∀ (s : Finset (Fin 3)) (f : Fin 3 → ℚ × ℚ), (∀ b, part (f b) = 0) →
      part (∑ b ∈ s, f b) = 0 := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert b s hb ih => rw [Finset.sum_insert hb, hadd, hf, ih, add_zero]
  rw [colT, transversePart, hsub, hsmul, hs _ _ fun b => by rw [hsmul, hc, mul_zero], hc]
  ring

theorem gT_cross {i j : S.Ix} (h : i.1 ≠ j.1) (t : Z3) : S.gT i j t = 0 := by
  refine Finset.sum_eq_zero fun a _ => gdot_cross h _ _ ?_ ?_ ?_ ?_
  all_goals intro e
  · exact colT_part i t Prod.snd (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [e]; exact phaseT_snd_cos _) a
  · exact colT_part i t Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [e]; exact phaseT_fst_sin _) a
  · exact colT_part j t Prod.snd (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [e]; exact phaseT_snd_cos _) a
  · exact colT_part j t Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (by rw [e]; exact phaseT_fst_sin _) a

theorem coef_cross {i j : S.Ix} (h : i.1 ≠ j.1) :
    S.coefA i j = 0 ∧ S.coefB i j = 0 ∧ S.coefE i j = 0 := by
  have ne : i ≠ j := fun e => h (by rw [e])
  refine ⟨?_, ?_, ?_⟩
  · have hp : S.pEval i j = 0 := by
      unfold pEval
      split_ifs
      · rw [List.sum_eq_zero, mul_zero]
        intro y hy
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
        split_ifs <;> simp [gT_cross h]
      · rfl
    rw [coefA, hp, mul_zero, sub_zero]
    simp only [viscousQ, Matrix.of_apply]
    rw [if_neg ne]
  · unfold coefB sEval
    split_ifs
    · rw [strainT_cross h, strainT_cross (Ne.symm h)]; norm_num
    · rfl
  · rw [coefE]
    simp only [gramQ, Matrix.of_apply]
    rw [if_neg ne, mul_zero, neg_zero]

end Sound

end SchurData

namespace SchurData

section Main

variable {S : SchurData}

/-- The Schur matrix of `coercive_of_sineRows_leray` for the data. -/
noncomputable def schurM (S : SchurData) : Matrix S.Ix S.Ix ℝ :=
  Real.pi ^ 2 • ((viscousQ S.ν S.D S.cv S.rp).map (fun q : ℚ => (q : ℝ)) -
      ((S.d : ℝ) - S.α)⁻¹ • (projCrossQ S.D S.cv S.l S.v S.rp S.T).map (fun q : ℚ => (q : ℝ))) +
    Real.pi • (strainQ S.D S.cv S.l S.v S.rp).map (fun q : ℚ => (q : ℝ)) -
    (S.α : ℝ) • (gramQ S.cv S.rp).map (fun q : ℚ => (q : ℝ))

theorem schurM_apply (adm : Admitted S.rp) (nodup : S.columns.Nodup) (i j : S.Ix) :
    S.schurM i j = (S.coefA i j : ℝ) * Real.pi ^ 2 + (S.coefB i j : ℝ) * Real.pi +
      (S.coefE i j : ℝ) := by
  simp only [schurM, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, coefA, coefB, coefE, ← pEval_eq nodup, ← sEval_eq adm]
  push_cast
  ring

theorem gdot_comm (x y : ℚ × ℚ) : gdot x y = gdot y x := by
  unfold gdot; ring

theorem coef_symm (adm : Admitted S.rp) (nodup : S.columns.Nodup) (i j : S.Ix) :
    S.coefA j i = S.coefA i j ∧ S.coefB j i = S.coefB i j ∧ S.coefE j i = S.coefE i j := by
  refine ⟨?_, ?_, ?_⟩
  · have v : viscousQ S.ν S.D S.cv S.rp j i = viscousQ S.ν S.D S.cv S.rp i j := by
      by_cases h : i = j
      · rw [h]
      · simp only [viscousQ, Matrix.of_apply]
        rw [if_neg (Ne.symm h), if_neg h]
    have p : projCrossQ S.D S.cv S.l S.v S.rp S.T j i =
        projCrossQ S.D S.cv S.l S.v S.rp S.T i j := by
      simp only [projCrossQ, Matrix.of_apply]
      exact congrArg _ (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
        gdot_comm _ _)
    rw [coefA, coefA, pEval_eq nodup, pEval_eq nodup, v, p]
  · rw [coefB, coefB, sEval_eq adm, sEval_eq adm]
    simp only [strainQ, Matrix.of_apply]
    ring
  · have g : gramQ S.cv S.rp j i = gramQ S.cv S.rp i j := by
      by_cases h : i = j
      · rw [h]
      · simp only [gramQ, Matrix.of_apply]
        rw [if_neg (Ne.symm h), if_neg h]
    rw [coefE, coefE, g]

theorem schurM_symm (adm : Admitted S.rp) (nodup : S.columns.Nodup) : S.schurMᵀ = S.schurM := by
  ext i j
  rw [Matrix.transpose_apply, schurM_apply adm nodup, schurM_apply adm nodup]
  obtain ⟨a, b, e⟩ := coef_symm adm nodup i j
  rw [a, b, e]

theorem lo_le (adm : Admitted S.rp) (nodup : S.columns.Nodup) (i j : S.Ix) :
    (S.lo i j : ℝ) ≤ S.schurM i j := by
  have := (quadratic_mem (a := (S.coefA i j : ℝ)) (b := (S.coefB i j : ℝ)) (e := (S.coefE i j : ℝ))
    piLo_nonneg piLo_lt.le lt_piHi.le).1
  rw [schurM_apply adm nodup]
  simpa [lo, qlo] using this

theorem le_hi (adm : Admitted S.rp) (nodup : S.columns.Nodup) (i j : S.Ix) :
    S.schurM i j ≤ (S.hi i j : ℝ) := by
  have := (quadratic_mem (a := (S.coefA i j : ℝ)) (b := (S.coefB i j : ℝ)) (e := (S.coefE i j : ℝ))
    piLo_nonneg piLo_lt.le lt_piHi.le).2
  rw [schurM_apply adm nodup]
  simpa [hi, qhi] using this

theorem dominant_of (hsec : ∀ σ, S.sectorOk σ = true) (i : S.Ix) :
    ∑ j, (if j = i then 0 else
      max |(S.lo i j : ℝ) - (S.kq i j : ℝ)| |(S.hi i j : ℝ) - (S.kq i j : ℝ)|) ≤
      (S.lo i i : ℝ) - (S.kq i i : ℝ) := by
  have hi := hsec i.1
  simp only [sectorOk, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨pack, rows⟩ := hi
  have row := rows i (self_mem_idx i)
  simp only [rowOk, decide_eq_true_eq] at row
  rw [sum_idx, Finset.sum_eq_single i.1]
  · have e : ((S.idx i.1).map fun j => if j = i then (0 : ℝ) else
        max |(S.lo i j : ℝ) - (S.kq i j : ℝ)| |(S.hi i j : ℝ) - (S.kq i j : ℝ)|) =
        ((S.idx i.1).map fun j => if j = i then (0 : ℚ) else
          max |S.lo i j - S.kFast i.1 (S.offset i.1) (S.base i.1)
            (packs (S.offset i.1) (S.base i.1) S.dim (S.wit i.1)) i j|
          |S.hi i j - S.kFast i.1 (S.offset i.1) (S.base i.1)
            (packs (S.offset i.1) (S.base i.1) S.dim (S.wit i.1)) i j|).map
          (fun q : ℚ => (q : ℝ)) := by
      rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      simp only [Function.comp, kFast_eq pack rfl (mem_idx hj)]
      split_ifs <;> push_cast <;> rfl
    rw [e, ← Rat.cast_list_sum, kFast_eq pack rfl rfl] at *
    have := (Rat.cast_le (K := ℝ)).mpr row
    push_cast at this ⊢
    rw [e] at this
    exact this
  · intro σ _ hσ
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have hj1 : i.1 ≠ j.1 := by rw [mem_idx hj]; exact Ne.symm hσ
    have ne : j ≠ i := fun e => hj1 (by rw [e])
    obtain ⟨a, b, c⟩ := coef_cross hj1
    simp [ne, lo, hi, qlo, qhi, a, b, c, kq, hj1]
  · simp

theorem schurM_posSemidef (adm : Admitted S.rp) (nodup : S.columns.Nodup)
    (hsec : ∀ σ, S.sectorOk σ = true) : S.schurM.PosSemidef :=
  posSemidef_of_bounds (Mlo := Matrix.of fun i j => (S.lo i j : ℝ))
    (Mhi := Matrix.of fun i j => (S.hi i j : ℝ)) S.kq_posSemidef (schurM_symm adm nodup)
    (fun i j => lo_le adm nodup i j) (fun i j => le_hi adm nodup i j) (by
      intro i
      simpa using dominant_of hsec i)

end Main

end SchurData

open SchurData in
/-- A passing replay is coercivity of the energy form at the sine rows of the data. -/
theorem verifySchur_sound (S : SchurData) (h : verifySchur S = true) :
    Coercive (S.ν : ℝ) fixtureLengths fixtureLattice (sineRows S.l S.v) (S.α : ℝ) := by
  simp only [verifySchur, gatesOk, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hs, hreps, hrows, hroots, hcomp, hcols, hcos, hsin⟩ := h
  obtain ⟨-, -, -, -, hvisc, hN, -, htail, hgap, -⟩ := scalars_of hs
  have adm := admitted_of hreps
  have nodup : S.columns.Nodup := by
    simp only [columnsOk, Bool.and_eq_true, decide_eq_true_eq] at hcols
    exact hcols.2
  have hsec : ∀ σ, S.sectorOk σ = true := fun σ => by cases σ <;> assumption
  have psd := schurM_posSemidef adm nodup hsec
  exact coercive_of_sineRows_leray (scaled_of hs) hvisc (by exact_mod_cast hN) (divergence_of hrows)
    (bound_of hs hrows hroots) (by exact_mod_cast htail) (by exact_mod_cast hgap) adm
    (complete_of hs hcomp) (columns_of hs hcols) psd

/-! ### A tiny instance

No centre rows, cutoff `4`: the single low pair `(1, 1, 1)` and a diagonal Schur matrix. The zero
witness passes; a witness entry of `1000` overshoots `2 |b_1|^2 (pi^2 361/4500 - 1/2) ≈ 190`. -/

/-- The tiny instance with a given first witness entry. -/
def tiny (c : ℤ) : SchurData where
  D := 15
  c := (15, 10, 6)
  ν := 1 / 20
  α := 1 / 2
  Hs := 0
  d := 4 / 5
  N := 4
  Fhi := 364
  Flo := 364
  box := (1, 1, 3)
  rows := []
  roots := []
  reps := [(1, 1, 1)]
  columns := []
  cosine := [(0, [c]), (0, [0, 0])]
  sine := [(0, [0]), (0, [0, 0])]

example : verifySchur (tiny 0) = true := by decide +kernel

example : verifySchur (tiny 1000) = false := by decide +kernel

end Navier.Stokes3Analytic.SchurReplay

/-- info: 'Navier.Stokes3Analytic.SchurReplay.verifySchur_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.verifySchur_sound

/-- info: 'Navier.Stokes3Analytic.SchurReplay.Z3.mode_apply' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.Z3.mode_apply

/-- info: 'Navier.Stokes3Analytic.SchurReplay.Z3.mode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.Z3.mode_injective

/-- info: 'Navier.Stokes3Analytic.SchurReplay.Z3.mode_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.Z3.mode_inj

/-- info: 'Navier.Stokes3Analytic.SchurReplay.Z3.mode_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.Z3.mode_neg

/-- info: 'Navier.Stokes3Analytic.SchurReplay.Z3.mode_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.Z3.mode_add

/-- info: 'Navier.Stokes3Analytic.SchurReplay.Z3.mode_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.Z3.mode_sub

/-- info: 'Navier.Stokes3Analytic.SchurReplay.Z3.mode_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.Z3.mode_zero

/-- info: 'Navier.Stokes3Analytic.SchurReplay.Z3.mode_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.Z3.mode_eq_zero

/-- info: 'Navier.Stokes3Analytic.SchurReplay.wave_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.wave_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.dotZ_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.dotZ_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.normSq_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.normSq_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.dotQ_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.dotQ_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.dotQ_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.dotQ_vec

/-- info: 'Navier.Stokes3Analytic.SchurReplay.repT_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.repT_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.mem_ints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.mem_ints

/-- info: 'Navier.Stokes3Analytic.SchurReplay.module_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.module_of_mem

/-- info: 'Navier.Stokes3Analytic.SchurReplay.piLo_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.piLo_lt

/-- info: 'Navier.Stokes3Analytic.SchurReplay.lt_piHi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.lt_piHi

/-- info: 'Navier.Stokes3Analytic.SchurReplay.piLo_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.piLo_nonneg

/-- info: 'Navier.Stokes3Analytic.SchurReplay.getD_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.getD_of_lt

/-- info: 'Navier.Stokes3Analytic.SchurReplay.sum_fin_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.sum_fin_getD

/-- info: 'Navier.Stokes3Analytic.SchurReplay.scalars_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.scalars_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.scaled_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.scaled_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.low_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.low_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.high_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.high_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.admitted_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.admitted_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.nsq_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.nsq_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.divergence_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.divergence_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.rows_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.rows_nonzero

/-- info: 'Navier.Stokes3Analytic.SchurReplay.rows_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.rows_distinct

/-- info: 'Navier.Stokes3Analytic.SchurReplay.bound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.bound_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.mode_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.mode_triple

/-- info: 'Navier.Stokes3Analytic.SchurReplay.nsq_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.nsq_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.box_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.box_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.complete_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.complete_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.cands_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.cands_mem

/-- info: 'Navier.Stokes3Analytic.SchurReplay.mem_crossSupport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.mem_crossSupport_iff

/-- info: 'Navier.Stokes3Analytic.SchurReplay.columns_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.columns_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.rT_mode' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.rT_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.bT_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.bT_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.getD_rT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.getD_rT

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.phase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.phase_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.sum_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.sum_rows

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.dotQ_toQ_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.dotQ_toQ_mode

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.rowStrain_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.rowStrain_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.strainRow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.strainRow_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.strainS_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.strainS_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.phaseT_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.phaseT_off

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.strainRow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.strainRow_zero

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.strainT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.strainT_zero

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.miss_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.miss_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.sEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.sEval_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.rowCross_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.rowCross_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.colT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.colT_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.crossT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.crossT_zero

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.colT_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.colT_zero

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.gT_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.gT_zero_left

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.gT_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.gT_zero_right

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.sum_filter_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.sum_filter_of_zero

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.pEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.pEval_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.digit_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.digit_sum

/-- info: 'Navier.Stokes3Analytic.SchurReplay.stepPack_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.stepPack_length

/-- info: 'Navier.Stokes3Analytic.SchurReplay.stepPack_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.stepPack_getD

/-- info: 'Navier.Stokes3Analytic.SchurReplay.packs_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.packs_length

/-- info: 'Navier.Stokes3Analytic.SchurReplay.packs_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.packs_getD

/-- info: 'Navier.Stokes3Analytic.SchurReplay.posPart_sub_negPart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.posPart_sub_negPart

/-- info: 'Navier.Stokes3Analytic.SchurReplay.accum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.accum_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.sum_getD_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.sum_getD_range

/-- info: 'Navier.Stokes3Analytic.SchurReplay.ent_natAbs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.ent_natAbs_le

/-- info: 'Navier.Stokes3Analytic.SchurReplay.cdotPk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.cdotPk_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.posSemidef_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.posSemidef_of_bounds

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.sum_flatMap_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.sum_flatMap_map

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.sum_idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.sum_idx

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.mem_idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.mem_idx

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.self_mem_idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.self_mem_idx

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.sidx_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.sidx_lt

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.kFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.kFast_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.kq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.kq_eq

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.kq_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.kq_posSemidef

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.phaseT_snd_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.phaseT_snd_cos

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.phaseT_fst_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.phaseT_fst_sin

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.gdot_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.gdot_cross

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.strainT_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.strainT_cross

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.list_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.list_sum_apply

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.colT_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.colT_part

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.gT_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.gT_cross

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.coef_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.coef_cross

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.schurM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.schurM_apply

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.gdot_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.gdot_comm

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.coef_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.coef_symm

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.schurM_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.schurM_symm

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.lo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.lo_le

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.le_hi

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.dominant_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.dominant_of

/-- info: 'Navier.Stokes3Analytic.SchurReplay.SchurData.schurM_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.SchurReplay.SchurData.schurM_posSemidef
