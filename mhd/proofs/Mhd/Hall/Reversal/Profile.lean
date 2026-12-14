import Mhd.Certificates.Arithmetic.Enclosure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.IntervalCases

/-!
# Exact reversal profiles and panel coordinates

Each material piece carries its own grid of 16384 equal subdivisions. On the ramp
this resolves quarter steps at the smaller of the two resistivities. A shared
integer address denotes each interface, including the triangular basis corner.
Only interval interiors enter the affine identities, so sharp jumps require no
arbitrary matching condition.
-/

namespace Mhd.HallReversal.Profile

open Mhd.Certificates Set

structure Case where
  m : ℕ
  ramp : Bool
  hm : m = 32 ∨ m = 64

theorem Case.m_pos (c : Case) : 0 < c.m := by
  rcases c.hm with h | h <;> omega

noncomputable section

def ε (c : Case) : ℝ := 1 / c.m
def ν (c : Case) : ℝ := ε c ^ 2
def θ (c : Case) : ℝ := 2 * Real.pi * ε c
def ω (_ : Case) : ℝ := 2 * Real.pi * Real.sqrt 48
def w (c : Case) : ℝ := ε c / Real.sqrt 3

def φ (s : ℝ) : ℝ := 4 * Real.sqrt 3 * (1 / 4 - |s - 1 / 2|)

/-- The linear crossing at the periodic cut has one half at each end of the cell. -/
def K (c : Case) (s : ℝ) : ℝ :=
  if c.ramp then
    if s < w c / 2 then 2 * s / w c
    else if s < 1 / 2 - w c / 2 then 1
    else if s < 1 / 2 + w c / 2 then (1 - 2 * s) / w c
    else if s < 1 - w c / 2 then -1
    else (2 * s - 2) / w c
  else if s < 1 / 2 then 1 else -1

theorem K_measurable (c : Case) : Measurable (K c) := by
  unfold K
  cases c.ramp <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · exact Measurable.ite measurableSet_Iio (by fun_prop)
      (Measurable.ite measurableSet_Iio measurable_const
        (Measurable.ite measurableSet_Iio (by fun_prop)
          (Measurable.ite measurableSet_Iio measurable_const (by fun_prop))))

theorem φ_continuous : Continuous φ := by
  unfold φ
  fun_prop

theorem ε_pos (c : Case) : 0 < ε c := by
  have := c.m_pos
  unfold ε
  positivity

theorem ν_pos (c : Case) : 0 < ν c := pow_pos (ε_pos c) _

theorem ω_pos (c : Case) : 0 < ω c := by
  unfold ω
  positivity

theorem ω_quarter (c : Case) : ω c * (1 / (4 * Real.sqrt 48)) = Real.pi / 2 := by
  unfold ω
  field_simp
  norm_num

theorem θ_mem (c : Case) : θ c ∈ Ioo 0 Real.pi := by
  have hp := Real.pi_pos
  rcases c.hm with h | h <;> norm_num [θ, ε, h] <;> constructor <;> linarith

theorem phase_bound (c : Case) : 1 + 1 / (2 * Real.sin (θ c / 2)) ≤ 20 := by
  obtain ⟨hp, hπ⟩ := θ_mem c
  have hs := Real.mul_le_sin (half_pos hp).le (by linarith)
  have hl : 1 / 32 ≤ 2 / Real.pi * (θ c / 2) := by
    rcases c.hm with h | h <;> norm_num [θ, ε, h] <;> field_simp <;> norm_num
  have hs' := hl.trans hs
  have hd : 0 < 2 * Real.sin (θ c / 2) := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ hd]
  linarith

theorem w_pos (c : Case) : 0 < w c := div_pos (ε_pos c) (by positivity)

theorem w_lt_half (c : Case) : w c < 1 / 2 := by
  have hs : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [w, div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)]
  rcases c.hm with h | h <;> norm_num [ε, h] <;> linarith

end

def epsB (c : Case) : Band := Band.pt 1 c.m
def nuB (c : Case) : Band := (epsB c).mul (epsB c)
def piB : Band := ⟨314159265358979323846, 314159265358979323847, 10^20⟩
def rootB : Band := ⟨1732050807568877293527446, 1732050807568877293527447, 10^24⟩
def thetaB (c : Case) : Band := ((Band.pt 2).mul piB).mul (epsB c)
def omegaB (_ : Case) : Band := (((Band.pt 8).mul piB).mul rootB).outward (10^24)
def wB (c : Case) : Band := ((epsB c).mul rootB).mul (Band.pt 1 3)

private theorem int_holds (n : ℤ) : (Band.pt n).Holds n := by
  simpa using Band.point n 1 (by decide)

theorem epsB_holds (c : Case) : (epsB c).Holds (ε c) := by
  simpa [ε, epsB] using Band.point 1 c.m c.m_pos

theorem nuB_holds (c : Case) : (nuB c).Holds (ν c) := (epsB_holds c).sq

theorem piB_holds : piB.Holds Real.pi := by
  refine ⟨by norm_num [piB], ⟨?_, ?_⟩⟩ <;> norm_num [piB] <;>
    linarith only [Real.pi_gt_d20, Real.pi_lt_d20]

theorem rootB_holds : rootB.Holds (Real.sqrt 3) := by
  refine ⟨by norm_num [rootB], ⟨?_, ?_⟩⟩
  · rw [Real.le_sqrt (by norm_num [rootB]) (by norm_num)]
    norm_num [rootB]
  · rw [Real.sqrt_le_iff]
    norm_num [rootB]

theorem thetaB_holds (c : Case) : (thetaB c).Holds (θ c) := by
  simpa [thetaB, θ] using ((int_holds 2).mul piB_holds).mul (epsB_holds c)

theorem omegaB_holds (c : Case) : (omegaB c).Holds (ω c) := by
  have hsqrt : Real.sqrt 48 = 4 * Real.sqrt 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [ω, hsqrt, show 2 * Real.pi * (4 * Real.sqrt 3) = 8 * Real.pi * Real.sqrt 3 by ring]
  apply Band.Holds.outward _ (by decide)
  simpa using ((int_holds 8).mul piB_holds).mul rootB_holds

theorem wB_holds (c : Case) : (wB c).Holds (w c) := by
  have hw : w c = ε c * Real.sqrt 3 * (1 / 3) := by
    unfold w
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [hw]
  simpa [wB] using ((epsB_holds c).mul rootB_holds).mul (Band.point 1 3 (by decide))

def pieces (c : Case) : ℕ := if c.ramp then 6 else 2

def count (c : Case) : ℕ := pieces c * 16384

/-- The last occupied tick, rather than the right endpoint, determines the
piece on the right. This permits a panel to end exactly at an interface. -/
def valid (c : Case) (i j : ℕ) : Bool :=
  decide (i < j ∧ j ≤ count c ∧ i / 16384 = (j - 1) / 16384)

noncomputable section

def node (c : Case) (p : ℕ) : ℝ :=
  match c.ramp, p with
  | false, 0 => 0
  | false, 1 => 1 / 2
  | false, _ => 1
  | true, 0 => 0
  | true, 1 => w c / 2
  | true, 2 => 1 / 2 - w c / 2
  | true, 3 => 1 / 2
  | true, 4 => 1 / 2 + w c / 2
  | true, 5 => 1 - w c / 2
  | true, _ => 1

def u (p i : ℕ) : ℝ := ((i - p * 16384 : ℕ) : ℝ) / 16384

def pos (c : Case) (i : ℕ) : ℝ :=
  let p := i / 16384
  node c p + (node c (p + 1) - node c p) * u p i

@[simp] theorem pos_zero (c : Case) : pos c 0 = 0 := by
  cases hr : c.ramp <;> norm_num [pos, node, hr, u]

@[simp] theorem pos_count (c : Case) : pos c (count c) = 1 := by
  cases hr : c.ramp <;> norm_num [pos, node, hr, u, count, pieces]

variable {c : Case} {i j p : ℕ}

theorem valid_iff : valid c i j = true ↔
    i < j ∧ j ≤ count c ∧ i / 16384 = (j - 1) / 16384 := decide_eq_true_iff

private theorem node_lt (hp : p < pieces c) : node c p < node c (p + 1) := by
  have hw := w_pos c
  have hh := w_lt_half c
  cases hr : c.ramp <;> simp [pieces, hr] at hp <;>
    interval_cases p <;> norm_num [node, hr] <;> linarith

private theorem pos_on (c : Case) (hi : p * 16384 ≤ i) (hj : i ≤ (p + 1) * 16384) :
    pos c i = node c p + (node c (p + 1) - node c p) * u p i := by
  unfold pos
  by_cases h : i < (p + 1) * 16384
  · rw [show i / 16384 = p by omega]
  · have h₀ : i - (p + 1) * 16384 = 0 := by omega
    have h₁ : i - p * 16384 = 16384 := by
      rw [le_antisymm hj (le_of_not_gt h), Nat.succ_mul, Nat.add_sub_cancel_left]
    rw [show i / 16384 = p + 1 by omega]
    norm_num [u, h₀, h₁]

private theorem piece_bounds (v : valid c i j = true) :
    i / 16384 < pieces c ∧ i / 16384 * 16384 ≤ i ∧ i < j ∧
      j ≤ (i / 16384 + 1) * 16384 := by
  rw [valid_iff, count] at v
  omega

private theorem u_lt (hi : p * 16384 ≤ i) (hij : i < j) : u p i < u p j := by
  unfold u
  gcongr

theorem pos_lt (v : valid c i j = true) : pos c i < pos c j := by
  obtain ⟨hp, hi, hij, hj⟩ := piece_bounds v
  rw [pos_on c hi (hij.le.trans hj), pos_on c (hi.trans hij.le) hj]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (u_lt hi hij) (sub_pos.mpr (node_lt hp))) _

private theorem pos_mono (hij : i ≤ j) (hj : j ≤ count c) : pos c i ≤ pos c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (pos_lt (valid_iff.mpr ⟨by omega, hj, by simp⟩)).le

theorem pos_mem (c : Case) {i : ℕ} (h : i ≤ count c) : pos c i ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(pos_zero c).symm.trans_le (pos_mono (Nat.zero_le i) h),
    (pos_mono h le_rfl).trans_eq (pos_count c)⟩

private theorem pos_between (v : valid c i j = true) {s : ℝ}
    (hs : s ∈ Ioo (pos c i) (pos c j)) :
    s ∈ Ioo (node c (i / 16384)) (node c (i / 16384 + 1)) := by
  obtain ⟨hp, hi, hij, hj⟩ := piece_bounds v
  have hw := sub_pos.mpr (node_lt hp)
  rw [pos_on c hi (hij.le.trans hj), pos_on c (hi.trans hij.le) hj] at hs
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hw.le ?_)) hs.1,
    lt_of_lt_of_le hs.2 ?_⟩
  · unfold u
    positivity
  · have h : u (i / 16384) j ≤ 1 := by
      unfold u
      rw [div_le_iff₀ (by norm_num), one_mul]
      exact_mod_cast (show j - i / 16384 * 16384 ≤ 16384 by omega)
    linarith only [mul_le_mul_of_nonneg_left h hw.le]

end

/-- Value and total change of the material on a single piece. Both numbers are
integers even for the narrow ramps. -/
def base (c : Case) (p : ℕ) : ℤ :=
  if c.ramp then
    if p = 0 ∨ p = 3 then 0 else if p < 3 then 1 else -1
  else if p = 0 then 1 else -1

def delta (c : Case) (p : ℕ) : ℤ :=
  if c.ramp then
    if p = 0 ∨ p = 5 then 1 else if p = 2 ∨ p = 3 then -1 else 0
  else 0

def sign (c : Case) (p : ℕ) : ℤ := if 2 * p < pieces c then 1 else -1

variable {c : Case} {i j p : ℕ}

private theorem K_piece (hp : p < pieces c) {s : ℝ}
    (hs : s ∈ Ioo (node c p) (node c (p + 1))) :
    (K c s - base c p) * (node c (p + 1) - node c p) =
      delta c p * (s - node c p) := by
  have hw := w_pos c
  have hh := w_lt_half c
  cases hr : c.ramp <;> simp [pieces, hr] at hp <;> interval_cases p <;>
    norm_num [node, hr, mem_Ioo, K, base, delta] at hs ⊢ <;>
    split_ifs <;> norm_num <;> first | exfalso; linarith | field_simp <;> ring

private theorem φ_piece (hp : p < pieces c) {s : ℝ}
    (hs : s ∈ Ioo (node c p) (node c (p + 1))) :
    φ s = 4 * Real.sqrt 3 * (1 / 4 + sign c p * (s - 1 / 2)) := by
  have hw := w_pos c
  have hh := w_lt_half c
  cases hr : c.ramp <;> simp [pieces, hr] at hp <;> interval_cases p <;>
    norm_num [node, hr, mem_Ioo, φ, sign, pieces] at hs ⊢ <;>
    first | rw [abs_of_neg (by linarith)]; ring | rw [abs_of_pos (by linarith)]; ring

def nodeB (c : Case) (p : ℕ) : Band :=
  let hw := (wB c).mul (Band.pt 1 2)
  match c.ramp, p with
  | false, 0 => Band.pt 0
  | false, 1 => Band.pt 1 2
  | false, _ => Band.pt 1
  | true, 0 => Band.pt 0
  | true, 1 => hw
  | true, 2 => (Band.pt 1 2).add hw.neg
  | true, 3 => Band.pt 1 2
  | true, 4 => (Band.pt 1 2).add hw
  | true, 5 => (Band.pt 1).add hw.neg
  | true, _ => Band.pt 1

private theorem half_holds : (Band.pt 1 2).Holds (1 / 2) := by
  simpa using Band.point 1 2 (by decide)

private theorem quarter_holds : (Band.pt 1 4).Holds (1 / 4) := by
  simpa using Band.point 1 4 (by decide)

private theorem nodeB_holds (hp : p ≤ pieces c) : (nodeB c p).Holds (node c p) := by
  have hw : ((wB c).mul (Band.pt 1 2)).Holds (w c / 2) := by
    simpa only [mul_one_div] using (wB_holds c).mul half_holds
  cases hr : c.ramp <;> simp [pieces, hr] at hp <;> interval_cases p <;>
    simp only [nodeB, node, hr]
  all_goals
    first
    | exact Band.zero
    | exact Band.one
    | exact half_holds
    | exact hw
    | exact half_holds.sub hw
    | exact half_holds.add hw
    | exact Band.one.sub hw

def uB (p i : ℕ) : Band := Band.pt ↑(i - p * 16384) 16384

def duB (i j : ℕ) : Band := Band.pt ↑(j - i) 16384

def spanB (c : Case) (p : ℕ) : Band := (nodeB c (p + 1)).add (nodeB c p).neg

def posB (c : Case) (i : ℕ) : Band :=
  let p := i / 16384
  (nodeB c p).add ((spanB c p).mul (uB p i))

def hB (c : Case) (i j : ℕ) : Band :=
  ((spanB c (i / 16384)).mul (duB i j)).outward (10^24)

def kB (c : Case) (i _j : ℕ) : Band :=
  let p := i / 16384
  (Band.pt (base c p)).add ((Band.pt (delta c p)).mul (uB p i))

def dkB (c : Case) (i j : ℕ) : Band :=
  (Band.pt (delta c (i / 16384))).mul (duB i j)

def scaleB : Band := (Band.pt 4).mul rootB

def phiB (c : Case) (i _j : ℕ) : Band :=
  let t := (posB c i).add (Band.pt 1 2).neg
  let χ := (Band.pt 1 4).add ((Band.pt (sign c (i / 16384))).mul t)
  (scaleB.mul χ).outward (10^24)

def dphiB (c : Case) (i j : ℕ) : Band :=
  ((scaleB.mul (Band.pt (sign c (i / 16384)))).mul (hB c i j)).outward (10^24)

private theorem uB_holds (p i : ℕ) : (uB p i).Holds (u p i) := by
  simpa [u, uB] using Band.point ↑(i - p * 16384) 16384 (by decide)

private theorem duB_holds (hi : p * 16384 ≤ i) (hij : i < j) :
    (duB i j).Holds (u p j - u p i) := by
  have hh : u p j - u p i = ((j - i : ℕ) : ℝ) / 16384 := by
    rw [u, u, Nat.cast_sub (hi.trans hij.le), Nat.cast_sub hi, Nat.cast_sub hij.le]
    ring
  rw [hh]
  simpa [duB] using Band.point ↑(j - i) 16384 (by decide)

private theorem spanB_holds (hp : p < pieces c) :
    (spanB c p).Holds (node c (p + 1) - node c p) :=
  (nodeB_holds hp).sub (nodeB_holds hp.le)

theorem posB_holds (v : valid c i j = true) : (posB c i).Holds (pos c i) :=
  (nodeB_holds (piece_bounds v).1.le).add
    ((spanB_holds (piece_bounds v).1).mul (uB_holds _ _))

theorem hB_holds (v : valid c i j = true) : (hB c i j).Holds (pos c j - pos c i) := by
  obtain ⟨hp, hi, hij, hj⟩ := piece_bounds v
  rw [pos_on c hi (hij.le.trans hj), pos_on c (hi.trans hij.le) hj,
    add_sub_add_left_eq_sub, ← mul_sub]
  exact ((spanB_holds hp).mul (duB_holds hi hij)).outward (by decide)

private theorem scaleB_holds : scaleB.Holds (4 * Real.sqrt 3) := by
  simpa [scaleB] using (int_holds 4).mul rootB_holds

private theorem affine_K (v : valid c i j = true) {s t : ℝ}
    (hs : s ∈ Ioo (pos c i) (pos c j)) (ht : s = pos c i + (pos c j - pos c i) * t) :
    let p := i / 16384
    K c s = (base c p + delta c p * u p i) + delta c p * (u p j - u p i) * t := by
  intro p
  obtain ⟨hp, hi, hij, hj⟩ := piece_bounds v
  have hk := K_piece hp (pos_between v hs)
  have hn : s - node c p = (node c (p + 1) - node c p) *
      (u p i + (u p j - u p i) * t) := by
    rw [ht, pos_on c hi (hij.le.trans hj), pos_on c (hi.trans hij.le) hj]
    dsimp only [p]
    ring
  rw [hn] at hk
  have he : K c s - base c p = delta c p * (u p i + (u p j - u p i) * t) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (node_lt hp).ne')
    rw [hk]
    dsimp only [p]
    ring
  linarith only [he]

/-- The local coordinate runs from zero to one on the requested subpanel.
In particular the material increments retain the exact rational ramp labels. -/
theorem affine (v : valid c i j = true) :
    ∃ k dk r dr : ℝ, (kB c i j).Holds k ∧ (dkB c i j).Holds dk ∧
      (phiB c i j).Holds r ∧ (dphiB c i j).Holds dr ∧
      ∀ s ∈ Ioo (pos c i) (pos c j),
        K c s = k + dk * ((s - pos c i) / (pos c j - pos c i)) ∧
        φ s = r + dr * ((s - pos c i) / (pos c j - pos c i)) := by
  let p := i / 16384
  obtain ⟨hp, hi, hij, _⟩ := piece_bounds v
  have hk := (int_holds (base c p)).add ((int_holds (delta c p)).mul (uB_holds p i))
  have hdk := (int_holds (delta c p)).mul (duB_holds hi hij)
  have hχ := quarter_holds.add ((int_holds (sign c p)).mul ((posB_holds v).sub half_holds))
  have hr := scaleB_holds.mul hχ
  have hdr := (scaleB_holds.mul (int_holds (sign c p))).mul (hB_holds v)
  refine ⟨_, _, _, _, hk, hdk, hr.outward (by decide), hdr.outward (by decide), ?_⟩
  intro s hs
  let t := (s - pos c i) / (pos c j - pos c i)
  have ht : s = pos c i + (pos c j - pos c i) * t := by
    unfold t
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (pos_lt v).ne')]
    ring
  refine ⟨affine_K v hs ht, ?_⟩
  rw [φ_piece hp (pos_between v hs)]
  dsimp only [p]
  nth_rw 1 [ht]
  unfold t
  ring

end Mhd.HallReversal.Profile
