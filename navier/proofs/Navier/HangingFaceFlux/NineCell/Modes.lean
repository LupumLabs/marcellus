import Navier.HangingFaceFlux.NineCell.Dimensions
import Navier.HangingFaceFlux.Quadtree.RingComposition

/-! N2, N3a and N3b: the hanging-face defect against the patterns `σ_b`, `σ_c`, `σ_b σ_c`
(`walsh`, `defect_eq_modes`), the patch bounds `gapForm_le_normSq` and `weak_to_native_repair`
with coefficients `gapCost`, the near-layer bound `nearCost_le` with coefficients `nearCost`, and
the planar comparisons `dipole_nearCost_eq_two_dim` and `two_dim_chart_split_cost`. Lower bounds
are certified by multipliers through `inner_eq_zero_of_cert`. -/

namespace Navier.HangingFaceFlux.NineCell

/-! ## Orthogonality certificates -/

/-- The other face on the same axis. -/
def partner : Face → Face := ![1, 0, 3, 2, 5, 4]

/-- Coefficients of the linear form `d ↦ inner g d`. -/
def massCoeff (g : Field) : Field := fun K f => side K ^ 3 * (2 * g K f + g K (partner f)) / 6

theorem bil_eq (f g : Face → ℚ) : bil f g = ∑ e : Face, (2 * f e + f (partner e)) * g e / 6 := by
  have l0 : lo 0 = 0 := rfl
  have l1 : lo 1 = 2 := rfl
  have l2 : lo 2 = 4 := rfl
  have h0 : hi 0 = 1 := rfl
  have h1 : hi 1 = 3 := rfl
  have h2 : hi 2 = 5 := rfl
  have p0 : partner 0 = 1 := rfl
  have p1 : partner 1 = 0 := rfl
  have p2 : partner 2 = 3 := rfl
  have p3 : partner 3 = 2 := rfl
  have p4 : partner 4 = 5 := rfl
  have p5 : partner 5 = 4 := rfl
  rw [bil, Fin.sum_univ_three, Fin.sum_univ_six, l0, l1, l2, h0, h1, h2, p0, p1, p2, p3, p4, p5]
  simp only [axisForm]
  ring

theorem inner_eq_pair (g d : Field) : inner g d = pair (massCoeff g) d := by
  unfold inner pair massCoeff
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [bil_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-- If on `S` the mass coefficients of `g` equal the combination `μ` of the row coefficients, then
`inner g d = 0` for every `d` that vanishes off `S` and at which every row evaluates to zero. -/
theorem inner_eq_zero_of_cert {ι : Type*} [Fintype ι] (rows : ι → Row) (μ : ι → ℚ) (g : Field)
    (S : Cell → Face → Prop)
    (h : ∀ K f, S K f → massCoeff g K f = (∑ i, μ i • Row.coeff (rows i)) K f)
    {d : Field} (hd : ∀ K f, ¬ S K f → d K f = 0) (hr : ∀ i, Row.eval (rows i) d = 0) :
    inner g d = 0 := by
  classical
  have e : pair (massCoeff g) d = pair (∑ i, μ i • Row.coeff (rows i)) d := by
    unfold pair
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun f _ => ?_
    by_cases hS : S K f
    · rw [h K f hS]
    · rw [hd K f hS, mul_zero, mul_zero]
  have lin : ∀ (s : Finset ι), pair (∑ i ∈ s, μ i • Row.coeff (rows i)) d =
      ∑ i ∈ s, μ i * pair (Row.coeff (rows i)) d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [pair]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1; congr 1; funext K; congr 1; funext f; ring
  rw [inner_eq_pair, e, lin]
  simp [← Row.eval_eq_pair, hr]

/-! ## The gap on the whole patch -/

/-- The `σ_b` gap field (`gap_mem`, `defect_gap`, `normSq_gap`). -/
def gapY : Field :=
  ![![0, 0, 0, 0, 0, 0],
    ![1, 1/8, 0, 7/8, 0, 0],
    ![1/8, 0, 0, 1/8, 0, 0],
    ![-1, -1/8, 7/8, 0, 0, 0],
    ![-1/8, 0, 1/8, 0, 0, 0],
    ![1, 1/8, 0, 7/8, 0, 0],
    ![1/8, 0, 0, 1/8, 0, 0],
    ![-1, -1/8, 7/8, 0, 0, 0],
    ![-1/8, 0, 1/8, 0, 0, 0]]

def gapYMu : Fin 49 → ℚ := ![
  -1/96, 1/96, -1/96, 1/96, 0, 0, 0, 0, -7/192, -1/192, 7/192, 1/192, 31/384, 31/384, -31/384,
  -31/384, 0, 0, 0, 0, 0, 7/128, 7/192, -1/384, 1/128, 1/192, 7/128, -7/192, 1/384, 1/128, -1/192,
  7/128, -7/192, -1/384, 1/128, -1/192, 7/128, 7/192, 1/384, 1/128, 1/192, 7/192, 1/192, -7/192,
  -1/192, 7/192, 1/192, -7/192, -1/192]

/-- The `σ_c` gap field (`gap_mem`, `defect_gap`, `normSq_gap`). -/
def gapZ : Field :=
  ![![0, 0, 0, 0, 0, 0],
    ![1, 1/8, 0, 0, 0, 7/8],
    ![1/8, 0, 0, 0, 0, 1/8],
    ![1, 1/8, 0, 0, 0, 7/8],
    ![1/8, 0, 0, 0, 0, 1/8],
    ![-1, -1/8, 0, 0, 7/8, 0],
    ![-1/8, 0, 0, 0, 1/8, 0],
    ![-1, -1/8, 0, 0, 7/8, 0],
    ![-1/8, 0, 0, 0, 1/8, 0]]

def gapZMu : Fin 49 → ℚ := ![
  -1/96, -1/96, 1/96, 1/96, -7/192, -1/192, 7/192, 1/192, 0, 0, 0, 0, 31/384, -31/384, 31/384,
  -31/384, 0, 0, 0, 0, 0, 7/192, 7/128, -1/384, 1/192, 1/128, -7/192, 7/128, -1/384, -1/192,
  1/128, -7/192, 7/128, 1/384, -1/192, 1/128, 7/192, 7/128, 1/384, 1/192, 1/128, 7/192, 1/192,
  7/192, 1/192, -7/192, -1/192, -7/192, -1/192]

/-- The `σ_b σ_c` gap field (`gap_mem`, `defect_gap`, `normSq_gap`). -/
def gapQ : Field :=
  ![![0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1/2, 0, 1/2],
    ![0, 0, 0, 0, 0, 0],
    ![-1, 0, 1/2, 0, 0, -1/2],
    ![0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, -1/2, 1/2, 0],
    ![0, 0, 0, 0, 0, 0],
    ![1, 0, -1/2, 0, -1/2, 0],
    ![0, 0, 0, 0, 0, 0]]

def gapQMu : Fin 49 → ℚ := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/16, -1/16, -1/16, 1/16, 0, 0, 0, 0, 0, 1/32, 1/32, 0, 0,
  0, 1/32, -1/32, 0, 0, 0, -1/32, 1/32, 0, 0, 0, -1/32, -1/32, 0, 0, 0, 1/48, 0, -1/48, 0, -1/48,
  0, 1/48, 0]


def gap : Fin 3 → Field := ![gapY, gapZ, gapQ]

def gapMu : Fin 3 → Fin 49 → ℚ := ![gapYMu, gapZMu, gapQMu]

/-- The values of `normSq_gap`. -/
def gapCost : Fin 3 → ℚ := ![31 / 96, 31 / 96, 1 / 4]

theorem gap_mem (m : Fin 3) : gap m ∈ weakKernel := by
  rw [weakKernel_eq, LinearMap.mem_ker, funext_iff]
  revert m; decide +kernel

theorem defect_gap (m : Fin 3) (b c : Fin 2) : defect (gap m) b c = pattern m b c := by
  revert m b c; decide +kernel

theorem normSq_gap (m : Fin 3) : normSq (gap m) = gapCost m := by
  revert m; decide +kernel

/-- `gapY` has zero `z` normals and equal values on the layers `c = 0` and `c = 1`. -/
theorem gapY_extruded : (∀ K, gapY K (lo 2) = 0 ∧ gapY K (hi 2) = 0) ∧
    ∀ a b : Fin 2, gapY (fine a b 0) = gapY (fine a b 1) := by
  decide +kernel

theorem gap_orthogonal : ∀ m m' : Fin 3, m ≠ m' → inner (gap m) (gap m') = 0 := by
  decide +kernel

theorem gap_cert : ∀ m K f, massCoeff (gap m) K f =
    (∑ i, gapMu m (nativeIndex i) • Row.coeff (nativeKernelRows i)) K f := by
  decide +kernel

/-- `inner (gap m) n = 0` for every `n ∈ nativeKernel`. -/
theorem inner_gap_native (m : Fin 3) {n : Field} (hn : n ∈ nativeKernel) : inner (gap m) n = 0 := by
  rw [nativeKernel_eq, LinearMap.mem_ker, funext_iff] at hn
  exact inner_eq_zero_of_cert _ _ _ (fun _ _ => True) (fun K f _ => gap_cert m K f)
    (fun _ _ h => absurd trivial h) hn

/-- The `σ_b` near-layer field (`nearRepair_spec`). -/
def nearY : Field :=
  ![![0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![-1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![-1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0]]

def nearYShared : Fin 12 → ℚ := ![
  0, 0, 0, 0, -1/24, 0, -1/24, 0, -1/12, 0, 0, 0]

def nearYNet : Fin 9 → ℚ := ![
  0, 1/12, 0, 0, 0, 1/12, 0, 0, 0]

/-- The `σ_c` near-layer field (`nearRepair_spec`). -/
def nearZ : Field :=
  ![![0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0]]

def nearZShared : Fin 12 → ℚ := ![
  0, 0, 0, 0, -1/12, 0, 0, 0, -1/24, 0, -1/24, 0]

def nearZNet : Fin 9 → ℚ := ![
  0, 1/12, 0, 1/12, 0, 0, 0, 0, 0]

/-- The `σ_b σ_c` near-layer field (`nearRepair_spec`). -/
def nearQ : Field :=
  ![![0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1/2, 0, 1/2],
    ![0, 0, 0, 0, 0, 0],
    ![-1, 0, 1/2, 0, 0, -1/2],
    ![0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, -1/2, 1/2, 0],
    ![0, 0, 0, 0, 0, 0],
    ![1, 0, -1/2, 0, -1/2, 0],
    ![0, 0, 0, 0, 0, 0]]

def nearQShared : Fin 12 → ℚ := ![
  0, 0, 0, 0, 1/48, 0, 1/48, 0, 1/48, 0, 1/48, 0]

def nearQNet : Fin 9 → ℚ := ![
  0, 0, 0, -1/24, 0, -1/24, 0, 0, 0]


def nearRepair : Fin 3 → Field := ![nearY, nearZ, nearQ]

def nearCost : Fin 3 → ℚ := ![1 / 3, 1 / 3, 1 / 4]

/-- The four faces shared inside the near layer: on the half cube `(0, b, c)`, its face toward
`(0, 1 - b, c)` and its face toward `(0, b, 1 - c)`. -/
def NearInternal (K : Cell) (f : Face) : Prop :=
  ∃ b c : Fin 2, K = fine 0 b c ∧
    (f = (if b = 0 then hi 1 else lo 1) ∨ f = (if c = 0 then hi 2 else lo 2))

instance (K : Cell) (f : Face) : Decidable (NearInternal K f) := by
  unfold NearInternal; infer_instance

/-- A hanging face of a half cube. -/
def IsHanging (K : Cell) (f : Face) : Prop := ∃ b c : Fin 2, K = fine 0 b c ∧ f = lo 0

instance (K : Cell) (f : Face) : Decidable (IsHanging K f) := by unfold IsHanging; infer_instance

def nearShared : Fin 3 → Fin 12 → ℚ := ![nearYShared, nearZShared, nearQShared]

def nearNet : Fin 3 → Fin 9 → ℚ := ![nearYNet, nearZNet, nearQNet]

def nearRows : Fin 12 ⊕ Cell → Row := Sum.elim sharedRow netRow

theorem nearRepair_cert : ∀ m K f, NearInternal K f → massCoeff (nearRepair m) K f =
    (∑ i, Sum.elim (nearShared m) (nearNet m) i • Row.coeff (nearRows i)) K f := by
  decide +kernel

/-- Each `nearRepair m` vanishes off the hanging faces and `NearInternal`, equals `pattern m` on the
hanging faces, is `FineTied` and `Sourceless`, and has `normSq` equal to `nearCost m`. -/
theorem nearRepair_spec : ∀ m : Fin 3, (∀ K f, ¬ NearInternal K f → ¬ IsHanging K f →
      nearRepair m K f = 0) ∧ (∀ b c, nearRepair m (fine 0 b c) (lo 0) = pattern m b c) ∧
      FineTied (nearRepair m) ∧ Sourceless (nearRepair m) ∧ normSq (nearRepair m) = nearCost m := by
  decide +kernel

theorem net_sub (u v : Field) (K : Cell) : net (u - v) K = net u K - net v K := by
  simp only [net, Pi.sub_apply, ← Finset.sum_sub_distrib]; congr 1; funext k; ring

theorem normSq_smul (t : ℚ) (u : Field) : normSq (t • u) = t ^ 2 * normSq u := by
  unfold normSq; rw [inner_smul_left, inner_comm, inner_smul_left]; ring

/-- If `v` vanishes off the hanging faces and `NearInternal`, equals `δ * pattern m` on the hanging
faces, and is `FineTied` and `Sourceless`, then `δ ^ 2 * nearCost m ≤ normSq v`. -/
theorem nearCost_le (m : Fin 3) (δ : ℚ) {v : Field}
    (hsupp : ∀ K f, ¬ NearInternal K f → ¬ IsHanging K f → v K f = 0)
    (hdef : ∀ b c, v (fine 0 b c) (lo 0) = δ * pattern m b c) (ht : FineTied v)
    (hs : Sourceless v) : δ ^ 2 * nearCost m ≤ normSq v := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := nearRepair_spec m
  set d := v - δ • nearRepair m with hd
  have hoff : ∀ K f, ¬ NearInternal K f → d K f = 0 := by
    intro K f hK
    by_cases hH : IsHanging K f
    · obtain ⟨b, c, rfl, rfl⟩ := hH
      simp [hd, hdef, hr1]
    · simp [hd, hsupp K f hK hH, hr0 K f hK hH]
  have hrows : ∀ i, Row.eval (nearRows i) d = 0 := by
    rintro (i | K)
    · change Row.eval (sharedRow i) d = 0
      rw [sharedRow_eval]
      simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht i, hr2 i]; ring
    · change Row.eval (netRow K) d = 0
      rw [netRow_eval, hd, net_sub, hs K]
      have : net (δ • nearRepair m) K = δ * net (nearRepair m) K := by
        simp only [net, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
      rw [this, hr3 K]; ring
  have horth : inner (δ • nearRepair m) d = 0 := by
    rw [inner_smul_left, inner_eq_zero_of_cert nearRows _ _ NearInternal (nearRepair_cert m)
      hoff hrows, mul_zero]
  have hv : v = δ • nearRepair m + d := by rw [hd]; abel
  rw [hv, ← hr4, ← normSq_smul]
  exact normSq_le_of_orthogonal horth

/-- `normSq (δ • nearRepair m) = δ ^ 2 * nearCost m`. -/
theorem nearCost_attained (m : Fin 3) (δ : ℚ) : normSq (δ • nearRepair m) = δ ^ 2 * nearCost m := by
  rw [normSq_smul, (nearRepair_spec m).2.2.2.2]

/-! ## The gap form on the patch -/

theorem defect_sub (u v : Field) (b c : Fin 2) :
    defect (u - v) b c = defect u b c - defect v b c := by
  simp only [defect, Pi.sub_apply]; ring

theorem defect_smul (t : ℚ) (u : Field) (b c : Fin 2) : defect (t • u) b c = t * defect u b c := by
  simp only [defect, Pi.smul_apply, smul_eq_mul]; ring

theorem defect_add (u v : Field) (b c : Fin 2) :
    defect (u + v) b c = defect u b c + defect v b c := by
  simp only [defect, Pi.add_apply]; ring

/-- If `d` sums to zero over the four subfaces, `d b c` is the combination of the three
patterns with coefficients the averages of `d` against them. -/
theorem walsh (d : Fin 2 → Fin 2 → ℚ) (h : ∑ b, ∑ c, d b c = 0) (b c : Fin 2) :
    d b c = ∑ m, ((∑ b', ∑ c', pattern m b' c' * d b' c') / 4) * pattern m b c := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three] at h ⊢
  fin_cases b <;> fin_cases c <;> simp [pattern, sgn] <;> linarith

theorem defect_sum_zero {u : Field} (hu : WeakTie u) : ∑ b, ∑ c, defect u b c = 0 := by
  simp only [WeakTie, Fin.sum_univ_two] at hu
  simp only [defect, Fin.sum_univ_two]; linarith

theorem defect_eq_modes {u : Field} (hu : WeakTie u) (b c : Fin 2) :
    defect u b c = ∑ m, amplitude u m * pattern m b c := walsh _ (defect_sum_zero hu) b c

/-- The combination of the three gap fields with amplitudes `A`. -/
def gapField (A : Fin 3 → ℚ) : Field := ∑ m, A m • gap m

theorem defect_gapField (A : Fin 3 → ℚ) (b c : Fin 2) :
    defect (gapField A) b c = ∑ m, A m * pattern m b c := by
  simp only [gapField, Fin.sum_univ_three, defect_add, defect_smul, defect_gap]

theorem gapField_mem (A : Fin 3 → ℚ) : gapField A ∈ weakKernel :=
  Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (gap_mem m)

/-- `Σ m, gapCost m * A m ^ 2`, with `gapCost = 31/96, 31/96, 1/4`. -/
def gapForm (A : Fin 3 → ℚ) : ℚ := ∑ m, gapCost m * A m ^ 2

theorem inner_add_right (u v v' : Field) : inner u (v + v') = inner u v + inner u v' := by
  rw [inner_comm, inner_add_left, inner_comm v, inner_comm v']

theorem inner_smul_right (t : ℚ) (u v : Field) : inner u (t • v) = t * inner u v := by
  rw [inner_comm, inner_smul_left, inner_comm]

theorem normSq_gapField (A : Fin 3 → ℚ) : normSq (gapField A) = gapForm A := by
  have o := gap_orthogonal
  have o01 := o 0 1 (by decide); have o02 := o 0 2 (by decide); have o12 := o 1 2 (by decide)
  have o10 : inner (gap 1) (gap 0) = 0 := by rw [inner_comm]; exact o01
  have o20 : inner (gap 2) (gap 0) = 0 := by rw [inner_comm]; exact o02
  have o21 : inner (gap 2) (gap 1) = 0 := by rw [inner_comm]; exact o12
  have n0 := normSq_gap 0; have n1 := normSq_gap 1; have n2 := normSq_gap 2
  simp only [normSq] at n0 n1 n2
  simp only [gapField, gapForm, normSq, Fin.sum_univ_three, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, o01, o02, o12, o10, o20, o21, n0, n1, n2]
  ring

theorem inner_gapField_native (A : Fin 3 → ℚ) {n : Field} (hn : n ∈ nativeKernel) :
    inner (gapField A) n = 0 := by
  simp only [gapField, Fin.sum_univ_three, inner_add_left, inner_smul_left,
    inner_gap_native _ hn, mul_zero, add_zero]

theorem nativeTie_of_defect {u : Field} (h : ∀ b c, defect u b c = 0) : NativeTie u :=
  fun b c => sub_eq_zero.mp (h b c)

/-- For `v ∈ weakKernel`: `v - gapField (amplitude v) ∈ nativeKernel` and
`gapForm (amplitude v) ≤ normSq v`. -/
theorem gapForm_le_normSq {v : Field} (hv : v ∈ weakKernel) :
    v - gapField (amplitude v) ∈ nativeKernel ∧ gapForm (amplitude v) ≤ normSq v := by
  have hw : v - gapField (amplitude v) ∈ weakKernel := Submodule.sub_mem _ hv (gapField_mem _)
  have hw1 := (Submodule.mem_inf.mp hw).1
  have hv1 := (Submodule.mem_inf.mp hv).1
  have hn : v - gapField (amplitude v) ∈ nativeKernel := by
    refine Submodule.mem_inf.mpr ⟨⟨hw1.1, nativeTie_of_defect fun b c => ?_⟩,
      (Submodule.mem_inf.mp hw).2⟩
    rw [defect_sub, defect_gapField, defect_eq_modes hv1.2, sub_self]
  refine ⟨hn, ?_⟩
  have key : ∀ g w : Field, g + (w - g) = w := fun g w => by abel
  have h := normSq_le_of_orthogonal (inner_gapField_native (amplitude v) hn)
  rw [key] at h
  rw [← normSq_gapField]; exact h

/-- For `u ∈ weakSpace`: every `k ∈ weakKernel` with `u + k ∈ nativeSpace` has
`gapForm (amplitude u) ≤ normSq k`; and `k = -gapField (amplitude u)` lies in `weakKernel`, has
`u + k ∈ nativeSpace` and `normSq k = gapForm (amplitude u)`. -/
theorem weak_to_native_repair {u : Field} (hu : u ∈ weakSpace) :
    (∀ k ∈ weakKernel, u + k ∈ nativeSpace → gapForm (amplitude u) ≤ normSq k) ∧
      -gapField (amplitude u) ∈ weakKernel ∧ u + -gapField (amplitude u) ∈ nativeSpace ∧
      normSq (-gapField (amplitude u)) = gapForm (amplitude u) := by
  have amp_neg : ∀ k ∈ weakKernel, u + k ∈ nativeSpace → amplitude k = -amplitude u := by
    intro k _ hk
    funext m
    have h0 : ∀ b c, defect k b c = -defect u b c := fun b c => by
      have := sub_eq_zero.mpr (hk.2 b c)
      rw [← defect, defect_add] at this; linarith
    simp only [amplitude, h0, Pi.neg_apply]
    simp only [Fin.sum_univ_two]; ring
  refine ⟨fun k hk hn => ?_, Submodule.neg_mem _ (gapField_mem _), ?_, ?_⟩
  · have := (gapForm_le_normSq hk).2
    rwa [amp_neg k hk hn, show gapForm (-amplitude u) = gapForm (amplitude u) by
      simp [gapForm]] at this
  · have hs : u + -gapField (amplitude u) ∈ weakSpace :=
      Submodule.add_mem _ hu (Submodule.neg_mem _ (gapField_mem _).1)
    refine ⟨hs.1, nativeTie_of_defect fun b c => ?_⟩
    rw [← sub_eq_add_neg, defect_sub, defect_gapField, defect_eq_modes hu.2, sub_self]
  · rw [show -gapField (amplitude u) = (-1 : ℚ) • gapField (amplitude u) by simp, normSq_smul,
      normSq_gapField]; ring

/-! ## Two-dimensional values -/

open Quadtree in
/-- `nearCost 0` equals the `Quadtree.energy` of the unit east split of the unit square on its
near pair, the value of `ringCost_eq` at side one; `nearCost 1 = nearCost 0` and
`nearCost 2 < nearCost 0`. -/
theorem dipole_nearCost_eq_two_dim :
    nearCost 0 = Quadtree.energy [(near .east ⟨0, 0, 0⟩).1, (near .east ⟨0, 0, 0⟩).2]
      ((1 : ℚ) • split .east ⟨0, 0, 0⟩) 0 ∧ nearCost 1 = nearCost 0 ∧ nearCost 2 < nearCost 0 := by
  refine ⟨?_, rfl, by decide +kernel⟩
  rw [ringCost_eq]; norm_num [nearCost, Quadtree.side]

open Quadtree in
/-- On `chartCells ⟨1, 0, 0⟩ .east`, the `Quadtree.energy` against zero of
`t • circ ⟨1, 1, 0⟩ + split .east ⟨1, 1, 0⟩` is at least `31/384` for every `t` and equals it at
`t = 1/8`; and `gapCost 0 = 4 * (31 / 384)`. -/
theorem two_dim_chart_split_cost :
    (∀ t : ℚ, 31 / 384 ≤ Quadtree.energy (chartCells ⟨1, 0, 0⟩ .east)
      ((0 : Quadtree.Field) + t • circ ⟨1, 1, 0⟩ + (1 : ℚ) • split .east ⟨1, 1, 0⟩) 0) ∧
    Quadtree.energy (chartCells ⟨1, 0, 0⟩ .east)
      ((0 : Quadtree.Field) + (1 / 8 : ℚ) • circ ⟨1, 1, 0⟩ + (1 : ℚ) • split .east ⟨1, 1, 0⟩) 0 =
        31 / 384 ∧ gapCost 0 = 4 * (31 / 384) := by
  have e (t : ℚ) := Quadtree.energy_add_two (chartCells ⟨1, 0, 0⟩ .east) 0 0 (circ ⟨1, 1, 0⟩)
    (split .east ⟨1, 1, 0⟩) t 1
  have hcc : Quadtree.inner (chartCells ⟨1, 0, 0⟩ .east) (circ ⟨1, 1, 0⟩) (circ ⟨1, 1, 0⟩) =
      1 / 6 := by
    decide +kernel
  have hcs : Quadtree.inner (chartCells ⟨1, 0, 0⟩ .east) (circ ⟨1, 1, 0⟩) (split .east ⟨1, 1, 0⟩) =
      -1 / 48 := by decide +kernel
  have hss : Quadtree.inner (chartCells ⟨1, 0, 0⟩ .east) (split .east ⟨1, 1, 0⟩)
      (split .east ⟨1, 1, 0⟩) = 1 / 12 := by decide +kernel
  have h00 : Quadtree.energy (chartCells ⟨1, 0, 0⟩ .east) 0 0 = 0 := by decide +kernel
  have hz : Quadtree.inner (chartCells ⟨1, 0, 0⟩ .east) (0 - 0) (circ ⟨1, 1, 0⟩) = 0 ∧
      Quadtree.inner (chartCells ⟨1, 0, 0⟩ .east) (0 - 0) (split .east ⟨1, 1, 0⟩) = 0 := by
    constructor <;> decide +kernel
  refine ⟨fun t => ?_, ?_, by norm_num [gapCost]⟩
  · rw [e t, hcc, hcs, hss, h00, hz.1, hz.2]; nlinarith [sq_nonneg (t - 1 / 8)]
  · rw [e, hcc, hcs, hss, h00, hz.1, hz.2]; norm_num

end Navier.HangingFaceFlux.NineCell
