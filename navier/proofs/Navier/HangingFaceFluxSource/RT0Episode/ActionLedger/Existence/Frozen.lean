import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Compact

/-! # Frozen discrete action

On the uniform partition of `[a, b]` into `N` cells of length `h = (b - a)/N` the frozen sum is
`∑ₖ Δₖᵀ G(x_k) Δₖ / h` with `x_k` the state at the left node. For a semidefinite form `Q` and
square-integrable `v`, `Q(∫ v) ≤ h ∫ Q(v)` on a cell of length `h` (Jensen through
`Q(h v - w) ≥ 0`), and freezing the metric at `x` instead of `y` changes `Q(v)` by at most
`osc(x, y) |v|²`, `osc(x, y) = |Δg₁₁| + |Δg₁₂| + |Δg₂₂|` the summed coefficient differences. So
for `G` elliptic on `K`, `a < b` and `N ≥ 1`, the frozen sum of an admissible path is at most its
action plus `η ∫ |r'|²` when on each cell `osc` between the state at the left node and the state
at every time of the cell is at most `η`. The action density is continuous in states along a set
on which the coefficients are continuous, so for a fixed partition the frozen sum is continuous
in nodal states there.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

/-- The `k`-th node of the uniform partition of `[a, b]` into `N` cells. -/
def node (a b : ℝ) (N k : ℕ) : ℝ := a + k * ((b - a) / N)

/-- Frozen discrete action: the metric frozen at the left node of each cell. -/
def frozenSum (G : SlabMetric) (r : ℝ → Coord) (a b : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    G.energy (r (node a b N k)) (r (node a b N (k + 1)) - r (node a b N k)) / ((b - a) / N)

/-- The summed coefficient differences `|Δg₁₁| + |Δg₁₂| + |Δg₂₂|` between two states. -/
def osc (G : SlabMetric) (x y : Coord) : ℝ :=
  |G.g₁₁ x - G.g₁₁ y| + |G.g₁₂ x - G.g₁₂ y| + |G.g₂₂ x - G.g₂₂ y|

/-! ## Nodes -/

section Nodes

variable {a b : ℝ} {N : ℕ}

theorem node_zero : node a b N 0 = a := by simp [node]

theorem node_last (hN : N ≠ 0) : node a b N N = b := by
  simp only [node]
  field_simp
  ring

theorem node_succ (k : ℕ) : node a b N (k + 1) = node a b N k + (b - a) / N := by
  simp only [node]
  push_cast
  ring

theorem node_mono (hab : a ≤ b) : Monotone (node a b N) := fun k j hkj => by
  simp only [node]
  have : 0 ≤ (b - a) / N := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkj : (k : ℝ) ≤ j) this
  linarith

theorem node_mem (hab : a ≤ b) {k : ℕ} (hk : k ≤ N) : node a b N k ∈ Icc a b := by
  simp only [node, mem_Icc]
  have hba : 0 ≤ b - a := by linarith
  constructor
  · have : 0 ≤ (k : ℝ) * ((b - a) / N) := mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg hba (Nat.cast_nonneg _))
    linarith
  · have : (k : ℝ) * ((b - a) / N) ≤ b - a := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h
        simp at hk
        simp [hk, hba]
      · rw [mul_div_assoc', mul_comm, mul_div_assoc]
        have : (k : ℝ) / N ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 hk) (Nat.cast_nonneg _)
        nlinarith
    linarith

end Nodes

/-! ## Algebra of the action density -/

theorem energy_expand (G : SlabMetric) (x v : Coord) :
    G.energy x v = G.g₁₁ x * v.1 ^ 2 + 2 * G.g₁₂ x * (v.1 * v.2) + G.g₂₂ x * v.2 ^ 2 := by
  simp only [SlabMetric.energy, SlabMetric.form]
  ring

theorem energy_sub_smul (G : SlabMetric) (x v w : Coord) (h : ℝ) :
    G.energy x (h • v - w) = h ^ 2 * G.energy x v - 2 * h * G.form x v w + G.energy x w := by
  simp only [SlabMetric.energy, SlabMetric.form, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

/-- `|vᵀ (G(x) - G(y)) v| ≤ osc(x, y) |v|²`. -/
theorem energy_sub_le (G : SlabMetric) (x y v : Coord) :
    |G.energy x v - G.energy y v| ≤ osc G x y * sqNorm v := by
  set d₁ := G.g₁₁ x - G.g₁₁ y
  set d₂ := G.g₁₂ x - G.g₁₂ y
  set d₃ := G.g₂₂ x - G.g₂₂ y
  have e : G.energy x v - G.energy y v = d₁ * v.1 ^ 2 + d₂ * (2 * v.1 * v.2) + d₃ * v.2 ^ 2 := by
    rw [energy_expand, energy_expand]
    ring
  have cross : |2 * v.1 * v.2| ≤ v.1 ^ 2 + v.2 ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v.1 - v.2), sq_nonneg (v.1 + v.2)]
  rw [e, osc, sqNorm]
  calc |d₁ * v.1 ^ 2 + d₂ * (2 * v.1 * v.2) + d₃ * v.2 ^ 2|
      ≤ |d₁ * v.1 ^ 2| + |d₂ * (2 * v.1 * v.2)| + |d₃ * v.2 ^ 2| := abs_add_three _ _ _
    _ = |d₁| * v.1 ^ 2 + |d₂| * |2 * v.1 * v.2| + |d₃| * v.2 ^ 2 := by
        rw [abs_mul d₁, abs_mul d₂, abs_mul d₃, abs_of_nonneg (sq_nonneg v.1),
          abs_of_nonneg (sq_nonneg v.2)]
    _ ≤ (|d₁| + |d₂| + |d₃|) * (v.1 ^ 2 + v.2 ^ 2) := by
        nlinarith [abs_nonneg d₁, abs_nonneg d₂, abs_nonneg d₃, sq_nonneg v.1, sq_nonneg v.2,
          mul_le_mul_of_nonneg_left cross (abs_nonneg d₂)]

/-- Square-integrable rates make every constant-coefficient action density integrable. -/
theorem energy_const_intervalIntegrable (G : SlabMetric) (x : Coord) {ρ : ℝ → Coord} {s t : ℝ}
    (sq₁ : IntervalIntegrable (fun u => (rate ρ u).1 ^ 2) volume s t)
    (sq₂ : IntervalIntegrable (fun u => (rate ρ u).2 ^ 2) volume s t) :
    IntervalIntegrable (fun u => G.energy x (rate ρ u)) volume s t := by
  have cross : IntervalIntegrable (fun u => (rate ρ u).1 * (rate ρ u).2) volume s t := by
    refine ((sq₁.add sq₂).div_const 2).mono_fun'
      ((measurable_deriv _).mul (measurable_deriv _)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    show ‖(rate ρ u).1 * (rate ρ u).2‖ ≤ ((rate ρ u).1 ^ 2 + (rate ρ u).2 ^ 2) / 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ((rate ρ u).1 - (rate ρ u).2),
      sq_nonneg ((rate ρ u).1 + (rate ρ u).2)]
  have e : (fun u => G.energy x (rate ρ u)) = fun u => G.g₁₁ x * (rate ρ u).1 ^ 2 +
      2 * G.g₁₂ x * ((rate ρ u).1 * (rate ρ u).2) + G.g₂₂ x * (rate ρ u).2 ^ 2 :=
    funext fun u => energy_expand G x _
  rw [e]
  exact ((sq₁.const_mul _).add (cross.const_mul _)).add (sq₂.const_mul _)

/-- **Jensen on a cell.** For a form semidefinite at `x` and `ρ` absolutely continuous on
`[s, t]`, `s < t`, with square-integrable rates there, `Q(ρ t - ρ s) ≤ (t - s) ∫ₛᵗ Q(ρ')`. -/
theorem energy_increment_le (G : SlabMetric) {x : Coord} (psd : ∀ v, 0 ≤ G.energy x v)
    {ρ : ℝ → Coord} {s t : ℝ} (hst : s < t) (hac : AC ρ s t)
    (sq₁ : IntervalIntegrable (fun u => (rate ρ u).1 ^ 2) volume s t)
    (sq₂ : IntervalIntegrable (fun u => (rate ρ u).2 ^ 2) volume s t) :
    G.energy x (ρ t - ρ s) ≤ (t - s) * ∫ u in s..t, G.energy x (rate ρ u) := by
  set w := ρ t - ρ s
  set h := t - s
  have hh : 0 < h := sub_pos.2 hst
  have i₁ : IntervalIntegrable (fun u => (rate ρ u).1) volume s t :=
    hac.first.intervalIntegrable_deriv
  have i₂ : IntervalIntegrable (fun u => (rate ρ u).2) volume s t :=
    hac.second.intervalIntegrable_deriv
  have d₁ : ∫ u in s..t, (rate ρ u).1 = w.1 := hac.first.integral_deriv_eq_sub
  have d₂ : ∫ u in s..t, (rate ρ u).2 = w.2 := hac.second.integral_deriv_eq_sub
  have iE := energy_const_intervalIntegrable G x sq₁ sq₂
  have eB : (fun u => G.form x (rate ρ u) w) = fun u =>
      (G.g₁₁ x * w.1 + G.g₁₂ x * w.2) * (rate ρ u).1 +
        (G.g₁₂ x * w.1 + G.g₂₂ x * w.2) * (rate ρ u).2 := by
    funext u
    simp only [SlabMetric.form]
    ring
  have iB : IntervalIntegrable (fun u => G.form x (rate ρ u) w) volume s t := by
    rw [eB]
    exact (i₁.const_mul _).add (i₂.const_mul _)
  have lin : ∫ u in s..t, G.form x (rate ρ u) w = G.energy x w := by
    rw [eB, intervalIntegral.integral_add (i₁.const_mul _) (i₂.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, d₁, d₂]
    simp only [SlabMetric.energy, SlabMetric.form]
    ring
  have pt : ∀ u ∈ Icc s t, 2 * G.form x (rate ρ u) w ≤
      h * G.energy x (rate ρ u) + G.energy x w / h := by
    intro u _
    have := psd (h • rate ρ u - w)
    rw [energy_sub_smul] at this
    have key : 2 * G.form x (rate ρ u) w * h ≤ h * G.energy x (rate ρ u) * h + G.energy x w := by
      nlinarith
    have e : h * G.energy x (rate ρ u) + G.energy x w / h =
        (h * G.energy x (rate ρ u) * h + G.energy x w) / h := by
      field_simp
    rw [e, le_div_iff₀ hh]
    exact key
  have int := intervalIntegral.integral_mono_on hst.le (iB.const_mul 2)
    ((iE.const_mul h).add intervalIntegrable_const) pt
  rw [intervalIntegral.integral_const_mul, lin,
    intervalIntegral.integral_add (iE.const_mul h) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at int
  have : (t - s) * (G.energy x w / h) = G.energy x w := by
    have hne : h ≠ 0 := hh.ne'
    change h * (G.energy x w / h) = G.energy x w
    field_simp
  linarith

/-- **Frozen sum versus action.** Let `G` be elliptic on `K`, `a < b`, `ρ` admissible on `[a, b]`
in `K` and `N ≥ 1`. If on every cell `osc` between the state at the left node and the state at any
time of the cell is at most `η`, the frozen sum is at most the action plus `η ∫ |ρ'|²`. -/
theorem frozenSum_le {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ} (hG : Elliptic G K lam Lam)
    {ρ : ℝ → Coord} {a b : ℝ} (hab : a < b) (hρ : Admissible G K a b ρ) {N : ℕ} (hN : 0 < N)
    {η : ℝ}
    (hosc : ∀ k < N, ∀ u ∈ Icc (node a b N k) (node a b N (k + 1)),
      osc G (ρ (node a b N k)) (ρ u) ≤ η) :
    frozenSum G ρ a b N ≤ G.action ρ a b + η * ∫ t in a..b, sqNorm (rate ρ t) := by
  set h := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  set F : ℝ → ℝ := fun t => G.energy (ρ t) (rate ρ t) + η * sqNorm (rate ρ t)
  have bounds : ∀ k < N, a ≤ node a b N k ∧ node a b N k < node a b N (k + 1) ∧
      node a b N (k + 1) ≤ b := fun k hk =>
    ⟨(node_mem hab.le hk.le).1, by rw [node_succ]; linarith,
      (node_mem hab.le (Nat.succ_le_of_lt hk)).2⟩
  have sq := fun k (hk : k < N) =>
    (hρ.sub (bounds k hk).1 (bounds k hk).2.1.le (bounds k hk).2.2).rate_sq hG
      (bounds k hk).2.1.le
  have iF : ∀ k < N, IntervalIntegrable F volume (node a b N k) (node a b N (k + 1)) := by
    intro k hk
    obtain ⟨h₁, h₂, h₃⟩ := bounds k hk
    refine IntervalIntegrable.add ?_ (((sq k hk).1.add (sq k hk).2).const_mul η)
    exact energy_intervalIntegrable h₂.le (hρ.sub h₁ h₂.le h₃)
  have cell : ∀ k < N, G.energy (ρ (node a b N k)) (ρ (node a b N (k + 1)) - ρ (node a b N k)) /
      h ≤ ∫ t in node a b N k..node a b N (k + 1), F t := by
    intro k hk
    obtain ⟨h₁, h₂, h₃⟩ := bounds k hk
    have xk := hρ.mem _ (node_mem hab.le hk.le)
    have jensen := energy_increment_le G (hG.energy_nonneg xk) h₂
      (hρ.sub h₁ h₂.le h₃).ac (sq k hk).1 (sq k hk).2
    have hlen : node a b N (k + 1) - node a b N k = h := by
      rw [node_succ]
      ring
    rw [hlen] at jensen
    rw [div_le_iff₀ hh]
    refine jensen.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hh.le
    refine intervalIntegral.integral_mono_on h₂.le
      (energy_const_intervalIntegrable G _ (sq k hk).1 (sq k hk).2) (iF k hk) fun u hu => ?_
    have d := energy_sub_le G (ρ (node a b N k)) (ρ u) (rate ρ u)
    have o := hosc k hk u hu
    have s0 := sqNorm_nonneg (rate ρ u)
    have := mul_le_mul_of_nonneg_right o s0
    show _ ≤ G.energy (ρ u) (rate ρ u) + η * sqNorm (rate ρ u)
    linarith [(abs_le.1 d).2]
  have hN0 : N ≠ 0 := hN.ne'
  calc frozenSum G ρ a b N
      ≤ ∑ k ∈ Finset.range N, ∫ t in node a b N k..node a b N (k + 1), F t :=
        Finset.sum_le_sum fun k hk => cell k (Finset.mem_range.1 hk)
    _ = ∫ t in node a b N 0..node a b N N, F t :=
        intervalIntegral.sum_integral_adjacent_intervals iF
    _ = G.action ρ a b + η * ∫ t in a..b, sqNorm (rate ρ t) := by
        obtain ⟨sq₁, sq₂⟩ := hρ.rate_sq hG hab.le
        have sqI : IntervalIntegrable (fun t => η * sqNorm (rate ρ t)) volume a b :=
          (sq₁.add sq₂).const_mul η
        rw [node_zero, node_last hN0]
        change ∫ t in a..b, (G.energy (ρ t) (rate ρ t) + η * sqNorm (rate ρ t)) = _
        rw [intervalIntegral.integral_add (energy_intervalIntegrable hab.le hρ) sqI,
          intervalIntegral.integral_const_mul]
        rfl

/-- For `G` elliptic on `K`, the action density is continuous in the state along `K` and in
the rate. -/
theorem energy_tendsto {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ} (hG : Elliptic G K lam Lam)
    {ι : Type*} {l : Filter ι} {xs : ι → Coord} {x : Coord} (hx : x ∈ K)
    (hxs : ∀ᶠ i in l, xs i ∈ K) (lim : Tendsto xs l (𝓝 x)) {vs : ι → Coord} {v : Coord}
    (hv : Tendsto vs l (𝓝 v)) :
    Tendsto (fun i => G.energy (xs i) (vs i)) l (𝓝 (G.energy x v)) := by
  have hK : Tendsto xs l (𝓝[K] x) := tendsto_nhdsWithin_iff.2 ⟨lim, hxs⟩
  have c₁ := (hG.cont₁₁ x hx).tendsto.comp hK
  have c₂ := (hG.cont₁₂ x hx).tendsto.comp hK
  have c₃ := (hG.cont₂₂ x hx).tendsto.comp hK
  have v₁ := hv.fst_nhds
  have v₂ := hv.snd_nhds
  simp only [SlabMetric.energy, SlabMetric.form]
  exact (((c₁.mul v₁).mul v₁).add (c₂.mul ((v₁.mul v₂).add (v₂.mul v₁)))).add
    ((c₃.mul v₂).mul v₂)

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
