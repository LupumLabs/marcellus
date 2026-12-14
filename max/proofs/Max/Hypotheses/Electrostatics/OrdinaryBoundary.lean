import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # A boundary obstruction for nonexceptional equilibria

Use barycentric weights bᵢ = wᵢ / S. If one tends to zero, every site
whose normalized squared distance has nonzero limit loses its weight.
Thus every real affine test vanishing on the remaining sites vanishes
at the limiting projective position. Taking the imaginary part of the
distance equation gives such a test, forcing a real limit.
-/

namespace Max.Hypotheses.Electrostatics.Ordinary

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def gap (p : κ → ℝ) (a : ℝ) (v : κ → ℂ) (t : ℂ) :=
  t - 2 * ∑ j, v j * (p j : ℂ) + (a : ℂ) * ∑ j, (p j : ℂ) ^ 2

structure Solution (p : ι → κ → ℝ) (q : ι → ℝ) (C : ℝ)
    (z : κ → ℂ) (d b u : ι → ℂ) : Prop where
  unit : ∀ i, d i * u i = 1
  sq : ∀ i, d i ^ 2 = gap (p i) 1 z (∑ j, z j ^ 2)
  total : ∑ i, b i = 1
  field : ∀ j, ∑ i, b i * (p i j : ℂ) = z j
  ratio : ∀ i k, b i * d i ^ 3 * q k = b k * d k ^ 3 * q i
  level : ∑ i, (q i : ℂ) * u i = C

private def test (c : ℝ) (w : κ → ℝ) (a : ℝ) (v : κ → ℂ) :=
  (a : ℂ) * c - 2 * ∑ j, v j * (w j : ℂ)

variable {p : ι → κ → ℝ} {q : ι → ℝ} {C a : ℝ} {v : κ → ℂ} {t : ℂ}

omit [Fintype ι] in
private theorem real_limit (h : ∀ c w,
    (∀ i, gap (p i) a v t = 0 → test c w 1 (fun j => p i j) = 0) →
    test c w a v = 0) : ∀ j, (v j).im = 0 := by
  have e := h t.im (fun j => (v j).im) (by
    intro i hi
    have hi' := congrArg Complex.im hi
    simp [gap, Complex.im_sum, pow_two] at hi'
    simpa [test, mul_comm] using congrArg Complex.ofReal hi')
  have hm := congrArg Complex.im e
  simp [test, Complex.im_sum] at hm
  have hz : ∑ j, (v j).im ^ 2 = 0 := by simpa [sq] using hm
  exact fun j => sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hz j (Finset.mem_univ _))

omit [Fintype ι] in
private theorem unique_site (hp : Function.Injective p)
    (nonzero : (a, v, t) ≠ 0)
    (quad : (a : ℂ) * t = ∑ j, v j ^ 2)
    (h : ∀ c w, (∀ i, gap (p i) a v t = 0 → test c w 1 (fun j => p i j) = 0) →
      test c w a v = 0) (hj : ∃ i, gap (p i) a v t = 0) :
    a ≠ 0 ∧ ∀ i k, gap (p i) a v t = 0 → gap (p k) a v t = 0 → i = k := by
  have real := real_limit h
  have eq (i) (hi : gap (p i) a v t = 0) (j) : (v j).re = a * p i j := by
    have zero : ∑ j, (v j - a * p i j) ^ 2 = 0 := by
      have expand : ∑ j, (v j - a * p i j) ^ 2 =
          ∑ j, v j ^ 2 - 2 * a * (∑ j, v j * p i j) + (a : ℂ) ^ 2 * ∑ j, (p i j : ℂ) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [expand, ← quad]
      unfold gap at hi
      linear_combination (a : ℂ) * hi
    have sum : ∑ j, ((v j).re - a * p i j) ^ 2 = 0 := by
      simpa [Complex.re_sum, sq, real] using congrArg Complex.re zero
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp sum j (Finset.mem_univ _)))
  have ha : a ≠ 0 := by
    intro ha
    obtain ⟨i, hi⟩ := hj
    have hv : v = 0 := by
      funext j
      apply Complex.ext
      · simp [eq i hi, ha]
      · simp [real]
    simp [gap, ha, hv] at hi
    exact nonzero (by simp [ha, hv, hi])
  refine ⟨ha, fun i k hi hk => hp ?_⟩
  ext j
  exact mul_left_cancel₀ ha ((eq _ hi j).symm.trans (eq _ hk j))


private theorem normalization (z : ℕ → κ → ℂ) :
    ∃ (k : ℕ → ℝ) (φ : ℕ → ℕ) (a : ℝ) (v : κ → ℂ) (t : ℂ),
      StrictMono φ ∧ (∀ n, k n ≠ 0) ∧ (a, v, t) ≠ 0 ∧
      Tendsto k atTop (𝓝 a) ∧
      (∀ j, Tendsto (fun n => (k n : ℂ) * z (φ n) j) atTop (𝓝 (v j))) ∧
      Tendsto (fun n => (k n : ℂ) * ∑ j, z (φ n) j ^ 2) atTop (𝓝 t) := by
  let h (n : ℕ) := ((1 : ℝ), z n, ∑ j, z n j ^ 2)
  let r (n : ℕ) := ‖h n‖⁻¹
  have hn (n) : h n ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  have sphere (n) : r n • h n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hn n)
  obtain ⟨⟨a, v, t⟩, hs, φ, inc, lim⟩ := (isCompact_sphere _ _).tendsto_subseq sphere
  rw [Metric.mem_sphere, dist_zero_right] at hs
  refine ⟨r ∘ φ, φ, a, v, t, inc, fun n => inv_ne_zero (norm_ne_zero_iff.mpr (hn _)),
    norm_ne_zero_iff.mp (hs ▸ one_ne_zero), ?_, ?_, ?_⟩
  · simpa [Function.comp_def, h] using lim.fst_nhds
  · intro j
    simpa [Function.comp_def, h, Complex.real_smul] using lim.snd_nhds.fst_nhds.apply_nhds j
  · simpa [Function.comp_def, h, Complex.real_smul] using lim.snd_nhds.snd_nhds

private theorem tendsto_of_square {f : ℕ → ℂ} (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [norm_pow] using h.norm.sqrt

variable {z : ℕ → κ → ℂ} {d b u : ℕ → ι → ℂ} {k : ℕ → ℝ}

private theorem miss (hq : ∀ i, q i ≠ 0)
    (sol : ∀ n, Solution p q C (z n) (d n) (b n) (u n))
    (hk : ∀ n, k n ≠ 0)
    (lim : ∀ i, Tendsto (fun n => (k n : ℂ) * d n i ^ 2) atTop (𝓝 (gap (p i) a v t)))
    {l : ι} (lost : Tendsto (fun n => b n l) atTop (𝓝 0))
    (i : ι) (hi : gap (p i) a v t ≠ 0) : Tendsto (fun n => b n i) atTop (𝓝 0) := by
  have eq (n) : b n i ^ 2 = (b n l * q i / q l) ^ 2 *
      (((k n : ℂ) * d n l ^ 2) / (k n * d n i ^ 2)) ^ 3 := by
    have h := (sol n).ratio i l
    have dn : d n i ≠ 0 := left_ne_zero_of_mul_eq_one ((sol n).unit i)
    have qn : (q l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq _)
    have kn : (k n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hk n)
    field_simp
    linear_combination (b n i * d n i ^ 3 * q l + b n l * d n l ^ 3 * q i) * h
  apply tendsto_of_square
  simp only [eq]
  simpa using (((lost.mul_const (q i : ℂ)).div_const (q l : ℂ)).pow 2).mul
    (((lim l).div (lim i) hi).pow 3)


private theorem scaled_test (sol : ∀ n, Solution p q C (z n) (d n) (b n) (u n))
    (ka : Tendsto k atTop (𝓝 a))
    (vz : ∀ j, Tendsto (fun n => (k n : ℂ) * z n j) atTop (𝓝 (v j)))
    (small : ∀ i, gap (p i) a v t ≠ 0 → Tendsto (fun n => b n i) atTop (𝓝 0))
    (c : ℝ) (w : κ → ℝ)
    (van : ∀ i, gap (p i) a v t = 0 → test c w 1 (fun j => p i j) = 0) :
    test c w a v = 0 := by
  let f (i) := test c w 1 (fun j => p i j)
  have lim (i) : Tendsto (fun n => b n i * f i) atTop (𝓝 0) := by
    by_cases hz : gap (p i) a v t = 0
    · simp [f, van i hz]
    simpa using (small i hz).mul_const (f i)
  have l : Tendsto (fun n => (k n : ℂ) * ∑ i, b n i * f i) atTop (𝓝 0) := by
    simpa using ka.ofReal.mul (tendsto_finsetSum Finset.univ (fun i _ => lim i))
  have e (n) : (k n : ℂ) * ∑ i, b n i * f i =
      (k n : ℂ) * c - 2 * ∑ j, ((k n : ℂ) * z n j) * w j := by
    simp only [f, test, Complex.ofReal_one, one_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, (sol n).total]
    simp_rw [mul_left_comm (b n _) 2, ← Finset.mul_sum, Finset.mul_sum _ _ (b n _),
      ← mul_assoc (b n _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (sol n).field]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  simp only [e] at l
  exact tendsto_nhds_unique ((ka.ofReal.mul_const (c : ℂ)).sub
    ((tendsto_finsetSum Finset.univ (fun j _ => (vz j).mul_const (w j : ℂ))).const_mul 2)) l

private theorem no_single (hq : ∀ i, q i ≠ 0)
    (sol : ∀ n, Solution p q C (z n) (d n) (b n) (u n))
    (hk : ∀ n, k n ≠ 0) (ka : Tendsto k atTop (𝓝 a)) (ha : a ≠ 0)
    (lim : ∀ i, Tendsto (fun n => (k n : ℂ) * d n i ^ 2) atTop (𝓝 (gap (p i) a v t)))
    {i : ι} (hi : gap (p i) a v t = 0)
    (only : ∀ j, gap (p j) a v t = 0 → j = i) : False := by
  classical
  have dn : Tendsto (fun n => d n i) atTop (𝓝 0) := by
    apply tendsto_of_square
    have l := (lim i).div ka.ofReal (Complex.ofReal_ne_zero.mpr ha)
    rw [hi, zero_div] at l
    exact l.congr fun n => mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hk n))
  have e (j : ι) : Tendsto (fun n => d n i * (q j * u n j)) atTop
      (𝓝 (if j = i then (q i : ℂ) else 0)) := by
    by_cases hj : j = i
    · subst j
      simp only [if_true, mul_left_comm (d _ i), (sol _).unit, mul_one]
      exact tendsto_const_nhds
    rw [if_neg hj]
    have ratio : Tendsto (fun n => d n i * u n j) atTop (𝓝 0) := by
      apply tendsto_of_square
      have l := (lim i).div (lim j) (mt (only j) hj)
      rw [hi, zero_div] at l
      refine l.congr fun n => ?_
      have dn' := left_ne_zero_of_mul_eq_one ((sol n).unit j)
      have kn := Complex.ofReal_ne_zero.mpr (hk n)
      rw [Pi.div_apply, show u n j = (d n j)⁻¹ from eq_inv_of_mul_eq_one_right ((sol n).unit j)]
      field_simp
    simpa [mul_left_comm (d _ i)] using ratio.const_mul (q j : ℂ)
  have l := tendsto_finsetSum Finset.univ (fun j _ => e j)
  simp only [← Finset.mul_sum, (sol _).level, Finset.sum_ite_eq', Finset.mem_univ, if_true] at l
  exact Complex.ofReal_ne_zero.mpr (hq i)
    ((tendsto_nhds_unique l (dn.mul_const (C : ℂ))).trans (zero_mul _))

private theorem no_contact (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sol : ∀ n, Solution p q C (z n) (d n) (b n) (u n))
    (hk : ∀ n, k n ≠ 0) (ne : (a, v, t) ≠ 0) (ka : Tendsto k atTop (𝓝 a))
    (vz : ∀ j, Tendsto (fun n => (k n : ℂ) * z n j) atTop (𝓝 (v j)))
    (tz : Tendsto (fun n => (k n : ℂ) * ∑ j, z n j ^ 2) atTop (𝓝 t))
    {l : ι} (lost : Tendsto (fun n => b n l) atTop (𝓝 0)) : False := by
  have quad : (a : ℂ) * t = ∑ j, v j ^ 2 := by
    refine tendsto_nhds_unique_of_eventuallyEq (ka.ofReal.mul tz)
      (tendsto_finsetSum Finset.univ (fun j _ => (vz j).pow 2)) ?_
    refine Eventually.of_forall fun n => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have lim (i) : Tendsto (fun n => (k n : ℂ) * d n i ^ 2) atTop (𝓝 (gap (p i) a v t)) := by
    refine ((tz.sub ((tendsto_finsetSum Finset.univ
      (fun j _ => (vz j).mul_const (p i j : ℂ))).const_mul 2)).add
      (ka.ofReal.mul_const (∑ j, (p i j : ℂ) ^ 2))).congr fun n => ?_
    simp only [(sol n).sq, gap, Complex.ofReal_one, one_mul, mul_add, mul_sub,
      mul_assoc, ← Finset.mul_sum]
    ring
  have small := miss hq sol hk lim lost
  have hit : ∃ i, gap (p i) a v t = 0 := by
    by_contra! h
    have l := tendsto_finsetSum Finset.univ (fun i _ => small i (h i))
    simp only [(sol _).total, Finset.sum_const_zero] at l
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds l)
  obtain ⟨ha, uniq⟩ := unique_site hp ne quad (scaled_test sol ka vz small) hit
  obtain ⟨i, hi⟩ := hit
  exact no_single hq sol hk ka ha lim hi (fun j hj => uniq j i hj hi)

/-- No normalized weight can approach zero on a fixed complex level. -/
theorem no_loss (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (sol : ∀ n, Solution p q C (z n) (d n) (b n) (u n))
    {l : ι} (lost : Tendsto (fun n => b n l) atTop (𝓝 0)) : False := by
  obtain ⟨k, φ, a, v, t, inc, hk, ne, ka, vz, tz⟩ := normalization z
  exact no_contact (z := z ∘ φ) (d := d ∘ φ) (b := b ∘ φ) (u := u ∘ φ)
    hp hq (fun n => sol (φ n)) hk ne ka vz tz (l := l) (lost.comp inc.tendsto_atTop)

end
end Max.Hypotheses.Electrostatics.Ordinary
