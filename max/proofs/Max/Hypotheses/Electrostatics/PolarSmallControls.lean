import Max.Hypotheses.Electrostatics.PolarResidualControls
import Max.Hypotheses.Electrostatics.PolarSmall

/-! # Small Gaussian samples of a reconstructed probability density

The normalized powers of `1-X` have no residual above their degree.
At least half of the Gaussian nodes nevertheless see an exponentially
small density. Finite positive spherical rules exhibit this effect both
with zero residual and with a positive residual that sets the threshold.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset Latitude.Circle.Legendre Filter JetControl

/-- At degree zero equality in the precision test can include every node. -/
theorem constant_contact {L : ℝ[X] →ₗ[ℝ] ℝ} (N : ℕ) (mass : L 1 = 1) :
    ((legendre N).roots.toFinset.filter fun a => |(density L 0).eval a| ≤ 1).card = N := by
  rw [density_constant mass]
  simpa using (legendre_spec N).2.2.2

/-- A probability density concentrated near the left endpoint. -/
def polePower (m : ℕ) : ℝ[X] := (((m:ℝ)+1) / 2^m) • (1-X)^m

theorem polePower_eval (m : ℕ) (x : ℝ) :
    (polePower m).eval x = ((m:ℝ)+1) * ((1-x)/2)^m := by
  rw [polePower, eval_smul, smul_eq_mul, eval_pow, eval_sub, eval_one, eval_X, div_pow]
  ring

theorem polePower_degree (m : ℕ) : (polePower m).natDegree = m := by
  rw [polePower, natDegree_smul _ (by positivity), natDegree_pow,
    natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X, mul_one]

theorem polePower_pos (m : ℕ) {x : ℝ} (hx : x < 1) : 0 < (polePower m).eval x := by
  rw [polePower_eval]
  have := sub_pos.mpr hx
  positivity

theorem polePower_mean (m : ℕ) : mean (polePower m) = 1 := by
  rw [polePower, map_smul, smul_eq_mul, mean_apply]
  simp only [eval_pow, eval_sub, eval_one, eval_X]
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^m), integral_pow]
  norm_num [pow_succ]
  field_simp

theorem polePower_mass (m : ℕ) : pair (polePower m) 1 = 1 := by
  rw [pair_apply, one_mul, ← mean_apply, polePower_mean]

theorem polePower_square_pos (m : ℕ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < pair (polePower m) (p^2) := by
  obtain ⟨x, hx, ne⟩ := Latitude.exists_nonzero_product (W := fun _ => 1)
    continuousOn_const ⟨0, by norm_num, one_ne_zero⟩ hp
  rw [mul_one] at ne
  rw [pair_apply]
  refine div_pos (intervalIntegral.integral_pos (by norm_num) (p^2*polePower m).continuousOn
    (fun t ht => ?_) ⟨x, Set.Ioo_subset_Icc_self hx, ?_⟩) (by norm_num)
  · rw [eval_mul, eval_pow, polePower_eval]
    have := sub_nonneg.mpr ht.2
    positivity
  · rw [eval_mul, eval_pow]
    exact mul_pos (sq_pos_of_ne_zero ne) (polePower_pos m hx.2)

theorem polePower_row {m d : ℕ} (hd : m < d) {p : ℝ[X]} (hp : Eigen d p) :
    pair (polePower m) p = 0 := by
  rw [pair_apply, mul_comm p, (eigen_spec hp).2 _ (by rwa [polePower_degree]), zero_div]

private theorem matched_density {L : ℝ[X] →ₗ[ℝ] ℝ} {m : ℕ}
    (rows : ∀ p : ℝ[X], p.natDegree ≤ m → L p = pair (polePower m) p) :
    density L m = polePower m := by
  let f := density L m - polePower m
  have df : f.natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le (density_degree L m) (polePower_degree m).le)
  apply sub_eq_zero.mp
  by_contra ne
  have h : mean (f * density L m) = mean (f * polePower m) := by
    rw [mean_apply, mean_apply, ← density_exact L m f df, rows f df, pair_apply]
  have hp : 0 < mean (f*f) := by
    rw [mean_apply]
    exact div_pos (square_pos ne) (by norm_num)
  rw [← sub_eq_zero, ← map_sub, ← mul_sub] at h
  exact hp.ne' h

theorem polePower_density (m : ℕ) : density (pair (polePower m)) m = polePower m :=
  matched_density fun _ _ => rfl

/-- The whole right interval of length `2t` lies in a small sublevel set. -/
theorem polePower_small (m : ℕ) {t x : ℝ} (hx : x ∈ Set.Icc (1-2*t) 1) :
    |(density (pair (polePower m)) m).eval x| ≤ ((m:ℝ)+1)*t^m := by
  have h : 0 ≤ (1-x)/2 := by linarith [hx.2]
  rw [polePower_density, polePower_eval, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (by linarith [hx.1]) m) (by positivity)

private theorem right_half (N : ℕ) :
    N ≤ 2 * ((legendre N).roots.toFinset.filter fun x => 0 ≤ x).card := by
  obtain ⟨_, monic, eig, card⟩ := legendre_spec N
  obtain ⟨c, hc⟩ := proportional (reflect_eigen eig) eig (Meridian.Tail.pole_ne_zero eig monic.ne_zero)
  let s := (legendre N).roots.toFinset
  have flip : (s.filter fun x => ¬0 ≤ x).card ≤ (s.filter fun x => 0 ≤ x).card := by
    refine card_le_card_of_injOn (fun x => -x) ?_ neg_injective.injOn
    intro x hx
    obtain ⟨mem, neg⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨?_, by linarith⟩
    simp only [s, Multiset.mem_toFinset, mem_roots monic.ne_zero, IsRoot] at mem ⊢
    have eq := congrArg (eval x) hc
    simpa only [eval_comp, eval_neg, eval_X, eval_smul, mem, smul_zero] using eq
  have total := card_filter_add_card_filter_not (s := s) (fun x => 0 ≤ x)
  change s.card = N at card
  change N ≤ 2 * (s.filter fun x => 0 ≤ x).card
  omega

/-- At every order, the density is exponentially small in `m` at half the nodes or more. -/
theorem polePower_small_count (m N : ℕ) :
    N ≤ 2 * ((legendre N).roots.toFinset.filter fun x =>
      |(density (pair (polePower m)) m).eval x| ≤ ((m:ℝ)+1) / 2^m).card := by
  obtain ⟨_, _, _, _, _, inside, _⟩ := (exists_legendre_quadrature N).choose_spec
  refine (right_half N).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro x hx
  obtain ⟨mem, nonneg⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem, ?_⟩
  have h := polePower_small m (x := x) (t := 1/2) ⟨by linarith, (inside x mem).2.le⟩
  simpa only [div_pow, one_pow, mul_one_div] using h

private theorem matched_residual {L : ℝ[X] →ₗ[ℝ] ℝ} {m D : ℕ}
    (rows : ∀ p : ℝ[X], p.natDegree ≤ D → L p = pair (polePower m) p) :
    residual L m D = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨lo, hi⟩ := mem_Ico.mp hd
  have eig := (normalized_spec d).1
  rw [rows _ ((eigen_spec eig).1.trans (by omega)), polePower_row lo eig, abs_zero, mul_zero]

theorem polePower_residual (m D : ℕ) : residual (pair (polePower m)) m D = 0 :=
  matched_residual fun _ _ => rfl

private theorem small_threshold (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ((m:ℝ)+1) / 2^m < c / (2*((m:ℝ)+1)^2)^k := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt (2*k+1)
    (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [lim.eventually_lt_const (show 0 < c / (2*2^k) by positivity)] with m h
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at h
  rw [pow_succ _ (2*k), pow_mul, pow_succ _ m] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h ⊢
  rw [mul_pow]
  linarith only [h]

/-- No fixed inverse power of the Gaussian order controls the number of
small samples by the cutoff. For every sufficiently large cutoff, the
order `N = 2(m+1)²` gives at least `(m+1)²` such samples. The projected
probability is finite, strictly positive on its support and has zero
residual throughout the band used to choose that order. -/
theorem polynomial_precision_failure (a : UnitNode Ambient) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, let N := 2*(m+1)^2
      ∃ D n : ℕ, ∃ (x : Fin n → UnitNode Ambient) (w : Fin n → ℝ),
        m < D ∧ N = (D+m+1)/2 ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
        residual (projection a x w) m D = 0 ∧
        density (projection a x w) m = polePower m ∧
        (m+1)^2 ≤ ((legendre N).roots.toFinset.filter fun t =>
          |(density (projection a x w) m).eval t| ≤ c / (N:ℝ)^k).card := by
  filter_upwards [small_threshold k hc] with m small
  let N := 2*(m+1)^2
  let D := 2*N-1-m
  have hN : m < N := by unfold N; nlinarith
  have hD : m < D := by omega
  obtain ⟨n, x, w, pos, mass, eq⟩ := ResidualControls.finite_rule a D
    (fun t ht => polePower_pos m ht.2) (polePower_mean m)
  have rows (p : ℝ[X]) (dp : p.natDegree ≤ D) :
      projection a x w p = pair (polePower m) p := by
    rw [eq p dp, mean_apply, pair_apply, mul_comm p]
  have exactW := matched_density (m := m) (L := projection a x w)
    (fun p dp => rows p (dp.trans hD.le))
  refine ⟨D, n, x, w, hD, by change N = _; omega, pos, mass, matched_residual rows,
    exactW, ?_⟩
  have count := polePower_small_count m N
  rw [polePower_density] at count
  rw [exactW]
  refine le_trans (Nat.le_of_mul_le_mul_left count (by decide)) (card_le_card ?_)
  intro t ht
  obtain ⟨mem, le⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem, le.trans ?_⟩
  push_cast
  exact small.le

private theorem pole_band {m D : ℕ} (h : m ≤ D) :
    residual (leval 1) m D = ((D:ℝ)+1)^2 - ((m:ℝ)+1)^2 := by
  have row (d : ℕ) : (2*(d:ℝ)+1) * |(leval 1) (normalized d)| =
      (↑(d+1:ℕ):ℝ)^2 - (d:ℝ)^2 := by
    rw [leval_apply, (normalized_spec d).2, abs_one]
    push_cast
    ring
  unfold residual
  simp_rw [row]
  rw [sum_Ico_sub (fun d : ℕ => (d:ℝ)^2) (by omega)]
  push_cast
  rfl

private theorem pole_bound (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |(density (leval 1) m).eval x| ≤ ((m:ℝ)+1)^2 := by
  have bound := density_tail (L := leval 1) (Nat.zero_le m) hx
  rw [density_constant (L := leval 1) (by simp), eval_sub, eval_one, pole_band (Nat.zero_le m)] at bound
  rw [abs_le] at bound ⊢
  norm_num at bound
  constructor <;> linarith

private theorem mix_residual {L : ℝ[X] →ₗ[ℝ] ℝ} {m D : ℕ} (h : residual L m D = 0)
    {t : ℝ} (ht : 0 < t) :
    residual ((1-t) • L + t • leval 1) m D = t * residual (leval 1) m D := by
  unfold residual at h ⊢
  rw [sum_eq_zero_iff_of_nonneg (fun d _ => by positivity)] at h
  rw [Finset.mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have zero := abs_eq_zero.mp ((mul_eq_zero.mp (h d hd)).resolve_left (by positivity))
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero, mul_zero, zero_add,
    abs_mul, abs_of_pos ht]
  ring

private theorem mix_density (L : ℝ[X] →ₗ[ℝ] ℝ) (m : ℕ) (t : ℝ) :
    density ((1-t) • L + t • leval 1) m =
      (1-t) • density L m + t • density (leval 1) m := by
  unfold density
  rw [Finset.smul_sum, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [mode, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    add_div, mul_div_assoc, add_smul, smul_smul]

private theorem mix_rule {n : ℕ} (a : UnitNode Ambient) (x : Fin n → UnitNode Ambient)
    {w : Fin n → ℝ} (pos : ∀ i, 0 < w i) (mass : (∑ i, w i) = 1)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ (y : Fin (n+1) → UnitNode Ambient) (v : Fin (n+1) → ℝ),
      (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧
      projection a y v = (1-t) • projection a x w + t • leval 1 := by
  let y : Fin (n+1) → UnitNode Ambient := Fin.cons a x
  let v : Fin (n+1) → ℝ := Fin.cons t (fun i => (1-t) * w i)
  refine ⟨y, v, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ht (fun j => ?_) i
    simpa [v] using mul_pos (sub_pos.mpr ht') (pos j)
  · simp only [v, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, mass]
    ring
  · apply LinearMap.ext
    intro p
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, leval_apply,
      projection_apply, Fin.sum_univ_succ, v, y, Fin.cons_zero, Fin.cons_succ,
      real_inner_self_eq_norm_sq, a.property, one_pow, mul_assoc, ← Finset.mul_sum]
    exact add_comm _ _

/-- The same obstruction holds at twice the actual positive residual.
A north pole atom adds a constant reading in the entire observed band.
Its contribution below the cutoff costs at most one residual as well. -/
theorem positive_residual_failure (a : UnitNode Ambient) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, let N := 2*(m+1)^2
      ∃ D n : ℕ, ∃ (x : Fin n → UnitNode Ambient) (w : Fin n → ℝ),
        m < D ∧ N = (D+m+1)/2 ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
        let R := residual (projection a x w) m D
        0 < R ∧ R = ((m:ℝ)+1)/2^m ∧ R ≤ c / (N:ℝ)^k ∧
        (m+1)^2 ≤ ((legendre N).roots.toFinset.filter fun u =>
          |(density (projection a x w) m).eval u| ≤ 2*R).card := by
  filter_upwards [polynomial_precision_failure a k hc, small_threshold k hc,
    small_threshold 0 (show (0:ℝ) < 1 by norm_num)] with m base small unit
  let N := 2*(m+1)^2
  let R := ((m:ℝ)+1)/2^m
  have hR : 0 < R := by unfold R; positivity
  have hR' : R < 1 := by simpa only [pow_zero, div_one] using unit
  obtain ⟨D, n, x, w, hd, order, pos, mass, zero, exactW, _⟩ := base
  have hN : 2*(m+1) ≤ N := by unfold N; nlinarith
  change N = (D+m+1)/2 at order
  have band : ((m:ℝ)+1)^2 ≤ residual (leval 1) m D := by
    rw [pole_band hd.le]
    have lo : 2*((m:ℝ)+1) ≤ (D:ℝ)+1 := by exact_mod_cast (show 2*(m+1) ≤ D+1 by omega)
    nlinarith [pow_le_pow_left₀ (by positivity) lo 2]
  have one : 1 ≤ residual (leval 1) m D := by
    exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) band
  have bp := zero_lt_one.trans_le one
  let t := R / residual (leval 1) m D
  have ht : 0 < t := div_pos hR bp
  have ht' : t < 1 := (div_lt_one bp).mpr (hR'.trans_le one)
  have scale : t * residual (leval 1) m D = R := div_mul_cancel₀ _ bp.ne'
  obtain ⟨y, v, pos', mass', mix⟩ := mix_rule a x pos mass ht ht'
  have measured : residual (projection a y v) m D = R := by
    rw [mix, mix_residual zero ht, scale]
  refine ⟨D, n+1, y, v, hd, order, pos', mass', ?_⟩
  dsimp only
  rw [measured]
  refine ⟨hR, rfl, by push_cast; exact small.le, ?_⟩
  have count := polePower_small_count m N
  rw [polePower_density] at count
  refine le_trans (Nat.le_of_mul_le_mul_left count (by decide)) (card_le_card ?_)
  intro u hu
  obtain ⟨mem, le⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem, ?_⟩
  obtain ⟨_, _, _, _, _, inside, _⟩ := (exists_legendre_quadrature N).choose_spec
  have bound := (pole_bound m (Set.Ioo_subset_Icc_self (inside u mem))).trans band
  rw [mix, mix_density, exactW, eval_add, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr ht'), abs_of_pos ht, two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith : 1-t ≤ 1)).trans le)
    ((mul_le_mul_of_nonneg_left bound ht.le).trans_eq scale)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
