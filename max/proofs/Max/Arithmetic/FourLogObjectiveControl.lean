import Max.Arithmetic.FourLogObjective

/-!
. Sharpness of the two-log objective comparison for the supplied cap model.
Take H = (n,n,3,3). The columns u, v each cost A = 2n+3, and only
their signed copies do. The replacement 2u+v costs A+6.
-/

namespace Max.Arithmetic.FourLogObjective

open FourLogProjection FourLogDescent FourLogReduction FourLogMinors FourLogProducer

set_option autoImplicit false
noncomputable section

private def weights (n : ℕ) : Fin 4 → ℕ := ![n, n, 3, 3]

private def source (N : ℕ) : Terms :=
  ⟨![1, -1, 1, 0], ![0, 2, 0, 1], 2 * (N : ℤ) + 1, N⟩

private def rival (N : ℕ) : Terms := ((source N).shift 2).swap

private lemma rebased (N : ℕ) : Rebased (source N) (rival N) :=
  .shift 2 (.swap (.refl _))

private lemma columns (n N : ℕ) :
    cost (weights n) (source N).u = 2 * n + 3 ∧
    cost (weights n) (source N).v = 2 * n + 3 ∧
    cost (weights n) (rival N).u = 2 * n + 3 + 6 ∧
    cost (weights n) (rival N).v = 2 * n + 3 := by
  simp [weights, source, rival, Terms.shift, Terms.swap, cost, combine]
  omega

private lemma coords (N : ℕ) :
    (source N).x.natAbs = 2 * N + 1 ∧ (source N).y.natAbs = N ∧
    (rival N).x = N ∧ (rival N).y = 1 := by
  simp [source, rival, Terms.shift, Terms.swap]
  omega

private lemma reduced (n N : ℕ) : Reduced (weights n) (source N).u (source N).v := by
  constructor <;> simp [weights, source, cost] <;> omega

private lemma short_axis {n N : ℕ} {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0)
    (hc : cost (weights n) (combine (source N).u (source N).v a b) ≤ 2 * n + 3) :
    a.natAbs + b.natAbs ≤ 1 := by
  have hp : 2 ≤ a.natAbs + (-a + b * 2).natAbs := by omega
  have he : cost (weights n) (combine (source N).u (source N).v a b) =
      (a.natAbs + (-a + b * 2).natAbs) * n + (a.natAbs + b.natAbs) * 3 := by
    simp [weights, source, cost, combine, Nat.add_mul]
  rw [he] at hc
  have := Nat.mul_le_mul_right n hp
  omega

private lemma cheapest {n N : ℕ} {t : Terms} (hc : Change (source N) t)
    (hprod : t.product (weights n) ≤ (source N).product (weights n)) :
    cost (weights n) t.u = 2 * n + 3 ∧ cost (weights n) t.v = 2 * n + 3 ∧
    (source N).x.natAbs + (source N).y.natAbs ≤ t.x.natAbs + t.y.natAbs := by
  obtain ⟨hr, a, b, c, d, hd, hu, hv⟩ := hc
  have hab : a ≠ 0 ∨ b ≠ 0 := by by_contra! h; simp [h.1, h.2] at hd
  have hcd : c ≠ 0 ∨ d ≠ 0 := by by_contra! h; simp [h.1, h.2] at hd
  have h₁ := (reduced n N).first_minimum a b hab
  have h₂ := (reduced n N).first_minimum c d hcd
  obtain ⟨h₃, h₄, _⟩ := columns n N
  rw [← hu, h₃] at h₁
  rw [← hv, h₃] at h₂
  rw [Terms.product, Terms.product, h₃, h₄] at hprod
  have h₅ := le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ h₂).trans hprod) (by omega)
  have h₆ := le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ h₁).trans hprod) (by omega)
  refine ⟨h₅.antisymm h₁, h₆.antisymm h₂, ?_⟩
  rw [hu] at h₅
  rw [hv] at h₆
  have ha := short_axis hab h₅
  have hb := short_axis hcd h₆
  have hx : t.x * a + t.y * c = (source N).x := by
    simpa [Terms.relation, combine, hu, hv, source] using congrFun hr 2
  have hy : t.x * b + t.y * d = (source N).y := by
    simpa [Terms.relation, combine, hu, hv, source] using congrFun hr 3
  rw [← hx, ← hy]
  refine (Nat.add_le_add (Int.natAbs_add_le _ _) (Int.natAbs_add_le _ _)).trans ?_
  simp only [Int.natAbs_mul]
  nlinarith only [Nat.mul_le_mul_left t.x.natAbs ha, Nat.mul_le_mul_left t.y.natAbs hb]

private lemma cutoffs {A : ℝ} (hA : 3 ≤ A)
    (N : ℕ) (hN : N = ⌈A * (Real.exp (4 * Real.log 3 - 0.64) / Real.log 3)⌉₊) :
    0 < N ∧
    5 * Real.log 3 ≤ Real.log (Real.log 3 * (((2 * (N : ℝ) + 1) / A) + N / A)) + 0.64 ∧
    Real.log (Real.log 3 * (N / A + 1 / (A + 6))) + 0.64 ≤ 4 * Real.log 3 + 2 / A := by
  let L := Real.log 3
  let T := Real.exp (4 * L - 0.64) / L
  have hL : 1 ≤ L := by unfold L; linarith only [Real.log_three_gt_d9]
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hA₀ : 0 < A := by linarith
  have hT : 1 ≤ T := by
    refine (one_le_div hL₀).mpr ?_
    linarith only [hL, Real.add_one_le_exp (4 * L - 0.64)]
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hcut : Real.log (L * T) = 4 * L - 0.64 := by
    rw [show L * T = Real.exp (4 * L - 0.64) from mul_div_cancel₀ _ hL₀.ne', Real.log_exp]
  have low : A * T ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have high : (N : ℝ) < A * T + 1 := by
    rw [hN]
    exact Nat.ceil_lt_add_one (mul_pos hA₀ hT₀).le
  have hN₀ := (mul_pos hA₀ hT₀).trans_le low
  refine ⟨by exact_mod_cast hN₀, ?_, ?_⟩
  · have he : 3 * (L * T) ≤ L * ((2 * N + 1) / A + N / A) := by
      rw [mul_left_comm, ← add_div]
      refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hA₀).mpr ?_) hL₀.le
      linarith only [low]
    have hl := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by norm_num) (by positivity), hcut] at hl
    unfold L at hl
    linarith only [hl]
  · have he : L * (N / A + 1 / (A + 6)) ≤ L * T * (1 + 2 / A) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl
        (one_div_le_one_div_of_le hA₀ (by linarith : A ≤ A + 6))).trans ?_) hL₀.le
      rw [← add_div, div_le_iff₀ hA₀, mul_assoc, add_mul, div_mul_cancel₀ _ hA₀.ne']
      linarith only [high, hT]
    have hl := Real.log_le_log (by positivity) he
    rw [Real.log_mul (x := L * T) (by positivity) (by positivity), hcut] at hl
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / A)
    unfold L at hl
    linarith only [hlog, hl]

private lemma loss {A L R : ℝ} (hA : 3 ≤ A) (hL : 1 ≤ L) (hR : 0 ≤ R)
    (hgap : R * (A + 12) < 25 / 16 * A) :
    R * ((A + 6) * A * (4 * L + 2 / A) ^ 2) < A * A * (5 * L) ^ 2 := by
  have hA₀ : 0 < A := by linarith
  have hL₀ : 0 < L := by linarith
  have hx : 2 / A ≤ 1 := (div_le_iff₀ hA₀).mpr (by linarith)
  have hs : (4 * L + 2 / A) ^ 2 ≤ (4 * L) ^ 2 * (1 + 2 / A) := by
    have he : 0 ≤ (4 * L) ^ 2 - 2 * (4 * L) - 2 / A := by nlinarith
    linarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / A) he]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity)) hR) ?_
  calc
    _ = R * ((A + 6) * (A + 2) * (4 * L) ^ 2) := by field_simp
    _ ≤ R * (A * (A + 12) * (4 * L) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hR
    _ < _ := by linarith only [mul_lt_mul_of_pos_right hgap (by positivity : 0 < A * L ^ 2)]

private lemma gap {R : ℝ} {n N : ℕ} (hR : 0 ≤ R)
    (hgap : R * ((2 * n + 3 : ℕ) + 12 : ℝ) < 25 / 16 * (2 * n + 3 : ℕ))
    (hN : N = ⌈(2 * n + 3 : ℕ) * (Real.exp (4 * Real.log 3 - 0.64) / Real.log 3)⌉₊) :
    0 < N ∧ R * weighted (weights n) 1 (Real.log 3) 4 (rival N) <
      weighted (weights n) 1 (Real.log 3) 4 (source N) := by
  let A : ℝ := ↑(2 * n + 3 : ℕ)
  have hA : 3 ≤ A := by unfold A; exact_mod_cast Nat.le_add_left 3 (2 * n)
  have hL : 1 ≤ Real.log 3 := by linarith only [Real.log_three_gt_d9]
  have hL₀ : 0 < Real.log 3 := zero_lt_one.trans_le hL
  have hA₀ : 0 < A := by linarith
  have hLA : Real.log 3 ≤ A := by linarith only [hA, Real.log_three_lt_d9]
  obtain ⟨hN₀, hs, ht⟩ := cutoffs hA N hN
  obtain ⟨hu, hv, hu', hv'⟩ := columns n N
  obtain ⟨hx, hy, hx', hy'⟩ := coords N
  refine ⟨hN₀, ?_⟩
  simp only [weighted, cap, hu, hv, hu', hv', div_one, Nat.cast_add (2 * n + 3) 6,
    Nat.cast_ofNat,
    objective, beta, hx, hy, hx', hy', Int.natAbs_natCast, Int.natAbs_one, Nat.cast_one,
    Nat.cast_add (2 * N) 1, Nat.cast_mul 2 N]
  rw [max_eq_right hLA, max_eq_right (show Real.log 3 ≤ A + 6 by linarith)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (le_trans (by positivity : 0 ≤ 4 * Real.log 3) (le_max_right _ _))
      (by positivity : 0 ≤ 4 * Real.log 3 + 2 / A)).mpr (max_le ht (le_add_of_nonneg_right (by positivity))))
        (by positivity)) hR) ?_
  exact lt_of_lt_of_le (loss hA hL hR hgap)
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by
      exact (show 0 ≤ 4 * Real.log 3 by positivity).trans (le_max_right _ _))).mpr
        (hs.trans (le_max_left _ _))) (by positivity))

private lemma tie {n N : ℕ} {t : Terms} (hc : Change (source N) t) (hs : TwoLog (source N))
    (ht : TwoLog t) (hprod : t.product (weights n) ≤ (source N).product (weights n)) :
    weighted (weights n) 1 (Real.log 3) 4 (source N) ≤
      weighted (weights n) 1 (Real.log 3) 4 t := by
  obtain ⟨hu, hv, hxy⟩ := cheapest hc hprod
  obtain ⟨hu', hv', _⟩ := columns n N
  let A : ℝ := max (Real.log 3) (2 * n + 3 : ℕ)
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA : 0 < A := hL.trans_le (le_max_left _ _)
  have hmass : beta (source N) A A * (A * A) ≤ 1 * (beta t A A * (A * A)) := by
    rw [beta_mul _ hA hA, beta_mul _ hA hA, one_mul, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hA.le
  simp only [weighted, cap, hu, hv, hu', hv', div_one]
  simpa only [one_pow, one_mul] using compare (r := 4) hL (by linarith only [Real.log_three_gt_d9])
    hs ht hA hA hA hA zero_lt_one (le_refl 1) (by simp) le_rfl hmass

/-- No smaller uniform factor holds, even with σ = log 3, r = 4 and F = 1.
A single larger-product rival beats every tied product minimizer by the
prescribed factor, even if those minimizers enlarge their caps. -/
theorem weighted_sharp {R : ℝ} (hR : 0 ≤ R) (hlt : R < 25 / 16) :
    ∃ (h : Fin 4 → ℕ) (s t : Terms), (∀ i, 3 ≤ h i) ∧
      content s.u s.v = 1 ∧ content t.u t.v = 1 ∧ Int.gcd s.x s.y = 1 ∧ Int.gcd t.x t.y = 1 ∧
      Reduced h s.u s.v ∧ Real.log 3 ≤ cost h s.u / (1 : ℝ) ∧ TwoLog s ∧ TwoLog t ∧
      Change s t ∧ s.product h < t.product h ∧
      R * weighted h 1 (Real.log 3) 4 t < weighted h 1 (Real.log 3) 4 s ∧
      ∀ w, Change s w → TwoLog w → w.product h ≤ s.product h →
        ∀ A B, cap h 1 (Real.log 3) w.u ≤ A → cap h 1 (Real.log 3) w.v ≤ B →
          R * weighted h 1 (Real.log 3) 4 t < objective (Real.log 3) 4 w A B := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 3 (12 * R / (25 / 16 - R)))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have hn' : 3 ≤ n := by exact_mod_cast hn₁.le
  have hA : (n : ℝ) ≤ (2 * n + 3 : ℕ) := by exact_mod_cast (by omega : n ≤ 2 * n + 3)
  have hbound : R * ((2 * n + 3 : ℕ) + 12 : ℝ) < 25 / 16 * (2 * n + 3 : ℕ) := by
    have he := (div_lt_iff₀ (sub_pos.mpr hlt)).mp (hn₂.trans_le hA)
    linarith only [he]
  let N := ⌈(2 * n + 3 : ℕ) * (Real.exp (4 * Real.log 3 - 0.64) / Real.log 3)⌉₊
  obtain ⟨hN, hgap⟩ := gap (N := N) hR hbound rfl
  have hc : content (source N).u (source N).v = 1 := by
    change content ![1, -1, 1, 0] ![0, 2, 0, 1] = 1
    decide
  obtain ⟨_, _, hx, hy⟩ := coords N
  have hg : Int.gcd (rival N).x (rival N).y = 1 := by simp [hy]
  have hs : TwoLog (source N) := by unfold TwoLog source; dsimp; omega
  have ht : TwoLog (rival N) := by simp [TwoLog, hx, hy, hN.ne']
  obtain ⟨hu, hv, hu', hv'⟩ := columns n N
  refine ⟨weights n, source N, rival N, ?_, hc, (rebased N).content_eq.trans hc,
    (rebased N).gcd.symm.trans hg, hg, reduced n N, ?_, hs, ht,
    change_of_rebased (rebased N), ?_, hgap, ?_⟩
  · intro i
    fin_cases i <;> simp [weights, hn']
  · rw [hu, div_one]
    linarith only [Real.log_three_lt_d9, hn₁, hA]
  · rw [Terms.product, Terms.product, hu, hv, hu', hv']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · intro w hw htw hp A B ha hb
    have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
    exact (hgap.trans_le (tie hw hs htw hp)).trans_le (monotone_caps hL
      (by linarith only [Real.log_three_gt_d9]) htw (cap_pos hL _ _ _) (cap_pos hL _ _ _) ha hb)

private lemma floor_value {h : Fin 4 → ℕ} {F : ℝ} {s : Terms}
    (hu : cap h F (Real.log 3) s.u = Real.log 3)
    (hv : cap h F (Real.log 3) s.v = Real.log 3) :
    weighted h F (Real.log 3) 4 s = Real.log 3 * Real.log 3 *
      max (Real.log ((s.x.natAbs : ℝ) + s.y.natAbs) + 0.64) (4 * Real.log 3) ^ 2 := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [weighted, hu, hv, objective, beta, ← add_div, mul_div_cancel₀ _ hL.ne']

private lemma floor_gap {N : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hN : Real.exp ((R + 1) * (4 * Real.log 3)) < N) :
    R * (Real.log 3 * Real.log 3 * max (Real.log (1 + 1) + 0.64) (4 * Real.log 3) ^ 2) <
      Real.log 3 * Real.log 3 *
        max (Real.log ((↑(N + 1 : ℕ) : ℝ) + ↑(N + 2 : ℕ)) + 0.64) (4 * Real.log 3) ^ 2 := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlow : Real.log (1 + 1) + 0.64 ≤ 4 * Real.log 3 := by
    have h : Real.log (1 + 1) ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    exact (add_le_add h le_rfl).trans (by linarith only [Real.log_three_gt_d9])
  rw [max_eq_right hlow, mul_left_comm R]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hL hL)
  have hhigh : (R + 1) * (4 * Real.log 3) <
      Real.log ((↑(N + 1 : ℕ) : ℝ) + ↑(N + 2 : ℕ)) + 0.64 := by
    have hl := Real.log_lt_log (Real.exp_pos _) hN
    rw [Real.log_exp] at hl
    have hp := (Real.exp_pos _).trans hN
    have he : (N : ℝ) ≤ (↑(N + 1 : ℕ) : ℝ) + ↑(N + 2 : ℕ) := by
      exact_mod_cast (by omega : N ≤ (N + 1) + (N + 2))
    linarith only [hl, Real.log_le_log hp he]
  calc
    _ ≤ ((R + 1) * (4 * Real.log 3)) ^ 2 := by
      rw [mul_pow (R + 1)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ < _ := (sq_lt_sq₀ (by positivity) (by
      exact (show 0 ≤ 4 * Real.log 3 by positivity).trans (le_max_right _ _))).mpr
        (hhigh.trans_le (le_max_left _ _))

/-- Abstract cap data can put all four columns on the height floor.
Without a restriction on floor inflation there is no uniform approximation. -/
theorem active_floors_unbounded {R : ℝ} (hR : 0 ≤ R) :
    let h : Fin 4 → ℕ := fun _ => 1
    ∃ (F : ℕ) (s t : Terms), 0 < F ∧
      content s.u s.v = 1 ∧ content t.u t.v = 1 ∧ Int.gcd s.x s.y = 1 ∧ Int.gcd t.x t.y = 1 ∧
      Reduced h s.u s.v ∧ TwoLog s ∧ TwoLog t ∧ Change s t ∧ s.product h < t.product h ∧
      (∀ z ∈ [s.u, s.v, t.u, t.v], cap h F (Real.log 3) z = Real.log 3) ∧
      R * weighted h F (Real.log 3) 4 t < weighted h F (Real.log 3) 4 s := by
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((R + 1) * (4 * Real.log 3)))
  let s : Terms := ⟨![1, 0, 0, 0], ![0, 1, 0, 0], ↑(N + 1 : ℕ), ↑(N + 2 : ℕ)⟩
  let t := ((s.swap.shift 1).swap.shift N)
  let F := 2 * N + 2
  have hF : 0 < F := by unfold F; omega
  have hr : Rebased s t := .swap (.shift 1 (.swap (.shift N (.refl _))))
  have hxy : t.x = 1 ∧ t.y = 1 := by
    simp [t, s, Terms.shift, Terms.swap]
  have hg : Int.gcd t.x t.y = 1 := by simp [hxy.1]
  have hc : content s.u s.v = 1 := by
    change content ![1, 0, 0, 0] ![0, 1, 0, 0] = 1
    decide
  have h₁ : cost h s.u = 1 := by rfl
  have h₂ : cost h s.v = 1 := by rfl
  have h₃ : cost h t.u = 2 := by rfl
  have h₄ : cost h t.v = 2 * N + 1 := by
    simp [cost, h, t, s, Terms.shift, Terms.swap, combine]
    omega
  have low (z : Vector4) (hz : cost h z ≤ F) : cap h F (Real.log 3) z = Real.log 3 := by
    refine max_eq_left (le_trans ((div_le_one (by exact_mod_cast hF : (0 : ℝ) < F)).mpr
      (by exact_mod_cast hz)) ?_)
    linarith only [Real.log_three_gt_d9]
  have ha := low s.u (by rw [h₁]; omega)
  have hb := low s.v (by rw [h₂]; omega)
  have hc' := low t.u (by rw [h₃]; unfold F; omega)
  have hd := low t.v (by rw [h₄]; unfold F; omega)
  refine ⟨F, s, t, hF, hc, hr.content_eq.trans hc, hr.gcd.symm.trans hg, hg,
    ?_, ?_, ?_, change_of_rebased hr, ?_, ?_, ?_⟩
  · constructor <;> simp [h, s, cost]
  · simp [TwoLog, s]
    omega
  · simp [TwoLog, hxy.1, hxy.2]
  · rw [Terms.product, Terms.product, h₁, h₂, h₃, h₄]
    omega
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · rw [floor_value hc' hd, floor_value ha hb, hxy.1, hxy.2]
    simp only [s, Int.natAbs_one, Nat.cast_one, Int.natAbs_natCast]
    exact floor_gap hR hN

end

end Max.Arithmetic.FourLogObjective
