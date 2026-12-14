import Max.Hypotheses.Electrostatics.SevenPlane

/-! # Projective lines meeting the original family

A line full of complex solutions need not contain any physical point.
If each independent ratio has finite fibers in the given family, project
again after excluding finitely many previously seen ratios. This gives
a boundary sequence on which all ratios from an unpaired coordinate are
injective. Triple rigidity rules this out in dimension three when
at most three coordinates vanish and all coefficients are active.
-/

namespace Max.Hypotheses.Electrostatics.SevenSystem

open MvPolynomial Filter Topology

set_option autoImplicit false

variable {ι α : Type*} [Fintype ι] {W : Submodule ℂ (ι → ℂ)} {a : ι → ℂ}
  {S : Set α} {f : α → ι → ℂ} {i k : ι}

private theorem avoid_step
    (sol : ∀ x ∈ S, ∃ t, Solution W a t ∧ cube t = f x) (inf : S.Infinite)
    (fib : ∀ j, j ≠ i → ∀ r : ℂ, {x | x ∈ S ∧ f x i / f x j = r}.Finite)
    (hk : k ≠ i) (n : ℕ) (prev : ∀ m : ℕ, m < n → ι → ℂ) :
    ∃ t, Solution W a t ∧ ‖t‖ = 1 ∧ ‖cube t i / cube t k‖ < 1 / (n + 1 : ℝ) ∧
      ∀ j, j ≠ i → ∀ m (h : m < n),
        cube t i / cube t j ≠ cube (prev m h) i / cube (prev m h) j := by
  classical
  let J := {j : ι // j ≠ i}
  let r (b : J × Fin n) := cube (prev b.2 b.2.isLt) i / cube (prev b.2 b.2.isLt) b.1
  let G : ι ⊕ (J × Fin n) → MvPolynomial ι ℂ :=
    Sum.elim X (fun b => X i ^ 3 - C (r b) * X b.1.val ^ 3)
  let R := ComplexProjection.ratioValues (equations W W a) G (X i ^ 3) (X k ^ 3)
  let B := ⋃ b : J × Fin n, {x | x ∈ S ∧ f x i / f x b.1 = r b}
  have bad : B.Finite := Set.finite_iUnion fun b => fib b.1 b.1.property (r b)
  have many : R.Infinite := by
    intro small
    apply inf.sdiff bad
    apply Set.Finite.of_finite_fibers (fun x => f x i / f x k) (small.subset ?_)
    · intro z _
      exact (fib k hk z).subset fun _ hx => ⟨hx.1.1, hx.2⟩
    rintro _ ⟨x, ⟨hx, out⟩, rfl⟩
    obtain ⟨t, ht, eq⟩ := sol x hx
    refine ⟨t, (equations_iff W W a t ht.ne).mpr ⟨⟨ht.mem, ht.mem⟩, ht.grad⟩, ?_, ?_, ?_⟩
    · rintro (j | b)
      · simpa [G] using ht.ne j
      simp only [G, Sum.elim_inr, map_sub, map_mul, map_pow, eval_X, eval_C]
      intro h
      apply out
      refine Set.mem_iUnion.mpr ⟨b, hx, ?_⟩
      rw [← eq]
      exact (div_eq_iff (pow_ne_zero 3 (ht.ne b.1))).mpr (sub_eq_zero.mp h)
    · simpa using ht.ne k
    · dsimp only
      rw [← eq, map_pow, map_pow, eval_X, eval_X]
      rfl
  have cof := ComplexProjection.ratio_cofinite many
  obtain ⟨z, hz, hz'⟩ := (infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds _
    (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))).exists_notMem_finite cof
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨t, he, hg, _, rfl⟩ := Set.notMem_compl_iff.mp hz'
  have ne (j) : t j ≠ 0 := by simpa [G] using hg (.inl j)
  obtain ⟨mem, grad⟩ := (equations_iff W W a t ne).mp he
  obtain ⟨u, hu, unit, _, ratios⟩ := (show Solution W a t from ⟨ne, mem.1, grad⟩).normalize i
  refine ⟨u, hu, unit, ?_, ?_⟩
  · rw [ratios]
    simpa only [cube, map_pow, eval_X] using hz
  intro j hj m hm h
  rw [ratios] at h
  have miss := hg (.inr (⟨j, hj⟩, ⟨m, hm⟩))
  simp only [G, Sum.elim_inr, map_sub, map_mul, map_pow, eval_X, eval_C] at miss
  exact miss (sub_eq_zero.mpr ((div_eq_iff (pow_ne_zero 3 (ne j))).mp h))

theorem avoiding_contact
    (sol : ∀ x ∈ S, ∃ t, Solution W a t ∧ cube t = f x) (inf : S.Infinite)
    (fib : ∀ j, j ≠ i → ∀ r : ℂ, {x | x ∈ S ∧ f x i / f x j = r}.Finite)
    (hk : k ≠ i) :
    ∃ A : Contact W W a, i ∈ zeros A.s ∧
      ∀ j, j ≠ i → Function.Injective (fun n => cube (A.t n) i / cube (A.t n) j) := by
  choose next soln unit small fresh using avoid_step sol inf fib hk
  let t : ℕ → ι → ℂ := Nat.strongRec (motive := fun _ => ι → ℂ) next
  have step (n) : t n = next n (fun m _ => t m) := Nat.strongRec_eq _ _
  have inj (j) (hj : j ≠ i) : Function.Injective (fun n => cube (t n) i / cube (t n) j) := by
    have ne (n m) (h : m < n) : cube (t n) i / cube (t n) j ≠ cube (t m) i / cube (t m) j := by
      rw [step n]
      exact fresh n _ j hj m h
    intro m n eq
    exact le_antisymm (le_of_not_gt fun h => ne m n h eq) (le_of_not_gt fun h => ne n m h eq.symm)
  have sphere (n) : t n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, step n]
    exact unit _ _
  have ht (n) : Solution W a (t n) := by rw [step n]; exact soln _ _
  have lim : Tendsto (fun n => cube (t n) i / cube (t n) k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    rw [step n]
    exact (small _ _).le
  obtain ⟨s, hs, φ, inc, conv⟩ := (isCompact_sphere _ _).tendsto_subseq sphere
  rw [Metric.mem_sphere, dist_zero_right] at hs
  refine ⟨⟨t ∘ φ, s, fun _ => ht _, fun _ => (ht _).mem, conv,
    norm_ne_zero_iff.mp (hs ▸ one_ne_zero), i, k, (inj k hk).comp inc.injective⟩,
    ?_, fun j hj => (inj j hj).comp inc.injective⟩
  have h := (lim.comp inc.tendsto_atTop).mul ((conv.apply_nhds k).pow 3)
  rw [zero_mul] at h
  apply mem_zeros.mpr
  apply cube_zero.mp
  apply tendsto_nhds_unique_of_eventuallyEq ((conv.apply_nhds i).pow 3) h
  exact Eventually.of_forall fun n => (div_mul_cancel₀ _ (pow_ne_zero 3 ((ht (φ n)).ne k))).symm

def Free (W : Submodule ℂ (ι → ℂ)) (i : ι) : Prop :=
  ∀ j, j ≠ i → ∃ w ∈ W, w j = 0 ∧ w i ≠ 0

namespace Contact

variable (A : Contact W W a)

theorem four_zeros (dim : Module.finrank ℂ W = 3) (ha : ∀ k, a k ≠ 0)
    (free : Free W i) (hi : i ∈ zeros A.s)
    (inj : ∀ k, k ≠ i → Function.Injective (fun n => cube (A.t n) i / cube (A.t n) k)) :
    4 ≤ (zeros A.s).card := by
  by_contra! h
  obtain ⟨j, r, u, _, ui, uj, ev⟩ := proportional_of_contact dim ha free A hi (by omega)
  have ji : j ≠ i := fun h => zero_ne_one (ui.symm.trans (h ▸ uj))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  have eq (n) (hn : N ≤ n) : cube (A.t n) i / cube (A.t n) j = 1 / r := by
    rw [hN n hn, mul_comm, ← div_div, cube, div_self (pow_ne_zero 3 ((A.sol n).ne i))]
  exact (Nat.ne_of_lt (Nat.lt_succ_self N)) ((inj j ji)
    ((eq N le_rfl).trans (eq (N + 1) (Nat.le_succ _)).symm))

end Contact

/-- At an unpaired coordinate either four coordinates vanish together
or a ratio is fixed on infinitely many members of the original family. -/
theorem contact_or_ratio (dim : Module.finrank ℂ W = 3) (ha : ∀ l, a l ≠ 0)
    (hm : Many W W a) (sol : ∀ x ∈ S, ∃ t, Solution W a t ∧ cube t = f x) (inf : S.Infinite)
    (free : ∀ j, j ≠ i → ∃ w ∈ W, w j = 0 ∧ w i ≠ 0) :
    (∃ w ∈ W, w ≠ 0 ∧ w i = 0 ∧ 4 ≤ (zeros w).card) ∨
    (∃ j, j ≠ i ∧ ∃ r : ℂ, {x | x ∈ S ∧ f x i / f x j = r}.Infinite) := by
  obtain ⟨k, vary⟩ := hm.varying i
  have hk : k ≠ i := by
    rintro rfl
    apply vary
    apply (Set.finite_singleton (1 : ℂ)).subset
    rintro _ ⟨t, ht, _, rfl⟩
    exact div_self (pow_ne_zero 3 (ht.ne k))
  by_contra! none
  obtain ⟨A, hi, inj⟩ := avoiding_contact sol inf
    none.2 hk
  have small := none.1 _ A.cube_mem A.cube_ne (cube_zero.mpr (mem_zeros.mp hi))
  exact small.not_ge (by simpa [zeros] using A.four_zeros dim ha free hi inj)

/-- In any specified infinite family, some independent pair of coordinates
has constant ratio on an infinite subfamily. -/
theorem family_ratio (dim : Module.finrank ℂ W = 3) (hs : Sparse W) (ha : ∀ l, a l ≠ 0)
    (hm : Many W W a) (sol : ∀ x ∈ S, ∃ t, Solution W a t ∧ cube t = f x) (inf : S.Infinite) :
    ∃ i j, (∃ w ∈ W, w j = 0 ∧ w i ≠ 0) ∧
      ∃ r : ℂ, {x | x ∈ S ∧ f x i / f x j = r}.Infinite := by
  obtain ⟨i, free⟩ := singleton_coordinate dim hs hm
  rcases contact_or_ratio dim ha hm sol inf free with ⟨w, hw, nw, _, many⟩ | ⟨j, hj, fixed⟩
  · have h : (zeros w).card ≤ 3 := hs w hw nw
    omega
  exact ⟨i, j, free j hj, fixed⟩

end Max.Hypotheses.Electrostatics.SevenSystem
