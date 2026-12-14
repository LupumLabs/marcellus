import Max.Whitney.FutureWorkWidth
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Signed row approximation under changing energy transports

Work in the physical energy inner product. A backward step takes a terminal Riesz row
one phase closer to the common capture. A visible affine offset is to be restored
separately. The transport space can be the full invariant physical space: the invisible
kernel at the capture need not be invariant. Restrict to that fiber only for the final
measurement and minimax lower bound.

* `accumulated_leakage` handles varying phase spaces and reduced extractors.
* `remesh_cayley_certificate` treats noncommuting midpoint and remesh words on a
  common energy carrier. The inverse of a local midpoint generator need not be local.
* `exact_remesh_signed_capture` chooses one finite measurement space before any label.
* `Selector.fixed_energy_receipt_rank_lower` supplies the growing counterexample on
  a reachable fixed-energy sphere at one exposed port.
-/

namespace Max.SignedReadoutTransport

open scoped BigOperators RealInnerProductSpace

section Transport

variable {X S : ℕ → Type*}
variable [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
variable [∀ n, NormedAddCommGroup (S n)] [∀ n, NormedSpace ℝ (S n)]

/-- Run a backward word in pullback order, starting from its terminal row. -/
def orbit (P : ∀ n, X n →ₗ[ℝ] X (n+1)) (seed : X 0) : (n : ℕ) → X n
  | 0 => seed
  | n+1 => P n (orbit P seed n)

/-- A local, operator-level certificate. The reduced rows can change phase or dimension.
Only the dimension and basis at the common capture determine the number of measurements.
The budget sums *transported extractor defects*, not the number of clock or mesh events. -/
theorem accumulated_leakage
    (P : ∀ n, X n →ₗ[ℝ] X (n+1)) (D : ∀ n, S n →ₗ[ℝ] S (n+1))
    (lift : ∀ n, S n →ₗ[ℝ] X n) (q : X 0) (z : S 0) (η : ℕ → ℝ) (N : ℕ)
    (physical : ∀ n < N, ∀ x, ‖P n x‖ ≤ ‖x‖)
    (reduced : ∀ n < N, ∀ s, ‖D n s‖ ≤ ‖s‖)
    (nonneg : ∀ n < N, 0 ≤ η n)
    (defect : ∀ n < N, ∀ s, ‖P n (lift n s) - lift (n+1) (D n s)‖ ≤ η n*‖s‖) :
    ‖orbit P q N - lift N (orbit D z N)‖ ≤
      ‖q-lift 0 z‖ + (∑ n ∈ Finset.range N, η n)*‖z‖ := by
  have hsize (j : ℕ) (hj : j ≤ N) : ‖orbit D z j‖ ≤ ‖z‖ := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (reduced j (by omega) _).trans (ih (by omega))
  have hrow (j : ℕ) (hj : j ≤ N) : ‖orbit P q j-lift j (orbit D z j)‖ ≤
      ‖q-lift 0 z‖+(∑ i ∈ Finset.range j, η i)*‖z‖ := by
    induction j with
    | zero => simp [orbit]
    | succ j ih =>
      have hn : j < N := by omega
      have hstep := (defect j hn (orbit D z j)).trans
        (mul_le_mul_of_nonneg_left (hsize j hn.le) (nonneg j hn))
      change ‖P j (orbit P q j)-lift (j+1) (D j (orbit D z j))‖ ≤ _
      calc
        _ = ‖P j (orbit P q j-lift j (orbit D z j)) +
              (P j (lift j (orbit D z j))-lift (j+1) (D j (orbit D z j)))‖ := by
          rw [map_sub]; congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ (‖q-lift 0 z‖+(∑ i ∈ Finset.range j, η i)*‖z‖) + η j*‖z‖ :=
          add_le_add ((physical j hn _).trans (ih hn.le)) hstep
        _ = _ := by rw [Finset.sum_range_succ]; ring
  exact hrow N le_rfl

end Transport

section Read

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same signed measurements serve every future label. The coefficients may be chosen
after capture. A radius bound gives a worst-history error on any contained set. -/
theorem common_receipt {m : ℕ} {Label : Type*} (basis : Fin m → E)
    (q : Label → E) (c : Label → Fin m → ℝ) {δ ρ : ℝ}
    (fit : ∀ a, ‖q a - ∑ i, c a i • basis i‖ ≤ δ)
    (x : E) (hx : ‖x‖ ≤ ρ) (a : Label) :
    |⟪q a,x⟫ - ∑ i, c a i * ⟪basis i,x⟫| ≤ δ*ρ := by
  rw [show ⟪q a,x⟫ - ∑ i, c a i*⟪basis i,x⟫ =
    ⟪q a - ∑ i, c a i • basis i,x⟫ by simp [inner_sub_left,sum_inner,real_inner_smul_left]]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (fit a) hx (norm_nonneg _) ((norm_nonneg _).trans (fit a)))

/-- A common subspace certificate really is a capture of at most finrank W signed
scalars, with label-specific coefficients and arbitrary contained histories. -/
theorem subspace_receipt {Label : Type*} (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (q : Label → E) {η : ℝ} (near : ∀ a, ∃ v : W, ‖q a-(v:E)‖ ≤ η) :
    ∃ b : Fin (Module.finrank ℝ W) → E, ∃ c : Label → Fin (Module.finrank ℝ W) → ℝ,
      ∀ ρ x, ‖x‖ ≤ ρ → ∀ a, |⟪q a,x⟫-∑ i,c a i*⟪b i,x⟫| ≤ η*ρ := by
  choose v hv using near
  let Q := stdOrthonormalBasis ℝ W
  let b := W.subtypeₗᵢ ∘ Q
  let c (a : Label) (i : Fin (Module.finrank ℝ W)) : ℝ := Q.repr (v a) i
  refine ⟨b,c,fun ρ x hx a => common_receipt b q c ?_ x hx a⟩
  intro j
  have h : (∑ i,Q.repr (v j) i • b i) = (v j:E) := by
    simpa [b] using congrArg W.subtype (Q.sum_repr (v j))
  change ‖q j-∑ i,Q.repr (v j) i • b i‖ ≤ η
  rw [h]
  exact hv j

/-- Preservation of each local pairing gives preservation of the endpoint pairing. -/
theorem adjoint_pairing {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)]
    [∀ n, InnerProductSpace ℝ (X n)]
    (P : ∀ n, X n →ₗ[ℝ] X (n+1)) (q : X 0) (x : ∀ n, X n) (N : ℕ)
    (physical : ∀ n < N, ∀ r, ⟪P n r,x (n+1)⟫ = ⟪r,x n⟫) :
    ⟪orbit P q N,x N⟫ = ⟪q,x 0⟫ := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact (physical N (Nat.lt_succ_self N) _).trans
      (ih fun n hn => physical n (Nat.lt_succ_of_lt hn))

end Read

section Increments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Event : Type*}

/-- The head acts last: the row is pulled back from terminal seed to the capture. -/
def actualRow (D : Event → E →ₗ[ℝ] E) (q : E) : List Event → E
  | [] => q
  | e::es => actualRow D q es + D e (actualRow D q es)

/-- Depth s retains terms of degrees strictly below s. No commutation or sorting of
letters is used. This recursive definition specifies the approximant, not its runtime. -/
def truncatedRow (D : Event → E →ₗ[ℝ] E) (q : E) : List Event → ℕ → E
  | [], 0 => 0
  | [], _+1 => q
  | _::_, 0 => 0
  | e::es, s+1 => truncatedRow D q es (s+1) + D e (truncatedRow D q es s)

@[simp] theorem truncated_zero (D : Event → E →ₗ[ℝ] E) (q : E) (es : List Event) :
    truncatedRow D q es 0 = 0 := by cases es <;> rfl

private def weight (L : Event → ℝ) : List Event → ℝ
  | [] => 1
  | e::es => (1+2*L e)*weight L es

/-- The weighted error recursion sums the tail of all ordered increment products.
It uses the actual increment norms, independently of the number of admitted events. -/
private theorem tail_weighted (D : Event → E →ₗ[ℝ] E) (L : Event → ℝ)
    (nonneg : ∀ e, 0 ≤ L e) (increment : ∀ e x, ‖D e x‖ ≤ L e*‖x‖)
    (q : E) (word : List Event) (s : ℕ) :
    (2:ℝ)^s * ‖actualRow D q word-truncatedRow D q word s‖ ≤ weight L word*‖q‖ := by
  induction word generalizing s with
  | nil =>
    cases s <;> simp [actualRow,truncatedRow,weight]
  | cons e es ih =>
    cases s with
    | zero =>
      have h := ih 0
      simp only [pow_zero,one_mul,truncated_zero,sub_zero] at h ⊢
      change ‖actualRow D q es+D e (actualRow D q es)‖ ≤ (1+2*L e)*weight L es*‖q‖
      calc
        _ ≤ ‖actualRow D q es‖ + L e*‖actualRow D q es‖ :=
          (norm_add_le _ _).trans (add_le_add_right (increment _ _) _)
        _ ≤ (1+2*L e)*‖actualRow D q es‖ := by nlinarith [mul_nonneg (nonneg e) (norm_nonneg (actualRow D q es))]
        _ ≤ (1+2*L e)*(weight L es*‖q‖) :=
          mul_le_mul_of_nonneg_left h (by linarith [nonneg e])
        _ = _ := by ring
    | succ s =>
      let a := actualRow D q es
      let top := truncatedRow D q es (s+1)
      let prev := truncatedRow D q es s
      have split : ‖(a+D e a)-(top+D e prev)‖ ≤ ‖a-top‖+L e*‖a-prev‖ := by
        rw [show (a+D e a)-(top+D e prev) = a-top+D e (a-prev) by rw [map_sub]; abel]
        exact (norm_add_le _ _).trans (add_le_add_right (increment _ _) _)
      change (2:ℝ)^(s+1)*‖(a+D e a)-(top+D e prev)‖ ≤ (1+2*L e)*weight L es*‖q‖
      calc
        _ ≤ 2^(s+1)*(‖a-top‖+L e*‖a-prev‖) := mul_le_mul_of_nonneg_left split (by positivity)
        _ = 2^(s+1)*‖a-top‖+2*L e*(2^s*‖a-prev‖) := by rw [pow_succ]; ring
        _ ≤ weight L es*‖q‖+2*L e*(weight L es*‖q‖) := add_le_add (ih (s+1))
          (mul_le_mul_of_nonneg_left (ih s) (by linarith [nonneg e]))
        _ = _ := by ring

private theorem weight_exp (L : Event → ℝ) (nonneg : ∀ e, 0 ≤ L e) (word : List Event) :
    weight L word ≤ Real.exp (2*(word.map L).sum) := by
  induction word with
  | nil => simp [weight]
  | cons e es ih =>
    have h := Real.add_one_le_exp (2*L e)
    rw [add_comm] at h
    simp only [List.map_cons,List.sum_cons,mul_add,Real.exp_add,weight]
    exact (mul_le_mul_of_nonneg_left ih (by linarith [nonneg e])).trans
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

/-- Uniform truncation for bounded total impulse. If Lₑ≤C Δtₑ, then B=C·T suffices.
The theorem applies to energy coordinates of arbitrary real, noncommuting row transports. -/
theorem ordered_tail (D : Event → E →ₗ[ℝ] E) (L : Event → ℝ)
    (nonneg : ∀ e, 0 ≤ L e) (increment : ∀ e x, ‖D e x‖ ≤ L e*‖x‖)
    (q : E) (word : List Event) (s : ℕ) {B : ℝ} (budget : (word.map L).sum ≤ B) :
    ‖actualRow D q word-truncatedRow D q word s‖ ≤ Real.exp (2*B)*‖q‖ / 2^s := by
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^s)).2
  rw [mul_comm]
  have h := (weight_exp L nonneg word).trans (Real.exp_le_exp.mpr (by linarith : 2*(word.map L).sum ≤ 2*B))
  exact (tail_weighted D L nonneg increment q word s).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- All generator words of length at most k, including the empty word exactly once. -/
def Word (r : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Unit ⊕ (Fin r × Word r k)

instance wordFintype (r : ℕ) : (k : ℕ) → Fintype (Word r k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI := wordFintype r k
    inferInstanceAs (Fintype (Unit ⊕ (Fin r × Word r k)))

theorem word_card (r k : ℕ) : Fintype.card (Word r k) = ∑ i ∈ Finset.range (k+1), r^i := by
  induction k with
  | zero => simp [Word]
  | succ k ih =>
    change Fintype.card (Unit ⊕ (Fin r × Word r k)) = _
    rw [Fintype.card_sum,Fintype.card_prod,ih, Fintype.card_unit,Fintype.card_fin]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum,pow_zero]
    omega

def dictionary {r : ℕ} (G : Fin r → E →ₗ[ℝ] E) (q : E) : (k : ℕ) → Word r k → E
  | 0, _ => q
  | _+1, .inl _ => q
  | k+1, .inr (i,w) => G i (dictionary G q k w)

def wordSpace {r : ℕ} (G : Fin r → E →ₗ[ℝ] E) (q : E) (k : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (dictionary G q k))

theorem wordSpace_dimension {r : ℕ} (G : Fin r → E →ₗ[ℝ] E) (q : E) (k : ℕ) :
    Module.finrank ℝ (wordSpace G q k) ≤ ∑ i ∈ Finset.range (k+1), r^i := by
  rw [← word_card]
  exact finrank_range_le_card (R:=ℝ) _

private theorem seed_mem {r : ℕ} (G : Fin r → E →ₗ[ℝ] E) (q : E) (k : ℕ) :
    q ∈ wordSpace G q k := by
  cases k with
  | zero => exact Submodule.subset_span ⟨(),rfl⟩
  | succ k => exact Submodule.subset_span ⟨Sum.inl (),rfl⟩

private def padWord (r : ℕ) : (k : ℕ) → Word r k → Word r (k+1)
  | 0,_ => Sum.inl ()
  | _+1,.inl _ => Sum.inl ()
  | k+1,.inr (i,w) => Sum.inr (i,padWord r k w)

private theorem dictionary_pad {r : ℕ} (G : Fin r → E →ₗ[ℝ] E) (q : E)
    (k : ℕ) (w : Word r k) : dictionary G q (k+1) (padWord r k w) = dictionary G q k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases w with _|⟨i,w⟩
    · rfl
    · exact congrArg (G i) (ih w)

theorem wordSpace_mono {r : ℕ} (G : Fin r → E →ₗ[ℝ] E) (q : E) :
    Monotone (wordSpace G q) := by
  apply monotone_nat_of_le_succ
  intro k
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact Submodule.subset_span ⟨padWord r k w,dictionary_pad G q k w⟩

private theorem generator_mem {r : ℕ} (G : Fin r → E →ₗ[ℝ] E) (q : E) (k : ℕ)
    (i : Fin r) {x : E} (hx : x ∈ wordSpace G q k) : G i x ∈ wordSpace G q (k+1) := by
  have hs : wordSpace G q k ≤ (wordSpace G q (k+1)).comap (G i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact Submodule.subset_span ⟨Sum.inr (i,w),rfl⟩
  exact hs hx

/-- Membership in the *same* word dictionary for every continuation, including when
the event alphabet itself is infinite. The increments must be linear combinations of
the same r maps on these rows. -/
theorem truncated_mem {r : ℕ} (G : Fin r → E →ₗ[ℝ] E) (D : Event → E →ₗ[ℝ] E)
    (c : Event → Fin r → ℝ) (bind : ∀ e x, D e x = ∑ i, c e i • G i x)
    (q : E) (word : List Event) (k : ℕ) :
    truncatedRow D q word (k+1) ∈ wordSpace G q k := by
  induction word generalizing k with
  | nil => exact seed_mem G q k
  | cons e es ih =>
    cases k with
    | zero => simpa [truncatedRow] using ih 0
    | succ k =>
      change truncatedRow D q es (k+2) + D e (truncatedRow D q es (k+1)) ∈ _
      rw [bind]
      exact (wordSpace G q (k+1)).add_mem (ih (k+1)) ((wordSpace G q (k+1)).sum_mem
        fun i _ => (wordSpace G q (k+1)).smul_mem _ (generator_mem G q k i (ih k)))

/-- Finite-dimensional common row space, uniform signed accuracy, arbitrary label after
capture. The generator bound is on the actual step increment, not solely its infinitesimal
generator. A numerical time stepping adapter must prove that distinction. -/
theorem finite_generator_certificate {r : ℕ} (G : Fin r → E →ₗ[ℝ] E)
    (D : Event → E →ₗ[ℝ] E) (c : Event → Fin r → ℝ)
    (bind : ∀ e x, D e x = ∑ i, c e i • G i x) (L : Event → ℝ)
    (nonneg : ∀ e, 0 ≤ L e) (increment : ∀ e x, ‖D e x‖ ≤ L e*‖x‖)
    (q : E) (B : ℝ) (k : ℕ) :
    Module.finrank ℝ (wordSpace G q k) ≤ ∑ i ∈ Finset.range (k+1), r^i ∧
      ∀ word : List Event, (word.map L).sum ≤ B → ∃ a ∈ wordSpace G q k,
        ‖actualRow D q word-a‖ ≤ Real.exp (2*B)*‖q‖/2^(k+1) :=
  ⟨wordSpace_dimension G q k, fun word budget =>
    ⟨_,truncated_mem G D c bind q word k,ordered_tail D L nonneg increment q word _ budget⟩⟩

/-- Alternative to counting a global generator alphabet. A word of at most k
increments stays within k certified collar expansions, even if labels are unlimited. -/
theorem truncated_mem_layers (V : ℕ → Submodule ℝ E) (mono : Monotone V)
    (q : E) (seed : q ∈ V 0) (p : ℕ) (D : Event → E →ₗ[ℝ] E)
    (band : ∀ e j x, x ∈ V j → D e x ∈ V (j+p)) (word : List Event) (k : ℕ) :
    truncatedRow D q word (k+1) ∈ V (k*p) := by
  induction word generalizing k with
  | nil => exact mono (Nat.zero_le _) seed
  | cons e rest ih =>
    cases k with
    | zero => simpa [truncatedRow] using ih 0
    | succ k =>
      apply (V ((k+1)*p)).add_mem (ih (k+1))
      simpa only [Nat.succ_mul] using band e (k*p) _ (ih k)

def runWord (U : Event → E →ₗ[ℝ] E) (q : E) : List Event → E
  | [] => q
  | e::rest => U e (runWord U q rest)

private theorem actualRow_size (D : Event → E →ₗ[ℝ] E) (L : Event → ℝ)
    (bound : ∀ e x, ‖D e x‖ ≤ L e*‖x‖) (q : E)
    (word : List Event) : ‖actualRow D q word‖ ≤ Real.exp (word.map L).sum*‖q‖ := by
  induction word with
  | nil => simp [actualRow]
  | cons e rest ih =>
    let x := actualRow D q rest
    have h : ‖x+D e x‖ ≤ (1+L e)*‖x‖ := by
      calc
        _ ≤ ‖x‖+L e*‖x‖ := (norm_add_le _ _).trans (add_le_add_right (bound _ _) _)
        _ = _ := by ring
    simp only [List.map_cons,List.sum_cons,Real.exp_add]
    rw [mul_assoc]
    exact h.trans (mul_le_mul (by simpa [add_comm] using Real.add_one_le_exp (L e)) ih
      (norm_nonneg x) (Real.exp_pos _).le)

/-- Approximation of each exact transport may add a summable physical defect. Only
the surrogate prefix needs an exponential norm bound. The exact steps are nonexpansive. -/
theorem product_perturbation (U D : Event → E →ₗ[ℝ] E) (L δ : Event → ℝ)
    (hL : ∀ e, 0 ≤ L e) (hδ : ∀ e, 0 ≤ δ e) (exactStep : ∀ e x, ‖U e x‖ ≤ ‖x‖)
    (size : ∀ e x, ‖D e x‖ ≤ L e*‖x‖)
    (localErr : ∀ e x, ‖U e x-(x+D e x)‖ ≤ δ e*‖x‖) (q : E) (word : List Event) :
    ‖runWord U q word-actualRow D q word‖ ≤
      (word.map δ).sum * (Real.exp (word.map L).sum*‖q‖) := by
  induction word with
  | nil => simp [runWord,actualRow]
  | cons e rest ih =>
    let x := runWord U q rest
    let y := actualRow D q rest
    have hvec : U e x-(y+D e y) = U e (x-y)+(U e y-(y+D e y)) := by rw [map_sub]; abel
    have hδs : 0 ≤ (rest.map δ).sum := List.sum_nonneg fun t ht => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact hδ i
    change ‖U e x-(y+D e y)‖ ≤ _
    rw [hvec]
    simp only [List.map_cons,List.sum_cons]
    calc
      _ ≤ ‖x-y‖+δ e*‖y‖ := (norm_add_le _ _).trans (add_le_add (exactStep _ _) (localErr _ _))
      _ ≤ (rest.map δ).sum*(Real.exp (rest.map L).sum*‖q‖) +
          δ e*(Real.exp (rest.map L).sum*‖q‖) :=
        add_le_add ih (mul_le_mul_of_nonneg_left (actualRow_size D L size q rest) (hδ e))
      _ = (δ e+(rest.map δ).sum)*(Real.exp (rest.map L).sum*‖q‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [hL e])) (norm_nonneg _)) (add_nonneg (hδ _) hδs)

/-- A cost-free baseline transfer may move arbitrarily far *within* each admitted layer.
R may be noninvertible and need not commute with D, U, or other baseline transfers. -/
def mixedApprox (R D : Event → E →ₗ[ℝ] E) (q : E) : List Event → ℕ → E
  | [],0 => 0
  | [],_+1 => q
  | _::_,0 => 0
  | e::w,k+1 => R e (mixedApprox R D q w (k+1)) + D e (mixedApprox R D q w k)

@[simp] theorem mixed_zero (R D : Event → E →ₗ[ℝ] E) (q : E) (word : List Event) :
    mixedApprox R D q word 0 = 0 := by cases word <;> rfl

private theorem list_mass_nonneg (f : Event → ℝ) (hf : ∀ e, 0 ≤ f e) (w : List Event) :
    0 ≤ (w.map f).sum := List.sum_nonneg fun x hx => by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
  exact hf e

private theorem weight_one (L : Event → ℝ) (hL : ∀ e, 0 ≤ L e) (w : List Event) :
    1 ≤ weight L w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change 1 ≤ (1+2*L e)*weight L w
    exact one_le_mul_of_one_le_of_one_le (by linarith [hL e]) ih

private theorem run_contraction (U : Event → E →ₗ[ℝ] E) (unit : ∀ e x, ‖U e x‖ ≤ ‖x‖)
    (q : E) (w : List Event) : ‖runWord U q w‖ ≤ ‖q‖ := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih => exact (unit e _).trans ih

private theorem mixed_error (U R D : Event → E →ₗ[ℝ] E) (L δ : Event → ℝ)
    (hL : ∀ e, 0 ≤ L e) (hδ : ∀ e, 0 ≤ δ e)
    (unit : ∀ e x, ‖U e x‖ ≤ ‖x‖) (base : ∀ e x, ‖R e x‖ ≤ ‖x‖)
    (incr : ∀ e x, ‖D e x‖ ≤ L e*‖x‖)
    (defect : ∀ e x, ‖U e x-(R e x+D e x)‖ ≤ δ e*‖x‖)
    (q : E) (w : List Event) (k : ℕ) :
    ‖runWord U q w-mixedApprox R D q w k‖ ≤
      weight L w*((1/2:ℝ)^k+(w.map δ).sum)*‖q‖ := by
  induction w generalizing k with
  | nil => cases k <;> simp [mixedApprox,runWord,weight]
  | cons e w ih =>
    cases k with
    | zero =>
      rw [mixed_zero,sub_zero,pow_zero]
      have hc : 1 ≤ weight L (e::w)*(1+((e::w).map δ).sum) :=
        one_le_mul_of_one_le_of_one_le (weight_one L hL _) (by linarith [list_mass_nonneg δ hδ (e::w)])
      exact (run_contraction U unit q _).trans
        (by simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg q))
    | succ k =>
      let x := runWord U q w
      let a := mixedApprox R D q w (k+1)
      let b := mixedApprox R D q w k
      have he : U e x-(R e a+D e b) =
          (U e x-(R e x+D e x)) + (R e (x-a)+D e (x-b)) := by
        rw [map_sub,map_sub]; abel
      have h₀ := (defect e x).trans (mul_le_mul_of_nonneg_left (run_contraction U unit q w) (hδ e))
      have h₁ := (base e (x-a)).trans (ih (k+1))
      have h₂ := (incr e (x-b)).trans (mul_le_mul_of_nonneg_left (ih k) (hL e))
      change ‖U e x-(R e a+D e b)‖ ≤ _
      rw [he]
      have hsum := list_mass_nonneg δ hδ w
      have hwm : 0 ≤ weight L w-1 := sub_nonneg.mpr (weight_one L hL w)
      have hw : 0 ≤ weight L w := zero_le_one.trans (weight_one L hL w)
      have hslack : 0 ≤ ‖q‖*(δ e*(weight L w-1)+2*L e*weight L w*δ e+L e*weight L w*(w.map δ).sum) :=
        mul_nonneg (norm_nonneg _) (add_nonneg
          (add_nonneg (mul_nonneg (hδ _) hwm) (mul_nonneg (mul_nonneg
            (mul_nonneg (by norm_num) (hL e)) hw) (hδ _))) (mul_nonneg (mul_nonneg (hL e) hw) hsum))
      calc
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₀ ((norm_add_le _ _).trans (add_le_add h₁ h₂)))
        _ ≤ _ := le_add_of_nonneg_right hslack
        _ = _ := by simp only [weight,List.map_cons,List.sum_cons,pow_succ]; ring

theorem mixed_mem_layers (V : ℕ → Submodule ℝ E) (mono : Monotone V) (q : E)
    (seed : q ∈ V 0) (p : ℕ) (R D : Event → E →ₗ[ℝ] E)
    (keep : ∀ e j x, x ∈ V j → R e x ∈ V j)
    (band : ∀ e j x, x ∈ V j → D e x ∈ V (j+p)) (w : List Event) (k : ℕ) :
    mixedApprox R D q w (k+1) ∈ V (k*p) := by
  induction w generalizing k with
  | nil => exact mono (Nat.zero_le _) seed
  | cons e w ih =>
    cases k with
    | zero => simpa [mixedApprox] using keep e 0 _ (by simpa using ih 0)
    | succ k =>
      apply (V ((k+1)*p)).add_mem (keep e _ _ (ih (k+1)))
      simpa only [Nat.succ_mul] using band e (k*p) _ (ih k)

/-- Mixed evolution/remesh certificate. R is layer-preserving and contractive, D
expands at most p layers and is charged by total impulse B. The discrepancy from
the actual admitted U is charged by total transverse defect Δ. An exact R-only
remesh costs zero regardless of its size or position in the word. -/
theorem mixed_layer_certificate (U R D : Event → E →ₗ[ℝ] E) (L δ : Event → ℝ)
    (hL : ∀ e, 0 ≤ L e) (hδ : ∀ e, 0 ≤ δ e)
    (unit : ∀ e x, ‖U e x‖ ≤ ‖x‖) (base : ∀ e x, ‖R e x‖ ≤ ‖x‖)
    (incr : ∀ e x, ‖D e x‖ ≤ L e*‖x‖)
    (defect : ∀ e x, ‖U e x-(R e x+D e x)‖ ≤ δ e*‖x‖)
    (V : ℕ → Submodule ℝ E) (mono : Monotone V) (q : E) (seed : q ∈ V 0) (p k : ℕ)
    (keep : ∀ e j x, x ∈ V j → R e x ∈ V j)
    (band : ∀ e j x, x ∈ V j → D e x ∈ V (j+p)) (w : List Event) {B Δ : ℝ}
    (budget : (w.map L).sum ≤ B) (loss : (w.map δ).sum ≤ Δ) :
    ∃ a ∈ V (k*p), ‖runWord U q w-a‖ ≤ Real.exp (2*B)*((1/2:ℝ)^(k+1)+Δ)*‖q‖ := by
  refine ⟨_,mixed_mem_layers V mono q seed p R D keep band w k,?_⟩
  have hW := (weight_exp L hL w).trans (Real.exp_le_exp.mpr (by linarith : 2*(w.map L).sum ≤ 2*B))
  have hpos : 0 ≤ (1/2:ℝ)^(k+1)+(w.map δ).sum := add_nonneg (by positivity) (list_mass_nonneg δ hδ w)
  exact (mixed_error U R D L δ hL hδ unit base incr defect q w (k+1)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hW (add_le_add_right loss _) hpos (Real.exp_pos _).le)
      (norm_nonneg _))

end Increments

section Cayley

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- H is the signed half-step generator in backward energy coordinates. -/
def CayleyLaw (H U : E →ₗ[ℝ] E) : Prop := ∀ x, U x-x = H (x+U x)

theorem cayley_isometry (H U : E →ₗ[ℝ] E) (skew : ∀ x, ⟪x,H x⟫ = 0)
    (law : CayleyLaw H U) (x : E) : ‖U x‖ = ‖x‖ := by
  have h := skew (x+U x)
  rw [← law x,inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (U x) x] at h
  nlinarith [norm_nonneg x,norm_nonneg (U x)]

noncomputable def relaxation (κ : ℝ) (H : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  (1-κ) • LinearMap.id + κ • H

/-- A Richardson sweep is contractive in physical energy even when ‖H‖ exceeds one.
Skewness removes the cross term. -/
theorem relaxation_bound (H : E →ₗ[ℝ] E) {κ γ S : ℝ} (hγ : 0 ≤ γ)
    (margin : (1-κ)^2+κ^2*S^2 ≤ γ^2) (skew : ∀ x, ⟪x,H x⟫ = 0)
    (size : ∀ x, ‖H x‖ ≤ S*‖x‖) (x : E) : ‖relaxation κ H x‖ ≤ γ*‖x‖ := by
  have hx := pow_le_pow_left₀ (norm_nonneg _) (size x) 2
  have hs := mul_le_mul_of_nonneg_left hx (sq_nonneg κ)
  have hm := mul_le_mul_of_nonneg_right margin (sq_nonneg ‖x‖)
  have he : ‖relaxation κ H x‖^2 = (1-κ)^2*‖x‖^2+κ^2*‖H x‖^2 := by
    change ‖(1-κ) • x + κ • H x‖^2 = _
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,skew]
    simp [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg x))).mp
  nlinarith only [he,hs,hm]

/-- A single choice of relaxation and margin works for every half-step norm ≤S. -/
theorem relaxation_parameters (S : ℝ) :
    let κ := 1/(1+S^2)
    let γ := Real.sqrt (1-κ)
    0 ≤ γ ∧ γ < 1 ∧ (1-κ)^2+κ^2*S^2 ≤ γ^2 := by
  let κ := 1/(1+S^2)
  have hd : 0 < 1+S^2 := by positivity
  have hk : 0 < κ := div_pos one_pos hd
  have hk' : κ ≤ 1 := (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg S])
  have hroot := Real.sq_sqrt (sub_nonneg.mpr hk')
  have he : (1-κ)^2+κ^2*S^2 = 1-κ := by dsimp [κ]; field_simp; ring
  exact ⟨Real.sqrt_nonneg _,by nlinarith [Real.sqrt_nonneg (1-κ)],he.le.trans hroot.ge⟩

/-- Degree-p polynomial approximation of U-I. It requires p applications of H.
No inverse or basis of the full spatial mass is assumed local by this definition. -/
noncomputable def cayleyPolynomial (κ : ℝ) (H : E →ₗ[ℝ] E) : ℕ → E →ₗ[ℝ] E
  | 0 => 0
  | p+1 => (2*κ) • H + (relaxation κ H).comp (cayleyPolynomial κ H p)

theorem cayley_polynomial_error (H U : E →ₗ[ℝ] E) {κ γ s : ℝ} (hγ : 0 ≤ γ)
    (hs : 0 ≤ s) (size : ∀ x, ‖H x‖ ≤ s*‖x‖) (law : CayleyLaw H U)
    (unit : ∀ x, ‖U x‖ ≤ ‖x‖) (rate : ∀ x, ‖relaxation κ H x‖ ≤ γ*‖x‖)
    (p : ℕ) (x : E) : ‖U x-x-cayleyPolynomial κ H p x‖ ≤ γ^p*(2*s*‖x‖) := by
  let v := U x-x
  have hH : H v = v - (2:ℝ) • H x := by
    change H (U x-x) = U x-x-2 • H x
    rw [map_sub,law x,map_add,two_smul]
    abel
  have hfix : v = (2*κ) • H x + relaxation κ H v := by
    change v = (2*κ) • H x + ((1-κ) • v + κ • H v)
    rw [hH]
    module
  change ‖v - cayleyPolynomial κ H p x‖ ≤ _
  induction p with
  | zero =>
    simp only [cayleyPolynomial, LinearMap.zero_apply,sub_zero,pow_zero,one_mul]
    change ‖U x-x‖ ≤ _
    rw [law]
    calc
      _ ≤ s*‖x+U x‖ := size _
      _ ≤ s*(‖x‖+‖x‖) := mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add_right (unit _) _)) hs
      _ = _ := by ring
  | succ p ih =>
    have he : v-cayleyPolynomial κ H (p+1) x = relaxation κ H (v-cayleyPolynomial κ H p x) := by
      change v-((2*κ) • H x + relaxation κ H (cayleyPolynomial κ H p x)) = _
      rw [map_sub]
      nth_rw 1 [hfix]
      abel
    rw [he]
    calc
      _ ≤ _ := rate _
      _ ≤ γ*(γ^p*(2*s*‖x‖)) := mul_le_mul_of_nonneg_left ih hγ
      _ = _ := by rw [pow_succ]; ring

theorem cayley_polynomial_layers (V : ℕ → Submodule ℝ E) (mono : Monotone V)
    (H : E →ₗ[ℝ] E) (κ : ℝ) (band : ∀ j x, x ∈ V j → H x ∈ V (j+1))
    (j p : ℕ) (x : E) (hx : x ∈ V j) : cayleyPolynomial κ H p x ∈ V (j+p) := by
  induction p with
  | zero => exact (V j).zero_mem
  | succ p ih =>
    change (2*κ) • H x + ((1-κ) • cayleyPolynomial κ H p x + κ • H (cayleyPolynomial κ H p x)) ∈ _
    exact (V _).add_mem ((V _).smul_mem _ (mono (show j+1 ≤ j+(p+1) by omega) (band j x hx)))
      ((V _).add_mem ((V _).smul_mem _ (mono (show j+p ≤ j+(p+1) by omega) ih))
        ((V _).smul_mem _ (band (j+p) _ ih)))


private theorem cayley_step_controls (H U : E →ₗ[ℝ] E) {s S κ γ : ℝ}
    (hγ : 0 ≤ γ) (hlt : γ < 1) (margin : (1-κ)^2+κ^2*S^2 ≤ γ^2)
    (size : ∀ x, ‖H x‖ ≤ s*‖x‖) (hs : 0 ≤ s) (hS : s ≤ S)
    (skew : ∀ x, ⟪x,H x⟫ = 0) (law : CayleyLaw H U) (p : ℕ) :
    (∀ x, ‖cayleyPolynomial κ H p x‖ ≤ 4*s*‖x‖) ∧
    (∀ x, ‖U x-(x+cayleyPolynomial κ H p x)‖ ≤ (2*γ^p*s)*‖x‖) := by
  have hu (x) := (cayley_isometry H U skew law x).le
  have hr (x) : ‖relaxation κ H x‖ ≤ γ*‖x‖ :=
    relaxation_bound H hγ margin skew
      (fun y => (size y).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg y))) x
  have he := cayley_polynomial_error H U hγ hs size law hu hr p
  constructor
  · intro x
    have hz := cayley_polynomial_error H U hγ hs size law hu hr 0 x
    simp only [cayleyPolynomial,LinearMap.zero_apply,sub_zero,pow_zero,one_mul] at hz
    have hgeom : γ^p ≤ 1 := pow_le_one₀ hγ hlt.le
    have hpos : 0 ≤ 2*s*‖x‖ := mul_nonneg (by linarith) (norm_nonneg x)
    have he' : ‖U x-x-cayleyPolynomial κ H p x‖ ≤ 2*s*‖x‖ :=
      (he x).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgeom hpos)
    have h := norm_le_norm_sub_add (cayleyPolynomial κ H p x) (U x-x)
    rw [norm_sub_rev (cayleyPolynomial κ H p x)] at h
    linarith
  · intro x
    rw [show U x-(x+cayleyPolynomial κ H p x) = U x-x-cayleyPolynomial κ H p x by abel]
    exact (he x).trans_eq (by ring)

/-- A bound for the complete noncommuting physical Cayley word. The exact inverse of one
midpoint event may be dense. Only its half-step generator must send layer j into j+1.
Each local polynomial is charged in proportion to its own half-step norm, so the error
budget is independent of the number of events. -/
theorem switched_cayley_layers {Event : Type*} (H U : Event → E →ₗ[ℝ] E)
    (s : Event → ℝ) {S κ γ B : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1)
    (margin : (1-κ)^2+κ^2*S^2 ≤ γ^2)
    (size : ∀ e x, ‖H e x‖ ≤ s e*‖x‖) (hs : ∀ e, 0 ≤ s e) (hS : ∀ e, s e ≤ S)
    (skew : ∀ e x, ⟪x,H e x⟫ = 0) (law : ∀ e, CayleyLaw (H e) (U e))
    (V : ℕ → Submodule ℝ E) (mono : Monotone V)
    (band : ∀ e j x, x ∈ V j → H e x ∈ V (j+1))
    (q : E) (seed : q ∈ V 0) (p k : ℕ) (word : List Event)
    (budget : (word.map s).sum ≤ B) :
    ∃ a ∈ V (k*p), ‖runWord U q word-a‖ ≤
      (2*γ^p*B*Real.exp (4*B) + Real.exp (8*B)/2^(k+1))*‖q‖ := by
  let D := fun e => cayleyPolynomial κ (H e) p
  let β := fun e => 4*s e
  let δ := fun e => (2*γ^p)*s e
  have hu (e x) := (cayley_isometry (H e) (U e) (skew e) (law e) x).le
  have controls (e) := cayley_step_controls (H e) (U e) hγ hlt margin
    (size e) (hs e) (hS e) (skew e) (law e) p
  have hβ (e x) : ‖D e x‖ ≤ β e*‖x‖ := (controls e).1 x
  have hd (e x) : ‖U e x-(x+D e x)‖ ≤ δ e*‖x‖ := (controls e).2 x
  have hβ₀ (e) : 0 ≤ β e := mul_nonneg (by norm_num) (hs e)
  have hδ₀ (e) : 0 ≤ δ e := mul_nonneg (by positivity) (hs e)
  have hsum : 0 ≤ (word.map s).sum := List.sum_nonneg fun t ht => by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
    exact hs _
  have hB := hsum.trans budget
  have ht : (word.map β).sum ≤ 4*B := (word.sum_map_mul_left s 4).le.trans
    (mul_le_mul_of_nonneg_left budget (by norm_num))
  have hd' : (word.map δ).sum ≤ 2*γ^p*B := (word.sum_map_mul_left s _).le.trans
    (mul_le_mul_of_nonneg_left budget (by positivity))
  have hp := product_perturbation U D β δ hβ₀ hδ₀ hu hβ hd q word
  have hp' := hp.trans (mul_le_mul hd'
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (norm_nonneg q))
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg q)) (by positivity))
  have ht' := ordered_tail D β hβ₀ hβ q word (k+1) ht
  refine ⟨_,truncated_mem_layers V mono q seed p D
    (fun e j x hx => cayley_polynomial_layers V mono (H e) κ (band e) j p x hx) word k,?_⟩
  calc
    _ ≤ ‖runWord U q word-actualRow D q word‖ +
        ‖actualRow D q word-truncatedRow D q word (k+1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hp' ht'
    _ = _ := by rw [show 2*(4*B)=8*B by ring]; ring

/-- A common polynomial depth exists at every positive row tolerance. -/
theorem exists_tolerant_depth {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) (B A : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ p : ℕ, (2*γ^p*B*Real.exp (4*B) + Real.exp (8*B)/2^(p+1))*A ≤ η := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hγ hlt
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hterm := ((h1.mul_const (2*B*Real.exp (4*B))).add
    (h2.mul_const (Real.exp (8*B)/2))).mul_const A
  simp only [zero_mul,zero_add] at hterm
  obtain ⟨p,hp⟩ := (hterm.eventually (gt_mem_nhds hη)).exists
  refine ⟨p,?_⟩
  change (γ^p*(2*B*Real.exp (4*B))+(1/2:ℝ)^p*(Real.exp (8*B)/2))*A < η at hp
  apply le_trans _ hp.le
  apply le_of_eq
  rw [div_pow,one_pow,pow_succ]
  ring

/-- If the generator expands a common seed collar by at most one layer, every admitted
midpoint suffix shares a positive-tolerance capture space. Its dimension is that of the
selected collar. A mesh-uniform rank result requires mesh-uniform growth of this collar. -/
theorem common_cayley_collar {Event : Type*} (H U : Event → E →ₗ[ℝ] E)
    (s : Event → ℝ) (S B : ℝ) (size : ∀ e x, ‖H e x‖ ≤ s e*‖x‖)
    (hs : ∀ e, 0 ≤ s e) (hS : ∀ e, s e ≤ S)
    (skew : ∀ e x, ⟪x,H e x⟫ = 0) (law : ∀ e, CayleyLaw (H e) (U e))
    (V : ℕ → Submodule ℝ E) (mono : Monotone V)
    (band : ∀ e j x, x ∈ V j → H e x ∈ V (j+1))
    (q : E) (seed : q ∈ V 0) {η : ℝ} (hη : 0 < η) :
    ∃ depth : ℕ, ∀ word : List Event, (word.map s).sum ≤ B →
      ∃ a ∈ V depth, ‖runWord U q word-a‖ ≤ η := by
  obtain ⟨hγ,hlt,margin⟩ := relaxation_parameters S
  obtain ⟨p,hp⟩ := exists_tolerant_depth hγ hlt B ‖q‖ hη
  refine ⟨p*p,fun word hb => ?_⟩
  obtain ⟨a,ha,he⟩ := switched_cayley_layers H U s hγ hlt margin size hs hS skew law
    V mono band q seed p p word hb
  exact ⟨a,ha,he.trans hp⟩


/-- A mixed grammar with actual remeshes interspersed anywhere among physical midpoint
events. A remesh may be noninvertible. Only its comparison transfer must keep every
seed layer. Deviation costs accumulate in Δ. An unbounded count of exact layer-preserving
remeshes has zero defect charge. Geometry-changing phases require energy-isometric
identifications with this common carrier, or a separate phasewise certificate. -/
theorem remesh_cayley_certificate {Mesh Step : Type*} (H U : Step → E →ₗ[ℝ] E)
    (A R : Mesh → E →ₗ[ℝ] E) (s : Step → ℝ) (δ : Mesh → ℝ) {S κ γ B Δ : ℝ}
    (hγ : 0 ≤ γ) (hlt : γ < 1) (margin : (1-κ)^2+κ^2*S^2 ≤ γ^2)
    (size : ∀ e x, ‖H e x‖ ≤ s e*‖x‖) (hs : ∀ e, 0 ≤ s e) (hS : ∀ e, s e ≤ S)
    (skew : ∀ e x, ⟪x,H e x⟫ = 0) (law : ∀ e, CayleyLaw (H e) (U e))
    (hm : ∀ m x, ‖A m x‖ ≤ ‖x‖) (hr : ∀ m x, ‖R m x‖ ≤ ‖x‖) (hδ : ∀ m, 0 ≤ δ m)
    (remesh : ∀ m x, ‖A m x-R m x‖ ≤ δ m*‖x‖)
    (V : ℕ → Submodule ℝ E) (mono : Monotone V) (q : E) (seed : q ∈ V 0)
    (keep : ∀ m j x, x ∈ V j → R m x ∈ V j)
    (band : ∀ e j x, x ∈ V j → H e x ∈ V (j+1)) (p k : ℕ) (word : List (Mesh ⊕ Step))
    (time : (word.map (Sum.elim (fun _ => 0) s)).sum ≤ B)
    (loss : (word.map (Sum.elim δ (fun _ => 0))).sum ≤ Δ) :
    ∃ a ∈ V (k*p), ‖runWord (Sum.elim A U) q word-a‖ ≤
      Real.exp (8*B)*((1/2:ℝ)^(k+1)+(Δ+2*γ^p*B))*‖q‖ := by
  let base : Mesh ⊕ Step → E →ₗ[ℝ] E := Sum.elim R (fun _ => LinearMap.id)
  let incr : Mesh ⊕ Step → E →ₗ[ℝ] E := Sum.elim (fun _ => 0) (fun e => cayleyPolynomial κ (H e) p)
  let dt : Mesh ⊕ Step → ℝ := Sum.elim (fun _ => 0) s
  let dr : Mesh ⊕ Step → ℝ := Sum.elim δ (fun _ => 0)
  let L := fun i => 4*dt i
  let err := fun i => dr i+2*γ^p*dt i
  have hdt (i) : 0 ≤ dt i := by rcases i with m|e; exact le_rfl; exact hs e
  have hdr (i) : 0 ≤ dr i := by rcases i with m|e; exact hδ m; exact le_rfl
  have ctrl (e) := cayley_step_controls (H e) (U e) hγ hlt margin (size e) (hs e) (hS e)
    (skew e) (law e) p
  have hsize (i) (x) : ‖incr i x‖ ≤ L i*‖x‖ := by
    rcases i with m|e
    · simp [incr,L,dt]
    · exact (ctrl e).1 x
  have hlocal (i) x : ‖(Sum.elim A U i) x-(base i x+incr i x)‖ ≤ err i*‖x‖ := by
    rcases i with m|e
    · simpa [base,incr,err,dt,dr] using remesh m x
    · simpa [base,incr,err,dt,dr] using (ctrl e).2 x
  have hkeep (i j x) (hx : x ∈ V j) : base i x ∈ V j := by
    rcases i with m|e
    · exact keep m j x hx
    · exact hx
  have hband (i j x) (hx : x ∈ V j) : incr i x ∈ V (j+p) := by
    rcases i with m|e
    · exact (V _).zero_mem
    · exact cayley_polynomial_layers V mono (H e) κ (band e) j p x hx
  have htime : (word.map L).sum ≤ 4*B := (word.sum_map_mul_left dt _).le.trans
    (mul_le_mul_of_nonneg_left time (by norm_num))
  have hcost : (word.map err).sum ≤ Δ+2*γ^p*B := by
    change (word.map fun i => dr i+(2*γ^p)*dt i).sum ≤ _
    rw [List.sum_map_add,List.sum_map_mul_left]
    exact add_le_add loss (mul_le_mul_of_nonneg_left time (by positivity))
  have certificate := mixed_layer_certificate (Sum.elim A U) base incr L err
    (fun i => mul_nonneg (by norm_num) (hdt i))
    (fun i => add_nonneg (hdr i) (mul_nonneg (by positivity) (hdt i)))
    (fun i x => by rcases i with m|e; exact hm m x; exact (cayley_isometry _ _ (skew e) (law e) x).le)
    (fun i x => by rcases i with m|e; exact hr m x; exact le_rfl)
    hsize hlocal V mono q seed p k hkeep hband word htime hcost
  simpa only [show 2*(4*B)=8*B by ring] using certificate

/-- A bounded global generator alphabet supplies an explicit collar-growth function.
This version constrains the half-step generators, while the read uses actual midpoint
maps, including their inverses. The admissible radius and budget need no lower step size. -/
theorem finite_generator_cayley_width {Event : Type*} {r : ℕ}
    (G : Fin r → E →ₗ[ℝ] E) (H U : Event → E →ₗ[ℝ] E) (c : Event → Fin r → ℝ)
    (bind : ∀ e x, H e x = ∑ i,c e i • G i x) (s : Event → ℝ) (S B : ℝ)
    (size : ∀ e x, ‖H e x‖ ≤ s e*‖x‖) (hs : ∀ e, 0 ≤ s e) (hS : ∀ e, s e ≤ S)
    (skew : ∀ e x, ⟪x,H e x⟫ = 0) (law : ∀ e, CayleyLaw (H e) (U e))
    (q : E) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, Module.finrank ℝ (wordSpace G q k) ≤ ∑ i ∈ Finset.range (k+1), r^i ∧
      ∀ w : List Event, (w.map s).sum ≤ B → ∃ a ∈ wordSpace G q k, ‖runWord U q w-a‖ ≤ η := by
  have band (e j x) (hx : x ∈ wordSpace G q j) : H e x ∈ wordSpace G q (j+1) := by
    rw [bind]
    exact (wordSpace G q (j+1)).sum_mem fun i _ =>
      (wordSpace G q (j+1)).smul_mem _ (generator_mem G q j i hx)
  obtain ⟨k,hk⟩ := common_cayley_collar H U s S B size hs hS skew law _ (wordSpace_mono G q)
    band q (seed_mem G q 0) hη
  exact ⟨k,wordSpace_dimension G q k,hk⟩


/-- The certificate parameters can be selected before looking at the mesh, operators,
number of remeshes, or observed word. B bounds total half-step variation and β bounds
the energy norm of the seed. -/
theorem uniform_mixed_depth (S B β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (κ γ : ℝ) (p : ℕ), 0 ≤ γ ∧ γ < 1 ∧ (1-κ)^2+κ^2*S^2 ≤ γ^2 ∧
      Real.exp (8*B)*((1/2:ℝ)^(p+1)+2*γ^p*B)*β ≤ η := by
  let κ := 1/(1+S^2)
  let γ := Real.sqrt (1-κ)
  obtain ⟨hγ,hlt,margin⟩ := relaxation_parameters S
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hγ hlt
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have ht := ((h2.mul_const (Real.exp (8*B)*β/2)).add
    (h1.mul_const (Real.exp (8*B)*β*(2*B))))
  simp only [zero_mul,zero_add] at ht
  obtain ⟨p,hp⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  refine ⟨κ,γ,p,hγ,hlt,margin,?_⟩
  change (1/2:ℝ)^p*(Real.exp (8*B)*β/2)+γ^p*(Real.exp (8*B)*β*(2*B)) < η at hp
  calc
    _ = _ := by rw [pow_succ]; ring
    _ ≤ _ := hp.le

/-- A fixed collar filtration gives one signed snapshot for all mixed words whose
sum of half-step norm bounds fits the budget. The collar's dimension growth
determines whether this scalar count is uniformly bounded across different meshes. The
finite words and real coefficients in this statement do not imply a finite-bit or
bounded-online-update implementation. -/
theorem exact_remesh_signed_capture {Mesh Step : Type*} (H U : Step → E →ₗ[ℝ] E)
    (A : Mesh → E →ₗ[ℝ] E) (s : Step → ℝ) (S B β : ℝ) (hB : 0 ≤ B)
    (size : ∀ e x, ‖H e x‖ ≤ s e*‖x‖) (hs : ∀ e, 0 ≤ s e) (hS : ∀ e, s e ≤ S)
    (skew : ∀ e x, ⟪x,H e x⟫ = 0) (law : ∀ e, CayleyLaw (H e) (U e))
    (unit : ∀ m x, ‖A m x‖ ≤ ‖x‖)
    (V : ℕ → Submodule ℝ E) [∀ j, FiniteDimensional ℝ (V j)] (mono : Monotone V)
    (keep : ∀ m j x, x ∈ V j → A m x ∈ V j)
    (band : ∀ e j x, x ∈ V j → H e x ∈ V (j+1)) (q : E) (seed : q ∈ V 0)
    (seedSize : ‖q‖ ≤ β) {η : ℝ} (hη : 0 < η) :
    let Words := {w : List (Mesh ⊕ Step) // (w.map (Sum.elim (fun _ => 0) s)).sum ≤ B}
    ∃ d : ℕ, ∃ b : Fin (Module.finrank ℝ (V d)) → E,
      ∃ c : Words → Fin (Module.finrank ℝ (V d)) → ℝ,
      ∀ ρ x, ‖x‖ ≤ ρ → ∀ w : Words,
        |⟪runWord (Sum.elim A U) q w.val,x⟫-∑ i,c w i*⟪b i,x⟫| ≤ η*ρ := by
  obtain ⟨κ,γ,p,hγ,hlt,margin,htol⟩ := uniform_mixed_depth S B β hη
  let Words := {w : List (Mesh ⊕ Step) // (w.map (Sum.elim (fun _ => 0) s)).sum ≤ B}
  refine ⟨p*p,subspace_receipt (V (p*p)) (fun w : Words => runWord (Sum.elim A U) q w.val) ?_⟩
  intro w
  have hz : (w.val.map (Sum.elim (fun _ : Mesh => (0:ℝ)) (fun _ : Step => 0))).sum ≤ 0 := by
    have h : Sum.elim (fun _ : Mesh => (0:ℝ)) (fun _ : Step => 0) = fun _ => (0:ℝ) := by
      funext x; cases x <;> rfl
    simp [h]
  obtain ⟨a,ha,he⟩ := remesh_cayley_certificate H U A A s (fun _ => 0) hγ hlt margin
    size hs hS skew law unit unit (fun _ => le_rfl) (fun _ _ => by simp) V mono q seed
    keep band p p w.val w.property hz
  refine ⟨⟨a,ha⟩,?_⟩
  have hcoeff : 0 ≤ Real.exp (8*B)*((1/2:ℝ)^(p+1)+2*γ^p*B) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (by positivity))
  exact (by simpa only [zero_add] using he : ‖runWord (Sum.elim A U) q w.val-a‖ ≤
    Real.exp (8*B)*((1/2:ℝ)^(p+1)+2*γ^p*B)*‖q‖).trans
      ((mul_le_mul_of_nonneg_left seedSize hcoeff).trans htol)

end Cayley


namespace Selector

/-- One exposed unit capacitor and n parked unit inductive modes. The admitted
lossless interconnection selects one mode and its fanout grows with n. -/
abbrev Hidden (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev State (n : ℕ) := ℝ × Hidden n

noncomputable def axis {n : ℕ} (j : Fin n) : Hidden n := EuclideanSpace.single j 1

@[simp] theorem axis_apply {n : ℕ} (j k : Fin n) :
    axis j k = if k=j then 1 else 0 := by simp [axis,PiLp.single_apply]

@[simp] theorem axis_inner {n : ℕ} (j : Fin n) (x : Hidden n) :
    ⟪axis j,x⟫ = x j := by simp [axis,EuclideanSpace.inner_single_left]

@[simp] theorem inner_axis {n : ℕ} (j : Fin n) (x : Hidden n) :
    ⟪x,axis j⟫ = x j := by rw [real_inner_comm,axis_inner]

@[simp] theorem axis_norm {n : ℕ} (j : Fin n) : ‖axis j‖ = 1 := by simp [axis]

/-- The physical stored energy in joules is half this squared norm for unit elements. -/
noncomputable def energy {n : ℕ} (x : State n) := x.1^2+‖x.2‖^2

noncomputable def pairing {n : ℕ} (x y : State n) := x.1*y.1 + ⟪x.2,y.2⟫

/-- The selected lossless LC law is q'=uⱼ, uⱼ'=-q; all other currents are parked. -/
noncomputable def generator {n : ℕ} (j : Fin n) (x : State n) : State n :=
  (x.2 j,-x.1 • axis j)

/-- A single midpoint step of duration 2. This is the exact Cayley quarter-turn. -/
noncomputable def quarter {n : ℕ} (j : Fin n) (x : State n) : State n :=
  (x.2 j,x.2-(x.2 j+x.1) • axis j)

theorem midpoint_duration_two {n : ℕ} (j : Fin n) (x : State n) :
    quarter j x - x = generator j (x+quarter j x) := by
  apply Prod.ext
  · simp [quarter,generator,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · change x.2-(x.2 j+x.1) • axis j-x.2 = -(x.1+x.2 j) • axis j
    rw [neg_smul,add_comm x.1]
    abel

theorem generator_skew {n : ℕ} (j : Fin n) (x y : State n) :
    pairing (generator j x) y = -pairing x (generator j y) := by
  simp [pairing,generator, real_inner_smul_left, real_inner_smul_right]
  ring

theorem generator_energy_bound {n : ℕ} (j : Fin n) (x : State n) :
    energy (generator j x) ≤ energy x := by
  have hv : |x.2 j| ≤ ‖x.2‖ := by simpa using abs_real_inner_le_norm (axis j) x.2
  have hs := pow_le_pow_left₀ (abs_nonneg _) hv 2
  simp only [sq_abs] at hs
  simp [energy,generator,norm_smul,Real.norm_eq_abs,sq_abs]
  linarith

theorem quarter_energy {n : ℕ} (j : Fin n) (x : State n) :
    energy (quarter j x) = energy x := by
  simp [energy,quarter,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,sq_abs]
  ring

theorem noncommuting {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    quarter i (quarter j (0,axis i)) ≠ quarter j (quarter i (0,axis i)) := by
  intro eq
  have e := congrArg Prod.fst eq
  simp [quarter,Ne.symm h] at e

/-- Applying the same transfer on oriented edges and to both endpoint fibers commutes
with this nonzero incidence operator. This cochain control lives on disconnected
edges. Realization by local planar Whitney transfers is open. -/
theorem incidence_commutes {n : ℕ} (j : Fin n) (head tail : State n) :
    quarter j head-quarter j tail = quarter j (head-tail) := by
  apply Prod.ext
  · rfl
  · change (head.2-(head.2 j+head.1) • axis j) - (tail.2-(tail.2 j+tail.1) • axis j) =
      (head.2-tail.2)-((head.2 j-tail.2 j)+(head.1-tail.1)) • axis j
    rw [show (head.2 j-tail.2 j)+(head.1-tail.1) = (head.2 j+head.1)-(tail.2 j+tail.1) by ring,
      sub_smul]
    abel

/-- A fixed preparation order fills one initially empty mode per step. At each cut
the exposed capacitor returns to zero. The future selection label is still free. -/
noncomputable def prepared {n : ℕ} (v : Hidden n) (k : ℕ) : Hidden n :=
  WithLp.toLp 2 (fun i => if i.val<k then v i else 0)

theorem preparation {n : ℕ} (v : Hidden n) :
    prepared v 0 = 0 ∧ prepared v n = v ∧ ∀ i : Fin n,
      quarter i (-v i,prepared v i.val) = (0,prepared v (i.val+1)) := by
  refine ⟨?_,?_,?_⟩
  · ext j; simp [prepared]
  · ext j; simp [prepared]
  · intro i
    apply Prod.ext
    · simp [quarter,prepared]
    · ext j
      by_cases hj : j=i
      · subst j; simp [quarter,prepared,PiLp.smul_apply]
      · have hlt : j ≤ i ↔ j < i := ⟨fun h => lt_of_le_of_ne h hj,le_of_lt⟩
        simp [quarter,prepared,PiLp.smul_apply,hj,hlt]


/-- A second explicitly declared preparation uses n unit-inductor drive channels in
parallel for one unit of time: i'(t)=v, capacitor voltage identically zero. Its total
squared drive norm is ‖v‖². Thus the *entire* preparation and selectable midpoint read
fit in time 3 with bounded drive gain. The preparation port count grows with n. -/
theorem parallel_preparation {n : ℕ} (v : Hidden n) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => s • v) v t) ∧
    ((0:ℝ) • v = 0 ∧ (1:ℝ) • v = v) ∧
    ∀ t : ℝ, energy (0,t • v) = t^2*‖v‖^2 := by
  refine ⟨fun t => ?_,⟨zero_smul _ _,one_smul _ _⟩,fun t => ?_⟩
  · simpa using (hasDerivAt_id' t).smul_const v
  · simp [energy,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

/-- The spatially fixed exposed row pulls back to different orthogonal hidden rows on
different selectable suffixes. Each axis is a unit-energy row. -/
theorem pullback_at_fixed_port {n : ℕ} (j : Fin n) (x : State n) :
    pairing (1,0) (quarter j x) = pairing (0,axis j) x ∧
      energy (generator j (1,0)) = 1 ∧ energy ((0,axis j)-(1,0) : State n) = 2 := by
  norm_num [pairing,energy,quarter,generator]

private theorem projection_rank_lower {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : Hidden n →ₗ[ℝ] F) (ε : ℝ) (residual : ∀ j, ‖A.ker.starProjection (axis j)‖ ≤ ε) :
    (n:ℝ)*(1-ε^2) ≤ Module.finrank ℝ (LinearMap.range A) := by
  let K := A.kerᗮ
  let Q := stdOrthonormalBasis ℝ K
  let d := K.subtypeₗᵢ ∘ Q
  have hd : Orthonormal ℝ d := K.subtypeₗᵢ.orthonormal_comp_iff.mpr Q.orthonormal
  let p (j : Fin n) := K.orthogonalProjectionOnto (axis j)
  have hrepr (j : Fin n) : ∑ k, Q.repr (p j) k • d k = (p j : Hidden n) := by
    simpa [d] using congrArg K.subtype (Q.sum_repr (p j))
  have error (j : Fin n) : ‖axis j-∑ k, Q.repr (p j) k • d k‖ ≤ ε := by
    rw [hrepr]
    simpa [p,K,Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val] using residual j
  have width := FutureWorkWidth.orthonormal_width axis EuclideanSpace.orthonormal_single
    d hd (fun j k => Q.repr (p j) k) _ error
  have hrank : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.range A) := by
    have h₁ := A.ker.finrank_add_finrank_orthogonal
    have h₂ := A.finrank_range_add_finrank_ker
    dsimp [K]
    omega
  exact_mod_cast width.trans_eq (by exact_mod_cast hrank)


/-- Unit-ball minimax lower bound with a fixed exposed scalar, linear receipts of
arbitrary rank and arbitrary nonlinear decoders. Time, generator norm and seed norm
are uniformly bounded. More selector settings introduce independent directions. -/
theorem receipt_rank_lower {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : Hidden n →ₗ[ℝ] F) (decode : Fin n → F → ℝ) (ε : ℝ)
    (accuracy : ∀ j (x : Hidden n), ‖x‖ ≤ 1 →
      |(quarter j (0,x)).1 - decode j (A x)| ≤ ε) :
    (n:ℝ)*(1-ε^2) ≤ Module.finrank ℝ (LinearMap.range A) := by
  apply projection_rank_lower A ε
  intro j
  exact FutureWorkWidth.kernel_projection_le A (axis j) (decode j) (ε:=ε)
    (fun x hx => by simpa [quarter] using accuracy j x hx)

/-- Even declaring the exact physical energy public cannot distinguish antipodes
on one kernel line. The decoder here is its restriction to the fixed unit sphere. -/
theorem fixed_energy_receipt_rank_lower {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : Hidden n →ₗ[ℝ] F) (decode : Fin n → F → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (accuracy : ∀ j (x : Hidden n), ‖x‖ = 1 →
      |(quarter j (0,x)).1-decode j (A x)| ≤ ε) :
    (n:ℝ)*(1-ε^2) ≤ Module.finrank ℝ (LinearMap.range A) := by
  apply projection_rank_lower A ε
  intro j
  let t := axis j
  let p := A.ker.starProjection t
  change ‖p‖ ≤ ε
  by_cases hzero : p=0
  · simpa [hzero] using hε
  let u := NormedSpace.normalize p
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hzero
  have hp : A p=0 := A.ker.starProjection_apply_mem t
  have hau : A u=0 := by simp [u,NormedSpace.normalize,hp]
  have hin : ⟪t,p⟫ = ‖p‖^2 := by
    have h := Submodule.starProjection_inner_eq_zero t p (K:=A.ker) (A.ker.starProjection_apply_mem t)
    change ⟪t-p,p⟫ = 0 at h
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
    linarith
  have hj : u j = ‖p‖ := by
    change NormedSpace.normalize p j = _
    rw [← axis_inner]
    change ⟪t,‖p‖⁻¹ • p⟫ = _
    rw [real_inner_smul_right,hin]
    field_simp [norm_ne_zero_iff.mpr hzero]
  have hplus := accuracy j u hu
  have hminus := accuracy j (-u) (by simp [hu])
  change |u j-decode j (A u)| ≤ ε at hplus
  change |(-u) j-decode j (A (-u))| ≤ ε at hminus
  rw [hau,hj] at hplus
  simp only [PiLp.neg_apply,map_neg,hau,neg_zero,hj] at hminus
  linarith [(abs_le.mp hplus).2,(abs_le.mp hminus).1]

/-- Exact reads on the full unit sphere force full hidden rank, even with a nonlinear
decoder. Recording the hidden currents themselves attains this count. -/
theorem exact_selector_rank {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : Hidden n →ₗ[ℝ] F) (decode : Fin n → F → ℝ)
    (recover : ∀ j (x : Hidden n), ‖x‖ = 1 → (quarter j (0,x)).1 = decode j (A x)) :
    Module.finrank ℝ (LinearMap.range A) = n := by
  have h := fixed_energy_receipt_rank_lower A decode (ε:=0) le_rfl
    (fun j x hx => by rw [recover j x hx]; simp)
  have hlo : n ≤ Module.finrank ℝ (LinearMap.range A) := by simpa using h
  exact Nat.le_antisymm (by simpa [Hidden] using A.finrank_range_le) hlo

theorem twelve_directions {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : Hidden 16 →ₗ[ℝ] F) (decode : Fin 16 → F → ℝ)
    (accuracy : ∀ j (x : Hidden 16), ‖x‖ ≤ 1 →
      |(quarter j (0,x)).1 - decode j (A x)| ≤ 1/2) :
    12 ≤ Module.finrank ℝ (LinearMap.range A) := by
  have h := receipt_rank_lower A decode (1/2) accuracy
  norm_num at h
  exact_mod_cast h

end Selector

end Max.SignedReadoutTransport
