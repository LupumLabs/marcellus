import Mhd.Kyp.Hall.Locality.SampledGrid

/-!
# Realizing arbitrary sampled residuals

The degree-d Chebyshev stencils span all degree-d polynomials after
subtracting the constant identity block. The construction preserves the
two-site cost per degree even for a polynomial fitted only on the grid.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle Matrix Real Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments Stencil

variable {m d : ℕ} [NeZero (2*m)] {w : Waves m}

private def Realizes (w : Waves m) (d : ℕ) (p : ℝ → ℝ) : Prop :=
  ∃ (B : Storage m) (z : ℝ → ℝ), Radius (2*d) B ∧
    (∀ s, s^2*z s = p 1 - p (1-2*s^2)) ∧
    ∀ x i, w.mode (B *ᵥ x) i = block (w.s i) (z (w.s i)) *ᵥ w.mode x i

private theorem basis (w : Waves m) {n : ℕ} (h : n ≤ d) :
    Realizes w d (fun t => cheb t n) := by
  refine ⟨matrix m 1 1 n,fun s => 1 * symbol 1 s n,
    fun i j hij => radius _ _ _ i j (by omega),?_,action w _ _ _⟩
  intro s
  simpa only [one_mul,one_add_one_eq_two] using symbol_spec 1 s n

private theorem combine_block (s a b p q : ℝ) (v : Fin 4 → ℝ) :
    a • (block s p *ᵥ v) + b • (block s q *ᵥ v) +
      (1-a-b) • (block s 0 *ᵥ v) = block s (a*p+b*q) *ᵥ v := by
  funext k
  fin_cases k <;> simp [Stencil.block,mulVec,dotProduct,Fin.sum_univ_four,Matrix.cons_val] <;> ring

private theorem Realizes.combine {p q : ℝ → ℝ}
    (hp : Realizes w d p) (hq : Realizes w d q) (a b : ℝ) :
    Realizes w d (fun t => a*p t + b*q t) := by
  obtain ⟨B,z,hB,hz,ha⟩ := hp
  obtain ⟨D,u,hD,hu,hb⟩ := hq
  let I := matrix m 1 0 0
  refine ⟨a • B + b • D + (1-a-b) • I,fun s => a*z s+b*u s,?_,?_,?_⟩
  · intro i j hij
    have hi : I i j = 0 := radius _ _ _ _ _ (by omega)
    simp [hB i j hij,hD i j hij,hi]
  · intro s
    linear_combination a*hz s + b*hu s
  intro x i
  have hc : w.mode (I *ᵥ x) i = block (w.s i) 0 *ᵥ w.mode x i := by
    simpa only [I,zero_mul] using action w 1 0 0 x i
  have add (x y : State m) : w.mode (x+y) i = w.mode x i + w.mode y i :=
    congrFun (map_add w.analyze x y) i
  have smul (x : State m) (a : ℝ) : w.mode (a • x) i = a • w.mode x i :=
    congrFun (map_smul w.analyze a x) i
  simp only [add_mulVec,smul_mulVec,add,smul,ha,hb,hc,combine_block]

private theorem expansion (w : Waves m) (n k : ℕ) (h : n+k ≤ d) :
    Realizes w d (fun t => t^n*cheb t k) := by
  induction n generalizing k with
  | zero => simpa using basis w (show k ≤ d by omega)
  | succ n ih =>
    cases k with
    | zero =>
      convert ih 1 (by omega) using 1
      funext x
      simp [cheb,pow_succ]
    | succ k =>
      convert (ih (k+2) (by omega)).combine (ih k (by omega)) (1/2) (1/2) using 1
      funext x
      unfold cheb
      push_cast
      rw [Polynomial.Chebyshev.T_add_two]
      simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_ofNat,pow_succ]
      ring

private theorem polynomial (w : Waves m) (a : Coeff d) :
    Realizes w d (value a) := by
  suffices ∀ s : Finset (Fin (d+1)),
      Realizes w d (fun t => ∑ k ∈ s, a k * t^k.val) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h := basis w (show 0 ≤ d by omega)
    simpa using h.combine h 0 0
  | @insert i s h ih =>
    have hpow : Realizes w d (fun t => t^i.val) := by
      simpa [cheb] using expansion w i.val 0 (show i.val+0 ≤ d by omega)
    simpa [Finset.sum_insert h] using hpow.combine ih (a i) 1


/-- The sampled error alone gives a strict physical witness and an explicit
rate bound. No control at intermediate, unsampled frequencies is needed. -/
theorem strict_of_primal (hm : 3 ≤ m) {a : Coeff d} {η l : ℝ}
    (hp : Primal (node m) a η) (he : η < 1/6) (hl : 0 < l)
    (ht : 5/2 ≤ (1-6*η)/5*(l*sin (π/m)^2)^2) :
    ∃ B : Storage m, Radius (2*d) B ∧ Admissible B ∧ Strict 0 l B := by
  obtain ⟨w⟩ := waves_nonempty m
  have h := polynomial w a
  obtain ⟨B,z,hb,hz,hact⟩ := h.combine h (3/5/l) 0
  refine ⟨B,hb,w.of_action hm hact ?_⟩
  intro i hi
  have hs := (w.nonneg i).lt_of_ne hi.symm
  obtain ⟨lo,up⟩ := w.range hm i hi
  obtain ⟨j,hj⟩ := grid w hm i hi
  have heq := hz (w.s i)
  simp only [hj,hp.1,zero_mul,add_zero] at heq
  have aux : 2*(w.s i)^2*(l*z (w.s i)) = 6/5*(1-value a (node m j)) := by
    field_simp at heq
    linarith only [heq]
  obtain ⟨u,v⟩ := abs_le.mp (hp.2 j)
  have hr : 0 < sin (π/m) := sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self pi_pos (by exact_mod_cast show 1 < m by omega))
  rw [← mul_div_cancel_left₀ (z (w.s i)) hl.ne']
  refine trial hs up hl (show 0 < (1-6*η)/5 by linarith only [he])
    (by linarith only [aux,v]) (by linarith only [aux,u]) (ht.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le lo 2) hl.le) 2)
    (by linarith only [he])

/-- Any strict sampled polynomial works at some finite positive rate. -/
theorem strict_of_samples (hm : 3 ≤ m) {a : Coeff d} (ha : value a 1 = 1)
    (hs : ∀ i, |value a (node m i)| < 1/6) :
    ∃ (l : ℝ) (B : Storage m), 0 < l ∧ Radius (2*d) B ∧ Admissible B ∧ Strict 0 l B := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => |value a (node m i)|) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let δ := (1-6*|value a (node m j)|)/5
  have hd : 0 < δ := by unfold δ; linarith only [hs j]
  have hr : 0 < sin (π/m) := sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self pi_pos (by exact_mod_cast show 1 < m by omega))
  let l := √(5/2/δ)/sin (π/m)^2
  have hl : 0 < l := by unfold l; positivity
  have ht : 5/2 ≤ δ*(l*sin (π/m)^2)^2 := by
    unfold l
    rw [div_mul_cancel₀ _ (by positivity),sq_sqrt (by positivity),mul_div_cancel₀ _ hd.ne']
  obtain ⟨B,hB⟩ := strict_of_primal hm ⟨ha,fun i => hj i (Finset.mem_univ _)⟩ (hs j) hl ht
  exact ⟨l,B,hl,hB⟩

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
