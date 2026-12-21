import Navier.Analysis.ShearColumnReachable

/-!
# Transfer from exterior inputs to an active output

For an output j and input l let k = j-l. Incompressibility lets us
replace l in the multiplier by any affine combination of j and l. The
choice depends on which input was omitted. With radii K > L the cost
is proportional to 1 / (K² - L²). All cutoffs below are squared radii.
-/

namespace Navier.Shear.Nonlinear.Column.Reachable

open Pair Galerkin Real Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def diss (v : Velocity) (k : Index) : ℝ :=
  freq k * (‖v.y k‖^2 + ‖v.z k‖^2)

theorem diss_nonneg (v : Velocity) (k : Index) : 0 ≤ diss v k :=
  mul_nonneg (freq_nonneg _) (by positivity)

theorem Moments.dissipation {v : Velocity} {E W Z : ℝ} (h : Moments v E W Z) :
    HasSum (diss v) (2 * W) := by
  refine (h.gradient.mul_left 2).congr_fun (fun k => ?_)
  by_cases hk : k = 0
  · simp [hk,diss,freq]
  simp only [mass, if_neg hk,diss]
  ring

private theorem dot_bound (x y : ℝ) (a b : ℂ) :
    ‖(x:ℂ)*a + (y:ℂ)*b‖^2 ≤ (x^2+y^2)*(‖a‖^2+‖b‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have h := sq_nonneg (|x| * ‖b‖ - |y| * ‖a‖)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at h
  rw [add_sq,mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [h]

private def length (j l : Index) (a b : ℝ) :=
  (a*j.1 + b*l.1)^2 + (a*j.2 + b*l.2)^2

private theorem affine (v : Velocity) (j l : Index) (a b : ℝ) :
    (a+b)^2 * ‖v.edge j l‖^2 ≤ length j l a b * (‖v.y (j-l)‖^2 + ‖v.z (j-l)‖^2) := by
  have eq : ((a+b:ℝ):ℂ) * v.edge j l =
      Complex.I * (((a*j.1+b*l.1:ℝ):ℂ) * v.y (j-l) +
        ((a*j.2+b*l.2:ℝ):ℂ) * v.z (j-l)) := by
    rw [Complex.ofReal_add,add_mul,v.on_output j l]
    have g := v.on_output j l
    unfold Velocity.edge at g
    push_cast
    linear_combination -(b:ℂ)*g
  have m := dot_bound (a*j.1+b*l.1) (a*j.2+b*l.2) (v.y (j-l)) (v.z (j-l))
  rw [← one_mul ‖_ + _‖, ← Complex.norm_I, ← norm_mul, ← eq, norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at m
  exact m

variable {K L : ℝ} {j l : Index}

/-- Only one input needs to exceed the cutoff. For the advected input
the squared length of the trial multiplier is an exact product. For the
advecting input there is an additional nonnegative dot-product deficit. -/
theorem exterior_edge (v : Velocity) (low : freq j ≤ L) (gap : L < K)
    (omitPair : K ≤ freq (j-l) ∨ K ≤ freq l) :
    (K-L)^2 * ‖v.edge j l‖^2 ≤ freq j * diss v (j-l) * freq l := by
  suffices ∃ a b, K-L ≤ a+b ∧ length j l a b ≤ freq j * freq (j-l) * freq l by
    obtain ⟨a,b,hs,hl⟩ := this
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr gap.le) hs 2)
      (sq_nonneg _)).trans ((affine v j l a b).trans ?_)
    unfold diss
    exact (mul_le_mul_of_nonneg_right hl
      (show 0 ≤ ‖v.y (j-l)‖^2 + ‖v.z (j-l)‖^2 by positivity)).trans_eq (by ring)
  rcases omitPair with hk | hl
  · let d := (j.1:ℝ)*l.1 + (j.2:ℝ)*l.2
    refine ⟨freq l - d, freq j - d, ?_, ?_⟩
    · have eq : freq l - d + (freq j - d) = freq (j-l) := by
        simp only [d,freq,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
        ring
      rw [eq]
      linarith only [hk,(freq_nonneg j).trans low]
    have eq : length j l (freq l-d) (freq j-d) + freq (j-l) * d^2 =
        freq j * freq (j-l) * freq l := by
      simp only [length,d,freq,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
      ring
    linarith only [eq,mul_nonneg (freq_nonneg (j-l)) (sq_nonneg d)]
  refine ⟨freq l,-freq j,by linarith only [hl,low],le_of_eq ?_⟩
  simp only [length,freq,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  ring

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def heat (u : Index → H) (l : Index) := freq l * ‖u l‖^2

omit [NormedSpace ℂ H] in
theorem heat_nonneg (u : Index → H) (l : Index) : 0 ≤ heat u l :=
  mul_nonneg (freq_nonneg _) (sq_nonneg _)

/-- K is the first omitted squared frequency. Either input can be
outside the evaluation disk. Each ordered pair is charged once. -/
def omitted (K : ℝ) (v : Velocity) (u : Index → H) (j l : Index) :=
  if K ≤ freq (j-l) ∨ K ≤ freq l then v.edge j l • u l else 0

private theorem term (v : Velocity) (u : Index → H) (low : freq j ≤ L)
    (gap : L < K) (l : Index) :
    (K-L) * ‖omitted K v u j l‖ ≤ √(freq j) * (√(diss v (j-l)) * √(heat u l)) := by
  unfold omitted
  split
  · rename_i hp
    refine (le_sqrt_of_sq_le ?_).trans_eq (sqrt_sq (by positivity))
    rw [mul_pow (√_), mul_pow (√_), sq_sqrt (freq_nonneg _), sq_sqrt (diss_nonneg _ _),
      sq_sqrt (heat_nonneg _ _), norm_smul]
    unfold heat
    linarith only [mul_le_mul_of_nonneg_right (exterior_edge v low gap hp) (sq_nonneg ‖u l‖)]
  rw [norm_zero,mul_zero]
  positivity

variable [CompleteSpace H] {v : Velocity} {u : Index → H} {B U : ℝ}

/-- Convergence and the full signed-lattice coefficient bound for
scalar or vector inputs, with no cutoff on the summation index. -/
theorem transfer (velocity : HasSum (diss v) (2*B)) (scalar : HasSum (heat u) (2*U))
    (low : freq j ≤ L) (gap : L < K) :
    Summable (omitted K v u j) ∧
    (K-L) * ‖∑' l, omitted K v u j l‖ ≤ 2 * √(freq j) * √(B*U) := by
  have h : HasSum (fun l => diss v (j-l)) (2*B) :=
    (Equiv.subLeft j).hasSum_iff.mpr velocity
  have pos := sub_pos.mpr gap
  have fin : Summable (omitted K v u j) := by
    refine (((h.summable.add scalar.summable).mul_left (√(freq j))).div_const
      (K-L)).of_norm_bounded fun l => ?_
    rw [le_div_iff₀ pos, mul_comm]
    refine (term v u low gap l).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
    have a := diss_nonneg v (j-l)
    have b := heat_nonneg u l
    have c := sq_nonneg (√(diss v (j-l))-√(heat u l))
    rw [sub_sq,sq_sqrt a,sq_sqrt b] at c
    linarith only [a,b,c]
  refine ⟨fin,?_⟩
  have cap : ((K-L) * ‖∑' l, omitted K v u j l‖)^2 ≤ freq j * (2*B * (2*U)) := by
    refine le_of_tendsto_of_tendsto'
      ((Filter.Tendsto.const_mul (K-L) fin.hasSum.norm).pow 2)
      ((Filter.Tendsto.mul h scalar).const_mul (freq j)) fun s => ?_
    have t := Finset.sum_le_sum (s := s) fun l _ => term v u low gap l
    rw [← Finset.mul_sum,← Finset.mul_sum] at t
    refine (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) pos.le).trans t) 2).trans ?_
    rw [mul_pow,sq_sqrt (freq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (freq_nonneg _)
    have c := Finset.sum_mul_sq_le_sq_mul_sq s (fun l => √(diss v (j-l)))
      (fun l => √(heat u l))
    simpa only [sq_sqrt (diss_nonneg _ _),sq_sqrt (heat_nonneg _ _)] using c
  have b : 0 ≤ B := by linarith only [velocity.nonneg (diss_nonneg v)]
  have a : 0 ≤ U := by linarith only [scalar.nonneg (heat_nonneg u)]
  refine (le_sqrt_of_sq_le cap).trans_eq ?_
  rw [sqrt_mul (freq_nonneg _), show 2*B*(2*U) = 2^2*(B*U) by ring,
    sqrt_mul (by norm_num),sqrt_sq (by norm_num)]
  ring

/-- Any finite list of exactly the retained pairs can be used. The
error here is the actual difference of convolutions. -/
theorem split (velocity : HasSum (diss v) (2*B)) (scalar : HasSum (heat u) (2*U))
    (low : freq j ≤ L) (gap : L < K)
    (s : Finset Index) (kept : ∀ l, l ∈ s ↔ freq (j-l) < K ∧ freq l < K) :
    HasSum (fun l => v.edge j l • u l)
      ((∑ l ∈ s, v.edge j l • u l) + ∑' l, omitted K v u j l) := by
  let f := fun l => if l ∈ s then v.edge j l • u l else 0
  have g : HasSum f (∑ l ∈ s, v.edge j l • u l) := by
    rw [show (∑ l ∈ s, v.edge j l • u l) = ∑ l ∈ s, f l from
      Finset.sum_congr rfl fun l hl => (if_pos hl).symm]
    exact hasSum_sum_of_ne_finset_zero (fun l hl => by simp [f,hl])
  refine (g.add (transfer velocity scalar low gap).1.hasSum).congr_fun fun l => ?_
  by_cases hl : l ∈ s
  · obtain ⟨a,b⟩ := (kept l).mp hl
    simp [f,omitted,hl,a.not_ge,b.not_ge]
  have p : K ≤ freq (j-l) ∨ K ≤ freq l := by
    rw [kept] at hl
    exact or_iff_not_imp_left.mpr fun a => le_of_not_gt fun b => hl ⟨not_le.mp a,b⟩
  simp [f,omitted,hl,p]

variable [InnerProductSpace ℝ H]

def weight (S : Finset Index) (ψ : Index → H) :=
  ∑ j ∈ S, √(freq j) * ‖ψ j‖

/-- The sign of the correction may be included in the test ψ. For a
projected velocity equation take the projected variational derivative. -/
def error (S : Finset Index) (K : ℝ) (ψ : Index → H) (v : Velocity) (u : Index → H) :=
  (∑ j ∈ S, ⟪ψ j, ∑' l, omitted K v u j l⟫_ℝ) / 2

theorem paired (velocity : HasSum (diss v) (2*B)) (scalar : HasSum (heat u) (2*U))
    {S : Finset Index} (low : ∀ j ∈ S, freq j ≤ L) (gap : L < K) (ψ : Index → H) :
    (K-L) * |error S K ψ v u| ≤ weight S ψ * √(B*U) := by
  have each (j) (hj : j ∈ S) :
      (K-L) * |⟪ψ j, ∑' l, omitted K v u j l⟫_ℝ| ≤ 2 * (√(freq j) * ‖ψ j‖) * √(B*U) := by
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
      (sub_nonneg.mpr gap.le)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (transfer velocity scalar (low j hj) gap).2
      (norm_nonneg (ψ j))]
  have total := Finset.sum_le_sum each
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum] at total
  unfold error weight
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have p := Finset.abs_sum_le_sum_abs (fun j => ⟪ψ j, ∑' l, omitted K v u j l⟫_ℝ) S
  linarith only [total,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr gap.le)]

abbrev Plane := EuclideanSpace ℂ (Fin 2)

def vector (v : Velocity) (j : Index) : Plane := !₂[v.y j,v.z j]

theorem vector_heat (v : Velocity) : heat (vector v) = diss v := by
  funext j
  simp [heat,diss,vector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

variable {S : Finset Index} {M N r T : ℝ} {q : Index → ℂ}

/-- A free Young parameter lets the same estimate pay for time variation
without requiring bounded dissipation near the initial time. -/
theorem charge (velocity : HasSum (diss v) (2*B)) (scalar : HasSum (heat q) (2*U))
    (low : ∀ j ∈ S, freq j ≤ L) (gap : L < K) (rate : 0 < r)
    {φ : Index → Plane} {ψ : Index → ℂ} (left : weight S φ ≤ M)
    (right : weight S ψ ≤ N) (n : 0 ≤ N) :
    (K-L) * (error S K φ v (vector v) + error S K ψ v q) ≤
      (M + N*r/2)*B + N/(2*r)*U := by
  have b : 0 ≤ B := by linarith only [velocity.nonneg (diss_nonneg v)]
  have a : 0 ≤ U := by linarith only [scalar.nonneg (heat_nonneg q)]
  have vec : HasSum (heat (vector v)) (2*B) := by rwa [vector_heat]
  have g := paired velocity vec low gap φ
  rw [← sq,sqrt_sq b] at g
  have h := paired velocity scalar low gap ψ
  have y : √(B*U) ≤ r/2*B + 1/(2*r)*U := by
    have s := sq_nonneg (r*√B-√U)
    rw [sub_sq,mul_pow,sq_sqrt b,sq_sqrt a] at s
    rw [sqrt_mul b]
    field_simp
    linarith only [s]
  have m := (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr gap.le)).trans
    (g.trans (mul_le_mul_of_nonneg_right left b))
  have u := (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr gap.le)).trans
    (h.trans (mul_le_mul right y (sqrt_nonneg _) n))
  rw [mul_add]
  exact (add_le_add m u).trans_eq (by ring)

variable {V : ℝ → Velocity} {e w z D F P : ℝ → ℝ}

/-- F is the storage and P the primitive of the permitted finite
generator defect. D records scalar dissipation. The finite generator
uses exact energy balances and the retained pairs in the correction.
The two signed tests include the sign of the convection terms. -/
structure Correction (V : ℝ → Velocity) (D F P : ℝ → ℝ)
    (S : Finset Index) (L K M N T : ℝ) : Prop where
  low : ∀ j ∈ S, freq j ≤ L
  gap : L < K
  scalar : 0 ≤ N
  dissipation : ContinuousOn D (Icc 0 T)
  storage : ContinuousOn F (Icc 0 T)
  defect : ContinuousOn P (Icc 0 T)
  step : ∀ t ∈ Ioo 0 T, ∃ (q : Index → ℂ) (φ : Index → Plane) (ψ : Index → ℂ) (u g p : ℝ),
    HasSum (heat q) (2*u) ∧ HasDerivAt D u t ∧
    weight S φ ≤ M ∧ weight S ψ ≤ N ∧
    HasDerivAt F (g + (error S K φ (V t) (vector (V t)) + error S K ψ (V t) q)) t ∧
    HasDerivAt P p t ∧ g ≤ p

/-- The velocity charge uses the energy actually dissipated. This
allows the comparison to continue on a later interval with the same
records. -/
theorem Correction.paid (c : Correction V D F P S L K M N T)
    (path : Path V e w z T) (time : 0 ≤ T) (rate : 0 < r) :
    F T - F 0 ≤ P T - P 0 +
      ((M + N*r/2)*((e 0-e T)/2) + N/(2*r)*(D T-D 0))/(K-L) := by
  let a := M + N*r/2
  let b := N/(2*r)
  let f := fun t => (K-L)*(F t-P t) + a/2*e t - b*D t
  have pos := sub_pos.mpr c.gap
  have step (t) (ht : t ∈ Ioo 0 T) : ∃ d, HasDerivAt f d t ∧ d ≤ 0 := by
    obtain ⟨q,φ,ψ,u,g,p,hq,hd,hl,hr,hf,hp,le⟩ := c.step t ht
    have he := (path.balance t ht).1
    have v := (path.modes t ⟨ht.1,ht.2.le⟩).dissipation
    have tail := charge v hq c.low c.gap rate hl hr c.scalar
    refine ⟨_, (((hf.sub hp).const_mul (K-L)).add (he.const_mul (a/2))).sub
      (hd.const_mul b), ?_⟩
    unfold a b
    linarith only [tail,mul_le_mul_of_nonneg_left le pos.le]
  have cont : ContinuousOn f (Icc 0 T) :=
    (((c.storage.sub c.defect).const_mul (K-L)).add
      (path.energy.const_mul (a/2))).sub (c.dissipation.const_mul b)
  have mono : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont
    · rw [interior_Icc]
      exact fun t ht => (step t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(step t ht).choose_spec.1.deriv]
    exact (step t ht).choose_spec.2
  have g := mono (left_mem_Icc.mpr time) (right_mem_Icc.mpr time) time
  dsimp only [f,a,b] at g
  rw [← sub_le_iff_le_add', le_div_iff₀ pos]
  linarith only [g]

/-- Unit coefficient sums, active disk 10, evaluation disk 115. The
first omitted squared frequency is 115² + 1. -/
theorem Correction.disk115 (c : Correction V D F P S 100 13226 1 1 T)
    (path : Path V e w z T) (time : 0 < T) (energy : e 0 ≤ 25)
    (scalar : D T - D 0 ≤ 55) :
    F T - F 0 < P T - P 0 + 0.00295 := by
  have g := c.paid path time.le (show 0 < (2.09762:ℝ) by norm_num)
  have pos := (path.modes T ⟨time,le_rfl⟩).energy.nonneg (mass_nonneg _)
  linarith only [g,energy,scalar,pos]

/-- A scalar launch of norm a, observed amplitude Y, initial and final
total scalar energies x and y, and accumulated source work I. The two
bounds involving exp come from the forced norm envelope. -/
structure Scalar (D : ℝ → ℝ) (T a Y x y I : ℝ) : Prop where
  norm : 0 ≤ a
  optimal : 0.384*a ≤ exp (-T)
  start : x ≤ (6+a)^2
  sensor : Y^2 ≤ y
  finish : Y ≤ 6 + exp (-T)*a
  source : I ≤ 36*T + 6*a*(1-exp (-T))
  balance : y + 2*(D T-D 0) = x + 2*I

variable {a Y x y I E : ℝ}

private theorem decay (time : T ∈ Icc 0.64829497290 0.64829497291) :
    exp (-T) ∈ Icc 0.522936 0.522937 := by
  have lo := (abs_le.mp (exp_bound (x := -0.64829497291) (n := 10)
    (by norm_num) (by decide))).1
  have hi := (abs_le.mp (exp_bound (x := -0.64829497290) (n := 10)
    (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  exact ⟨le_trans (by linarith only [lo]) (exp_le_exp.mpr (neg_le_neg time.2)),
    le_trans (exp_le_exp.mpr (neg_le_neg time.1)) (by linarith only [hi])⟩

/-- A competitive observation has to retain scalar energy at the
terminal time. Debit that energy before paying for the omitted pairs.
Both coefficient sums are at most one. The corrected finite comparison
and its endpoint tests are hypotheses. -/
theorem Correction.price104 (c : Correction V D F P S 100 10817 1 1 T)
    (path : Path V e w z T) (time : T ∈ Icc 0.64829497290 0.64829497291)
    (s : Scalar D T a Y x y I) (launch : e 0 + a^2 ≤ E)
    (initial : F 0 + (P T-P 0) ≤ 1.677027 + 0.192*E) (terminal : Y ≤ F T) :
    Y - 0.192*E ≤ 1.68 := by
  by_contra! score
  have ht : 0 < T := by linarith only [time.1]
  have g := c.paid path ht.le (show 0 < (1.6164:ℝ) by norm_num)
  have pos := (path.modes T ⟨ht,le_rfl⟩).energy.nonneg (mass_nonneg _)
  obtain ⟨lo,hi⟩ := decay time
  have cap : a ≤ 1.362 := by linarith only [s.optimal,hi]
  have reading : Y ≤ 6 + 0.522937*a := by
    linarith only [s.finish,mul_le_mul_of_nonneg_right hi s.norm]
  have work : I ≤ 36*0.6483 + 6*a*0.477064 := by
    linarith only [s.source,time.2,mul_le_mul_of_nonneg_right lo s.norm]
  have paid : (1 + 1*1.6164/2)*((e 0-e T)/2) + 1/(2*1.6164)*(D T-D 0) ≤
      31.8587 := by
    linarith only [score,launch,reading,work,s.balance,s.sensor,s.start,pos,cap,
      sq_nonneg (a-1.362),sq_nonneg (Y-6.7122)]
  linarith only [score,g,paid,initial,terminal]

end
end Navier.Shear.Nonlinear.Column.Reachable

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.exterior_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.exterior_edge

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.transfer

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.split

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.paired' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.paired

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Correction.paid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Correction.paid

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Correction.disk115' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Correction.disk115

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Correction.price104' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Correction.price104
