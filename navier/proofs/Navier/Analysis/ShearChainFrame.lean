import Navier.Analysis.ShearFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Physical and rational coordinates on the (1,1) shear chain

The columns (-1,1,0) and (-n,-n,2) are orthogonal with squared lengths
2 and 2 dₙ. All formulas apply separately to the two real quadratures.
The verifier advances a covector with the transpose of the rational
stencil and puts the sensor normalization in the dual norm.
-/

namespace Navier.Shear.Chain

set_option autoImplicit false
noncomputable section

abbrev Coeff := ℝ × ℝ

def d (n : ℤ) : ℝ := 2 + (n : ℝ)^2

theorem d_pos (n : ℤ) : 0 < d n := by
  unfold d
  positivity

theorem weight_chain (n : ℤ) : weight (1,1,n) = d n := by
  norm_num [weight, d]

def frame (n : ℤ) (x : Coeff) : Mode :=
  ⟨-x.1 - n*x.2, x.1 - n*x.2, 2*x.2⟩

def coords (q : Mode) : Coeff := ((q.v - q.u)/2, q.w/2)

theorem frame_transverse (n : ℤ) (x : Coeff) : (frame n x).dot (1,1,n) = 0 := by
  simp [Mode.dot, frame]
  ring

theorem coords_frame (n : ℤ) (x : Coeff) : coords (frame n x) = x := by
  apply Prod.ext <;> simp [coords, frame]

private theorem mode_ext {p q : Mode} (hu : p.u = q.u) (hv : p.v = q.v)
    (hw : p.w = q.w) : p = q := by
  cases p
  cases q
  congr

theorem frame_coords {n : ℤ} {q : Mode} (h : q.dot (1,1,n) = 0) :
    frame n (coords q) = q := by
  simp [Mode.dot] at h
  apply mode_ext <;> simp [frame, coords] <;> linarith

def gram (n : ℤ) (x y : Coeff) : ℝ := 2*x.1*y.1 + 2*d n*x.2*y.2

theorem mass_frame (n : ℤ) (x : Coeff) : (frame n x).mass = gram n x x := by
  unfold Mode.mass frame gram d
  ring

/-- A forward link from n - σ to n. The pressure denominator belongs to n. -/
def edge (A : ℝ) (n σ : ℤ) (x : Coeff) : Coeff :=
  (-A/2 * (σ*x.1 - x.2), -A/2 * (σ - 2*(n : ℝ)/d n) * x.2)

theorem vertical_factor (n σ : ℤ) (hs : σ = 1 ∨ σ = -1) :
    (σ : ℝ) - 2*(n : ℝ)/d n = σ * (d (n-σ) - 1)/d n := by
  have hd := d_pos n
  field_simp
  rcases hs with rfl | rfl <;> simp [d] <;> ring

def forcing (A : ℝ) (σ : ℤ) (q : Mode) : Mode :=
  ⟨-A/2 * (σ*q.u + q.w), -A/2 * σ*q.v, -A/2 * σ*q.w⟩

theorem frame_edge (A : ℝ) (n σ : ℤ) (hs : σ = 1 ∨ σ = -1) (x : Coeff) :
    frame n (edge A n σ x) = project (1,1,n) (forcing A σ (frame (n-σ) x)) := by
  have hd := d_pos n
  rcases hs with rfl | rfl <;>
    apply mode_ext <;> simp [edge, frame, forcing, project, Mode.dot, weight_chain] <;>
    field_simp <;> unfold d <;> ring

def forward (A : ℝ) (x : ℤ → Coeff) (n : ℤ) : Coeff :=
  -d n • x n + edge A n 1 (x (n-1)) + edge A n (-1) (x (n+1))

def extract (f : Wave → Mode) (n : ℤ) : Coeff := coords (f (1,1,n))

/-- Both real quadratures of the positive horizontal chain share a unit
budget. The negative horizontal chain contributes an equal amount, by
reality with the vertical index reversed. -/
theorem initial_budget {A T : ℝ} {q : Flow} (h : Admissible A q T) (s : Finset ℤ) :
    ∑ n ∈ s, (gram n (extract (q.re 0) n) (extract (q.re 0) n) +
      gram n (extract (q.im 0) n) (extract (q.im 0) n)) ≤ 1 := by
  have ht : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, h.nonneg⟩
  let k := fun n : ℤ => ((1,1,n) : Wave)
  have disj : Disjoint (s.image k) (s.image fun n => -k n) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hw'
    norm_num [k] at e
  have bound := h.initial (s.image k ∪ s.image fun n => -k n)
  have inj : Function.Injective k := fun _ _ eq => congrArg (fun w : Wave => w.2.2) eq
  have neg (n : ℤ) : q.mass 0 (-k n) = q.mass 0 (k n) := by
    simp [Flow.mass, h.even 0 ht, h.odd 0 ht, Mode.mass]
  rw [Finset.sum_union disj, Finset.sum_image inj.injOn,
    Finset.sum_image (show Function.Injective (fun n => -k n) from
      fun _ _ eq => inj (neg_injective eq)).injOn] at bound
  simp_rw [neg] at bound
  have aux (f : Field) (hf : Evolves A f T) (n : ℤ) :
      gram n (extract (f 0) n) (extract (f 0) n) = (f 0 (k n)).mass := by
    rw [← mass_frame, extract, frame_coords (hf.solenoidal 0 ht (1,1,n))]
  simp_rw [aux q.re h.realPart, aux q.im h.imagPart]
  unfold Flow.mass at bound
  linarith only [bound]

/-- The actual pressure-projected Fourier equation is closed on this chain.
Only the three sites used by the stencil enter the computation. -/
theorem frame_forward (A : ℝ) (f : Wave → Mode)
    (hf : ∀ n : ℤ, (f (1,1,n)).dot (1,1,n) = 0) (n : ℤ) :
    frame n (forward A (extract f) n) = rhs A f (1,1,n) := by
  have sum (x y z : Coeff) :
      frame n (-d n • x + y + z) =
        ⟨-d n * (frame n x).u + (frame n y).u + (frame n z).u,
         -d n * (frame n x).v + (frame n y).v + (frame n z).v,
         -d n * (frame n x).w + (frame n y).w + (frame n z).w⟩ := by
    apply mode_ext <;> simp [frame] <;> ring
  unfold forward extract
  rw [sum, frame_edge A n 1 (Or.inl rfl), frame_edge A n (-1) (Or.inr rfl), sub_neg_eq_add,
    frame_coords (hf n), frame_coords (hf (n-1)), frame_coords (hf (n+1))]
  apply mode_ext <;> simp [rhs, forcing, project, Mode.dot, weight_chain] <;> ring

theorem coords_rhs (A : ℝ) (f : Wave → Mode)
    (hf : ∀ n : ℤ, (f (1,1,n)).dot (1,1,n) = 0) (n : ℤ) :
    coords (rhs A f (1,1,n)) = forward A (extract f) n := by
  rw [← frame_forward A f hf, coords_frame]

theorem evolves_forward {A T : ℝ} {f : Field} (h : Evolves A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (n : ℤ) :
    HasDerivAt (fun s => (extract (f s) n).1) (forward A (extract (f t)) n).1 t ∧
    HasDerivAt (fun s => (extract (f s) n).2) (forward A (extract (f t)) n).2 t := by
  rw [← coords_rhs A (f t) (fun m => h.solenoidal t ht (1,1,m))]
  obtain ⟨hu,hv,hw⟩ := h.equation t ht (1,1,n)
  exact ⟨(hv.sub hu).div_const 2, hw.div_const 2⟩

def pair (y x : Coeff) : ℝ := y.1*x.1 + y.2*x.2

/-- A covector travels back along the same link. -/
def edgeT (A : ℝ) (n σ : ℤ) (y : Coeff) : Coeff :=
  (-A*σ/2 * y.1, A/2 * y.1 + -A * (σ - 2*(n : ℝ)/d n)/2 * y.2)

theorem pair_edge (A : ℝ) (n σ : ℤ) (y x : Coeff) :
    pair y (edge A n σ x) = pair (edgeT A n σ y) x := by
  unfold pair edge edgeT
  ring

def dual (A : ℝ) (y : ℤ → Coeff) (m : ℤ) : Coeff :=
  -d m • y m + edgeT A (m+1) 1 (y (m+1)) + edgeT A (m-1) (-1) (y (m-1))

private theorem shift_sum (s : Finset ℤ) (σ : ℤ) (F : ℤ → ℤ → ℝ)
    (h₁ : ∀ n m, n ∉ s → F n m = 0) (h₂ : ∀ n m, m ∉ s → F n m = 0) :
    ∑ n ∈ s, F n (n-σ) = ∑ m ∈ s, F (m+σ) m := by
  calc
    _ = ∑ n ∈ s, ∑ m ∈ s, if m = n-σ then F n m else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : n-σ ∈ s
      · simp [h]
      · simp [h, h₂ n (n-σ) h]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : m+σ ∈ s
      · simp [eq_sub_iff_add_eq, h]
      · simp [eq_sub_iff_add_eq, h, h₁ (m+σ) m h]

/-- Exact transpose on every finite compression, with zero extension on both sides. -/
theorem pair_forward (A : ℝ) (s : Finset ℤ) (x y : ℤ → Coeff)
    (hx : ∀ m ∉ s, x m = 0) (hy : ∀ n ∉ s, y n = 0) :
    ∑ n ∈ s, pair (y n) (forward A x n) = ∑ m ∈ s, pair (dual A y m) (x m) := by
  have shift (σ : ℤ) :
      ∑ n ∈ s, pair (y n) (edge A n σ (x (n-σ))) =
      ∑ m ∈ s, pair (edgeT A (m+σ) σ (y (m+σ))) (x m) := by
    simp_rw [pair_edge]
    exact shift_sum s σ (fun n m => pair (edgeT A n σ (y n)) (x m))
      (fun n m hn => by simp [hy n hn, edgeT, pair])
      (fun n m hm => by simp [hx m hm, pair])
  have addR (a b c : Coeff) : pair a (b+c) = pair a b + pair a c := by
    simp [pair]
    ring
  have addL (a b c : Coeff) : pair (a+b) c = pair a c + pair b c := by
    simp [pair]
    ring
  have neg := shift (-1)
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at neg
  simp only [forward, dual, addL, addR, Finset.sum_add_distrib]
  rw [shift 1, neg]
  congr 2
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [pair]
  ring

def riesz (n : ℤ) (y : Coeff) : Coeff := (y.1/2, y.2/(2*d n))

theorem gram_riesz (n : ℤ) (y x : Coeff) : gram n (riesz n y) x = pair y x := by
  have hd := d_pos n
  unfold gram riesz pair
  field_simp

theorem gram_forward (A : ℝ) (s : Finset ℤ) (x y : ℤ → Coeff)
    (hx : ∀ m ∉ s, x m = 0) (hy : ∀ n ∉ s, y n = 0) :
    ∑ n ∈ s, gram n (riesz n (y n)) (forward A x n) =
      ∑ m ∈ s, gram m (riesz m (dual A y m)) (x m) := by
  simp_rw [gram_riesz]
  exact pair_forward A s x y hx hy

/-- Verifier weights include the squared observation scale 3/2. -/
def dualGram (n : ℤ) (y z : Coeff) : ℝ := 3/4*y.1*z.1 + 3/(4*d n)*y.2*z.2

theorem dualGram_eq (n : ℤ) (y z : Coeff) :
    dualGram n y z = 3/2 * gram n (riesz n y) (riesz n z) := by
  rw [gram_riesz]
  have hd := d_pos n
  unfold dualGram pair riesz
  field_simp
  ring

def sensor (n : ℤ) : Coeff := if n = 1 then (-1,-1) else 0

theorem sensor_pair {q : Mode} (h : q.dot (1,1,1) = 0) : pair (sensor 1) (coords q) = q.u := by
  simp [Mode.dot] at h
  simp [pair, sensor, coords]
  linarith

theorem sensor_riesz : frame 1 (riesz 1 (sensor 1)) = project (1,1,1) ⟨1,0,0⟩ := by
  apply mode_ext <;> norm_num [frame, riesz, sensor, d, project, weight, Mode.dot]

theorem sensor_unit : dualGram 1 (sensor 1) (sensor 1) = 1 := by
  norm_num [dualGram, sensor, d]

theorem dual_zero {A : ℝ} {y : ℤ → Coeff} {n : ℤ} (hl : y (n-1) = 0)
    (hc : y n = 0) (hr : y (n+1) = 0) : dual A y n = 0 := by
  simp [dual, hl, hc, hr, edgeT]

theorem seed_one_support (n : ℤ) :
    dual 24 sensor n ≠ 0 ↔ n ∈ ({0,1,2} : Finset ℤ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · contrapose!
    intro hn
    apply dual_zero <;> simp [sensor] <;> omega
  · rintro (rfl | rfl | rfl) h <;>
      have e := congrArg Prod.fst h <;> norm_num [dual, edgeT, sensor, d] at e

theorem seed_two_support (n : ℤ) :
    dual 24 (dual 24 sensor) n ≠ 0 ↔ n ∈ ({-1,0,1,2,3} : Finset ℤ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · contrapose!
    intro hn
    apply dual_zero <;> rw [← not_ne_iff, seed_one_support] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl) h <;>
      have e := congrArg Prod.fst h <;> norm_num [dual, edgeT, sensor, d] at e

private theorem dualGram_sum_support (s t : Finset ℤ) (hs : t ⊆ s)
    (y : ℤ → Coeff) (hy : ∀ n, y n ≠ 0 ↔ n ∈ t) :
    ∑ n ∈ s, dualGram n (y n) (y n) = ∑ n ∈ t, dualGram n (y n) (y n) := by
  symm
  refine Finset.sum_subset hs fun n _ hn => ?_
  have h : y n = 0 := not_ne_iff.mp (mt (hy n).mp hn)
  simp [h, dualGram]

/-- Exact squared physical norm of the first derivative seed at A = 24. -/
theorem seed_one_sq (s : Finset ℤ) (hs : {0,1,2} ⊆ s) :
    ∑ n ∈ s, dualGram n (dual 24 sensor n) (dual 24 sensor n) = 377 := by
  rw [dualGram_sum_support s _ hs _ seed_one_support]
  norm_num [dualGram, dual, edgeT, sensor, d]

/-- The second derivative seed reaches sites -1 and 3. -/
theorem seed_two_sq (s : Finset ℤ) (hs : {-1,0,1,2,3} ⊆ s) :
    ∑ n ∈ s, dualGram n (dual 24 (dual 24 sensor) n) (dual 24 (dual 24 sensor) n) =
      1851755/11 := by
  rw [dualGram_sum_support s _ hs _ seed_two_support]
  norm_num [dualGram, dual, edgeT, sensor, d]

theorem gram_nonneg (n : ℤ) (x : Coeff) : 0 ≤ gram n x x := by
  rw [← mass_frame]
  unfold Mode.mass
  positivity

theorem gram_cauchy (n : ℤ) (x y : Coeff) :
    gram n x y ^ 2 ≤ gram n x x * gram n y y := by
  unfold gram
  linarith only [mul_nonneg (d_pos n).le (sq_nonneg (x.1*y.2 - x.2*y.1))]

theorem project_mass_le (n : ℤ) (q : Mode) : (project (1,1,n) q).mass ≤ q.mass := by
  have hd := d_pos n
  have eq : (project (1,1,n) q).mass = q.mass - (q.dot (1,1,n))^2 / d n := by
    simp [Mode.mass, project, Mode.dot, weight_chain]
    field_simp
    unfold d
    ring
  rw [eq]
  exact sub_le_self _ (by positivity)

/-- The squared norm bound 2 A² / 3 leaves some slack in β = 20 at A = 24. -/
theorem edge_bound (A : ℝ) (n σ : ℤ) (hs : σ = 1 ∨ σ = -1) (x : Coeff) :
    gram n (edge A n σ x) (edge A n σ x) ≤ 2*A^2/3 * gram (n-σ) x x := by
  have raw (q : Mode) : (forcing A σ q).mass ≤ 2*A^2/3 * q.mass := by
    have cert := mul_nonneg (sq_nonneg A) (show
        0 ≤ (2*q.w - 3*σ*q.u)^2 + q.u^2 + 10*q.v^2 by positivity)
    rcases hs with rfl | rfl <;> norm_num [forcing, Mode.mass] at cert ⊢ <;>
      linarith only [cert]
  rw [← mass_frame, frame_edge A n σ hs, ← mass_frame]
  exact (project_mass_le _ _).trans (raw _)

theorem edgeT_bound (A : ℝ) (n σ : ℤ) (hs : σ = 1 ∨ σ = -1) (y : Coeff) :
    dualGram (n-σ) (edgeT A n σ y) (edgeT A n σ y) ≤ 2*A^2/3 * dualGram n y y := by
  let x := riesz (n-σ) (edgeT A n σ y)
  let z := riesz n y
  have eq : gram n z (edge A n σ x) = gram (n-σ) x x := by
    rw [show z = riesz n y from rfl, gram_riesz, pair_edge]
    exact (gram_riesz (n-σ) (edgeT A n σ y) x).symm
  have c := (gram_cauchy n z (edge A n σ x)).trans
    (mul_le_mul_of_nonneg_left (edge_bound A n σ hs x) (gram_nonneg n z))
  rw [eq, sq, ← mul_assoc, mul_comm (gram n z z)] at c
  have b : gram (n-σ) x x ≤ 2*A^2/3 * gram n z z := by
    rcases (gram_nonneg (n-σ) x).eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg (by positivity) (gram_nonneg n z)
    exact le_of_mul_le_mul_right c h
  rw [dualGram_eq, dualGram_eq, mul_left_comm (2*A^2/3)]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

theorem beta_twenty (n σ : ℤ) (hs : σ = 1 ∨ σ = -1) (x y : Coeff) :
    gram n (edge 24 n σ x) (edge 24 n σ x) ≤ 20^2 * gram (n-σ) x x ∧
    dualGram (n-σ) (edgeT 24 n σ y) (edgeT 24 n σ y) ≤ 20^2 * dualGram n y y := by
  refine ⟨(edge_bound 24 n σ hs x).trans ?_, (edgeT_bound 24 n σ hs y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) (gram_nonneg _ _)
  · apply mul_le_mul_of_nonneg_right (by norm_num)
    rw [dualGram_eq]
    exact mul_nonneg (by norm_num) (gram_nonneg _ _)

/-- Formal value, slope and curvature of a quadratic energy under the
transpose stencil. These finite sums make no time regularity assumption. -/
def originJet (s : Finset ℤ) (M : ℤ → Coeff → Coeff → ℝ) (y : ℤ → Coeff) :
    ℝ × ℝ × ℝ :=
  let v := dual 24 y
  let a := dual 24 v
  ∑ n ∈ s, (M n (y n) (y n), 2*M n (y n) (v n),
    2*(M n (v n) (v n) + M n (y n) (a n)))

private theorem originJet_reduce (s : Finset ℤ) (hs : {0,1,2} ⊆ s)
    (M : ℤ → Coeff → Coeff → ℝ) (hM : ∀ n z, M n 0 z = 0)
    (y : ℤ → Coeff) (hy : ∀ n, n ≠ 1 → y n = 0) :
    originJet s M y = originJet {0,1,2} M y := by
  symm
  refine Finset.sum_subset hs ?_
  intro n _ hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have h : dual 24 y n = 0 := dual_zero (hy _ (by omega)) (hy _ (by omega)) (hy _ (by omega))
  simp [h, hy n (by omega), hM]

/-- Applying the plain transpose to the Riesz vector passes the value and
slope checks but gives a different curvature. The discrepancy persists
on every window containing the first derivative's three sites. -/
theorem wrong_transpose (s : Finset ℤ) (hs : {0,1,2} ⊆ s) :
    originJet s dualGram sensor = (1,-6,324) ∧
    originJet s (fun n x y => 3/2 * gram n x y) (fun n => riesz n (sensor n)) =
      (1,-6,10780/3) := by
  constructor
  · rw [originJet_reduce s hs dualGram (by simp [dualGram]) sensor
      (fun n hn => by simp [sensor, hn])]
    norm_num [originJet, dualGram, dual, edgeT, sensor, d, Prod.mk_add_mk]
  · rw [originJet_reduce s hs _ (by simp [gram]) _ (fun n hn => by simp [sensor, hn, riesz])]
    norm_num [originJet, gram, riesz, dual, edgeT, sensor, d, Prod.mk_add_mk]

end
end Navier.Shear.Chain

/-- info: 'Navier.Shear.Chain.initial_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.initial_budget

/-- info: 'Navier.Shear.Chain.evolves_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.evolves_forward

/-- info: 'Navier.Shear.Chain.gram_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.gram_forward

/-- info: 'Navier.Shear.Chain.beta_twenty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.beta_twenty

/-- info: 'Navier.Shear.Chain.wrong_transpose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.wrong_transpose

/-- info: 'Navier.Shear.Chain.seed_one_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.seed_one_sq

/-- info: 'Navier.Shear.Chain.seed_two_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Chain.seed_two_sq
