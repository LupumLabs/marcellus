import Navier.Analysis.ShearHill

/-!
# Signed Fourier storage with a finite core

Keep the combined strain on every interior edge. Only edges touching the
exterior pay endpoint charges. A translated charge has the same sum over
the full lattice, including the edges entering the core.
-/

namespace Navier.Shear.Joint

set_option autoImplicit false
noncomputable section

abbrev Coeff := Mode × Mode

def mass (x : Coeff) := x.1.mass + x.2.mass

def Admissible (k : Wave) (x : Coeff) : Prop :=
  x.1.dot k = 0 ∧ x.2.dot k = 0 ∧ (k = 0 → x = (⟨0,0,0⟩, ⟨0,0,0⟩))

structure Domain (f : Wave → Coeff) : Prop where
  re : Hill.FormDomain fun k => (f k).1
  im : Hill.FormDomain fun k => (f k).2
  mean : f 0 = (⟨0,0,0⟩, ⟨0,0,0⟩)

def energy (f : Wave → Coeff) := (∑' k, mass (f k)) / 2

def dissipation (f : Wave → Coeff) := (∑' k, weight k * mass (f k)) / 2

def sym (d : Wave) (b x y : Mode) :=
  (x.dot d * Hill.pair b y + y.dot d * Hill.pair b x) / 2

/-- Real part of the pairing of the receiving mode y with
i sym(b ⊗ d) x, for the exp(i k · x) convention. -/
def edge (d : Wave) (b x y : Coeff) :=
  -sym d b.2 x.1 y.1 - sym d b.2 x.2 y.2 + sym d b.1 x.1 y.2 - sym d b.1 x.2 y.1

def stress (S : Finset Wave) (F f : Wave → Coeff) :=
  (∑ d ∈ S, ∑' k, edge d (F d) (f k) (f (k+d))) / 2

def joint (ψ U : Wave → Coeff) (p : ℝ) (d : Wave) (x y : Coeff) :=
  edge d (ψ d) x y - 2 * p * edge d (U d) x y

variable {f : Wave → Coeff} {S core : Finset Wave} {ψ U : Wave → Coeff}
  {p dp : ℝ} {γ τ : Wave → ℝ}

theorem Domain.admissible (h : Domain f) (k : Wave) : Admissible k (f k) :=
  ⟨h.re.solenoidal k, h.im.solenoidal k, fun hk => by rw [hk, h.mean]⟩

theorem Domain.mass_sum (h : Domain f) : Summable fun k => mass (f k) :=
  h.re.mass.add h.im.mass

theorem Domain.dissipation_sum (h : Domain f) : Summable fun k => weight k * mass (f k) := by
  refine ((h.re.finite.add h.im.finite).sub h.mass_sum).congr fun k => ?_
  simp only [Hill.cost, mass]
  ring

private theorem pair_sq (b x : Mode) : Hill.pair b x ^ 2 ≤ b.mass * x.mass := by
  unfold Hill.pair Mode.mass
  linarith only [sq_nonneg (b.u*x.v-b.v*x.u), sq_nonneg (b.u*x.w-b.w*x.u),
    sq_nonneg (b.v*x.w-b.w*x.v)]

private theorem product_sum (d : Wave) (b : Mode) {x y : Wave → Mode}
    (hx : Summable fun k => (x k).mass) (hy : Summable fun k => (y k).mass) :
    Summable fun k => (x k).dot d * Hill.pair b (y k) := by
  refine Summable.of_norm_bounded ((hx.mul_left (weight d)).add (hy.mul_left b.mass)) ?_
  intro k
  rw [Real.norm_eq_abs, abs_le]
  have h : (x k).dot d ^ 2 ≤ weight d * (x k).mass :=
    pair_sq ⟨d.1,d.2.1,d.2.2⟩ (x k)
  constructor <;> linarith only [h, pair_sq b (y k), sq_nonneg ((x k).dot d),
    sq_nonneg (Hill.pair b (y k)), sq_nonneg ((x k).dot d - Hill.pair b (y k)),
    sq_nonneg ((x k).dot d + Hill.pair b (y k))]

private theorem sym_sum (d : Wave) (b : Mode) {x y : Wave → Mode}
    (hx : Summable fun k => (x k).mass) (hy : Summable fun k => (y k).mass) :
    Summable fun k => sym d b (x k) (y (k+d)) := by
  have hy' : Summable fun k => (y (k+d)).mass := (Equiv.addRight d).summable_iff.mpr hy
  exact ((product_sum d b hx hy').add (product_sum d b hy' hx)).div_const 2

theorem Domain.edge_sum (h : Domain f) (d : Wave) (b : Coeff) :
    Summable fun k => edge d b (f k) (f (k+d)) := by
  have hsum := (((sym_sum d b.2 h.re.mass h.re.mass).neg.sub
    (sym_sum d b.2 h.im.mass h.im.mass)).add (sym_sum d b.1 h.re.mass h.im.mass)).sub
      (sym_sum d b.1 h.im.mass h.re.mass)
  exact hsum

/-- Outgoing core edges carry their full sign. A crossing costs γ at
its core endpoint, whether that endpoint sends or receives. -/
def row (S core : Finset Wave) (ψ U : Wave → Coeff) (p : ℝ)
    (γ : Wave → ℝ) (f : Wave → Coeff) (k : Wave) :=
  ∑ d ∈ S, ((if k+d ∈ core then joint ψ U p d (f k) (f (k+d)) else γ d * mass (f k)) +
    (if k-d ∈ core then 0 else γ d * mass (f k)))

structure Prices (S core : Finset Wave) (ψ U : Wave → Coeff) (p dp : ℝ)
    (γ τ : Wave → ℝ) : Prop where
  exterior : ∀ d ∈ S, ∀ x y, joint ψ U p d x y ≤ τ d * (mass x + mass y)
  outgoing : ∀ d ∈ S, ∀ x y, joint ψ U p d x y ≤ γ d * mass x + τ d * mass y
  incoming : ∀ d ∈ S, ∀ x y, joint ψ U p d x y ≤ τ d * mass x + γ d * mass y
  tail : ∀ k ∉ core, 2 * (∑ d ∈ S, τ d) ≤ 2 * p * weight k - dp
  matrix : ∀ f : Wave → Coeff, (∀ k ∈ core, Admissible k (f k)) →
    ∑ k ∈ core, row S core ψ U p γ f k ≤ ∑ k ∈ core, (2 * p * weight k - dp) * mass (f k)

def Certificate (S core : Finset Wave) (ψ U : Wave → Coeff) (p dp : ℝ) : Prop :=
  ∃ γ τ, Prices S core ψ U p dp γ τ

private def receipt (core : Finset Wave) (γ τ : Wave → ℝ) (f : Wave → Coeff) (d k : Wave) :=
  if k ∈ core then (if k-d ∈ core then 0 else γ d * mass (f k)) else τ d * mass (f k)

private theorem receipt_sum (h : Domain f) (d : Wave) :
    Summable (receipt core γ τ f d) := by
  have diff : Summable fun k => receipt core γ τ f d k - τ d * mass (f k) := by
    apply summable_of_ne_finset_zero (s := core)
    intro k hk
    simp [receipt, hk]
  exact (diff.add (h.mass_sum.mul_left (τ d))).congr fun k => sub_add_cancel _ _

private def adjusted (core : Finset Wave) (ψ U : Wave → Coeff) (p : ℝ)
    (γ τ : Wave → ℝ) (f : Wave → Coeff) (d k : Wave) :=
  joint ψ U p d (f k) (f (k+d)) + receipt core γ τ f d k - receipt core γ τ f d (k+d)

private theorem adjusted_sum (h : Domain f) :
    HasSum (fun k => ∑ d ∈ S, adjusted core ψ U p γ τ f d k)
      (2 * stress S ψ f - 2 * p * (2 * stress S U f)) := by
  unfold stress
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply hasSum_sum
  intro d _
  have a := (h.edge_sum d (ψ d)).hasSum.sub ((h.edge_sum d (U d)).hasSum.mul_left (2*p))
  have b := (receipt_sum (core := core) (γ := γ) (τ := τ) h d).hasSum
  have c := (a.add b).sub ((Equiv.addRight d).hasSum_iff.mpr b)
  rw [add_sub_cancel_right] at c
  exact c

private theorem Prices.inside (c : Prices S core ψ U p dp γ τ) {k : Wave} (hk : k ∈ core) :
    (∑ d ∈ S, adjusted core ψ U p γ τ f d k) ≤ row S core ψ U p γ f k := by
  apply Finset.sum_le_sum
  intro d hd
  simp only [adjusted, receipt, hk, if_true, add_sub_cancel_right]
  by_cases hn : k+d ∈ core
  · simp [hn]
  · simp only [if_neg hn]
    linarith only [c.outgoing d hd (f k) (f (k+d))]

private theorem Prices.outside (c : Prices S core ψ U p dp γ τ) {k : Wave} (hk : k ∉ core) :
    (∑ d ∈ S, adjusted core ψ U p γ τ f d k) ≤ (2 * p * weight k - dp) * mass (f k) := by
  have nn : 0 ≤ mass (f k) := by unfold mass Mode.mass; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (c.tail k hk) nn)
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  simp only [adjusted, receipt, hk, if_false, add_sub_cancel_right]
  by_cases hn : k+d ∈ core
  · simp only [if_pos hn]
    linarith only [c.incoming d hd (f k) (f (k+d))]
  · simp only [if_neg hn]
    linarith only [c.exterior d hd (f k) (f (k+d))]

theorem Certificate.bound (c : Certificate S core ψ U p dp) (h : Domain f) :
    stress S ψ f + 2 * p * (-dissipation f - stress S U f) + dp * energy f ≤ 0 := by
  obtain ⟨γ, τ, prices⟩ := c
  let budget := fun k => (2 * p * weight k - dp) * mass (f k)
  have diag : HasSum budget (2 * p * (2 * dissipation f) - dp * (2 * energy f)) := by
    unfold energy dissipation
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine ((h.dissipation_sum.hasSum.mul_left (2*p)).sub (h.mass_sum.hasSum.mul_left dp)).congr_fun
      fun k => ?_
    dsimp only [budget]
    ring
  let excess := fun k => if k ∈ core then row S core ψ U p γ f k - budget k else 0
  have he : HasSum excess (∑ k ∈ core, row S core ψ U p γ f k - ∑ k ∈ core, budget k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_congr (s₂ := core) (f := excess)
      rfl (fun k hk => if_pos hk)]
    exact hasSum_sum_of_ne_finset_zero (fun k hk => if_neg hk)
  have total := hasSum_le (f := fun k => ∑ d ∈ S, adjusted core ψ U p γ τ f d k)
    (g := fun k => budget k + excess k) (fun k => by
      by_cases hk : k ∈ core
      · simpa [excess, hk] using prices.inside (f := f) hk
      · simpa [excess, hk, budget] using prices.outside (f := f) hk)
    (adjusted_sum h) (diag.add he)
  unfold budget at total
  linarith only [total, prices.matrix f (fun k _ => h.admissible k)]

private def action (d : Wave) (b x : Mode) : Mode :=
  ⟨x.dot d * b.u + Hill.pair b x * d.1,
    x.dot d * b.v + Hill.pair b x * d.2.1,
    x.dot d * b.w + Hill.pair b x * d.2.2⟩

private theorem action_sq (d : Wave) (b x : Mode) (h : b.dot d = 0) :
    (action d b x).mass ≤ weight d * b.mass * x.mass := by
  let det := d.1 * (b.v*x.w - b.w*x.v) + d.2.1 * (b.w*x.u - b.u*x.w) +
    d.2.2 * (b.u*x.v - b.v*x.u)
  have identity : (action d b x).mass + det^2 =
      weight d * b.mass * x.mass + b.dot d * (4 * Hill.pair b x * x.dot d - b.dot d * x.mass) := by
    simp only [action, det, weight, Mode.mass, Mode.dot, Hill.pair]
    ring
  rw [h, zero_mul, add_zero] at identity
  exact (le_add_of_nonneg_right (sq_nonneg det)).trans_eq identity

theorem sym_charge {d : Wave} {b : Mode} {c : ℝ} (hc : 0 ≤ c) (h : b.dot d = 0)
    (cap : weight d * b.mass ≤ (4*c)^2) (x y : Mode) :
    |sym d b x y| ≤ c * (x.mass + y.mass) := by
  have hx : 0 ≤ x.mass := by unfold Mode.mass; positivity
  have hy : 0 ≤ y.mass := by unfold Mode.mass; positivity
  have eq : Hill.pair (action d b x) y = 2 * sym d b x y := by
    simp only [action, sym, Hill.pair, Mode.dot]
    ring
  have le := (pair_sq (action d b x) y).trans
    (mul_le_mul_of_nonneg_right ((action_sq d b x h).trans
      (mul_le_mul_of_nonneg_right cap hx)) hy)
  rw [eq] at le
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [le, sq_nonneg (c * (x.mass - y.mass))]

/-- One common real or imaginary phase per shift. -/
def Polarized (d : Wave) (b : Coeff) (c : ℝ) : Prop :=
  (b.2 = ⟨0,0,0⟩ ∧ b.1.dot d = 0 ∧ weight d * b.1.mass ≤ (4*c)^2) ∨
  (b.1 = ⟨0,0,0⟩ ∧ b.2.dot d = 0 ∧ weight d * b.2.mass ≤ (4*c)^2)

private theorem sym_zero (d : Wave) (x y : Mode) : sym d ⟨0,0,0⟩ x y = 0 := by
  simp [sym, Hill.pair]

theorem Polarized.charge {d : Wave} {b : Coeff} {c : ℝ} (hb : Polarized d b c)
    (hc : 0 ≤ c) (x y : Coeff) : |edge d b x y| ≤ c * (mass x + mass y) := by
  unfold edge mass
  rw [abs_le]
  rcases hb with ⟨hz,h,cap⟩ | ⟨hz,h,cap⟩
  · simp only [hz, sym_zero]
    have h₁ := abs_le.mp (sym_charge hc h cap x.1 y.2)
    have h₂ := abs_le.mp (sym_charge hc h cap x.2 y.1)
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  · simp only [hz, sym_zero]
    have h₁ := abs_le.mp (sym_charge hc h cap x.1 y.1)
    have h₂ := abs_le.mp (sym_charge hc h cap x.2 y.2)
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

def difference (b a : Mode) (r : ℝ) : Mode :=
  ⟨b.u-r*a.u, b.v-r*a.v, b.w-r*a.w⟩

def combine (b a : Coeff) (r : ℝ) : Coeff :=
  (difference b.1 a.1 r, difference b.2 a.2 r)

private theorem sym_difference (d : Wave) (b a x y : Mode) (r : ℝ) :
    sym d (difference b a r) x y = sym d b x y - r * sym d a x y := by
  simp only [sym, difference, Hill.pair]
  ring

theorem joint_eq (d : Wave) (ψ U : Wave → Coeff) (p : ℝ) (x y : Coeff) :
    joint ψ U p d x y = edge d (combine (ψ d) (U d) (2*p)) x y := by
  simp only [joint, edge, combine, sym_difference]
  ring

theorem joint_charge (d : Wave) (ψ U : Wave → Coeff) (p : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hb : Polarized d (combine (ψ d) (U d) (2*p)) c) (x y : Coeff) :
    joint ψ U p d x y ≤ c * (mass x + mass y) := by
  rw [joint_eq]
  exact (le_abs_self _).trans (hb.charge hc x y)

theorem certificate_of_polarized
    (hp : ∀ d ∈ S, 0 ≤ γ d ∧ Polarized d (combine (ψ d) (U d) (2*p)) (γ d))
    (tail : ∀ k ∉ core, 2 * (∑ d ∈ S, γ d) ≤ 2 * p * weight k - dp)
    (matrix : ∀ f : Wave → Coeff, (∀ k ∈ core, Admissible k (f k)) →
      ∑ k ∈ core, row S core ψ U p γ f k ≤ ∑ k ∈ core, (2 * p * weight k - dp) * mass (f k)) :
    Certificate S core ψ U p dp := by
  have le (d : Wave) (hd : d ∈ S) := joint_charge d ψ U p (hp d hd).1 (hp d hd).2
  refine ⟨γ, γ, le, ?_, ?_, tail, matrix⟩ <;>
    exact fun d hd x y => by simpa only [mul_add] using le d hd x y

theorem Domain.stress_bound (h : Domain f)
    (hp : ∀ d ∈ S, 0 ≤ γ d ∧ Polarized d (ψ d) (γ d)) :
    |stress S ψ f| ≤ 2 * (∑ d ∈ S, γ d) * energy f := by
  have step (d : Wave) (hd : d ∈ S) :
      |∑' k, edge d (ψ d) (f k) (f (k+d))| ≤ γ d * (4 * energy f) := by
    have m := h.mass_sum.hasSum
    have cap := (m.add ((Equiv.addRight d).hasSum_iff.mpr m)).mul_left (γ d)
    have a := (h.edge_sum d (ψ d)).hasSum
    have bound (k : Wave) := abs_le.mp ((hp d hd).2.charge (hp d hd).1 (f k) (f (k+d)))
    have l := hasSum_le (fun k => (bound k).1) cap.neg a
    have r := hasSum_le (fun k => (bound k).2) a cap
    unfold energy
    rw [abs_le]
    constructor <;> linarith only [l,r]
  have le := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum step)
  rw [← Finset.sum_mul] at le
  rw [stress, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [le]

end
end Navier.Shear.Joint

/-- info: 'Navier.Shear.Joint.Certificate.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Certificate.bound

/-- info: 'Navier.Shear.Joint.joint_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.joint_charge

/-- info: 'Navier.Shear.Joint.certificate_of_polarized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.certificate_of_polarized

/-- info: 'Navier.Shear.Joint.Domain.stress_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Domain.stress_bound
