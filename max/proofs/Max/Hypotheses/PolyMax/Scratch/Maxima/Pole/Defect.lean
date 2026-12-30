import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Cycles
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectForm
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.DefectWall

/-! # Cycle inequalities for actual maxima of one Coulomb potential

Choose a set of near labels. All other unmarked charges must be nonnegative,
and only those with positive strength need to be below or on the marked line.
The strict inequality comes from the base maximum, so it requires no open-side
source in the far set. The empty near set gives uniqueness in the upper half-plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Defect

open Electrostatics Challenge Offplane.Side Finset DefectBasic DefectForm
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n} {v e : Space} {b : ℝ}
  {S : Finset (Fin n)}

/-- All nonzero unmarked charges outside S are positive and on the closed far side. -/
def FarOutside (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space)
    (S : Finset (Fin n)) : Prop :=
  ∀ j ∉ S, j ≠ k → j ≠ l → 0 ≤ q j ∧ (0 < q j → ⟪e, p j - p k⟫ ≤ 0)

/-- The level at a candidate for the original strengths, including both marked charges. -/
def value (q : Fin n → ℝ) (A : Node p k l v e) : ℝ := potential q p A.x

/-- Weighted sum over any group of sources, with the marked entries zeroed. -/
def part (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (S : Finset (Fin n))
    (g : Space → ℝ) : ℝ :=
  ∑ j ∈ S, charges q k l 0 j * g (p j)

private theorem split_part (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n)
    (S : Finset (Fin n)) (g : Space → ℝ) :
    (∑ j, charges q k l 0 j * g (p j)) = part p q k l Sᶜ g + part p q k l S g := by
  rw [add_comm]
  exact (S.sum_add_sum_compl _).symm

/-- Stationarity at A turns the full tangent gap into the drop of the actual level.
No stationarity at the second point is used in this identity. -/
theorem level_eq (f : Frame p k l v e b) (A B : Node p k l v e)
    (eq : A.x ∈ equilibria q p) :
    (∑ j, charges q k l 0 j * defect p k l (p j) A.x B.x) = value q A - value q B := by
  let c := charge p q k l e A.z
  have lift (X : Node p k l v e) :
      value q X = pot p q k l e X.z - c.1 / dist X.x (p k) - c.2 / dist X.x (p l) := by
    have h := potential_charges (p := p) (q := q) (index_ne f.distinct) c X.x
    rw [show charges q k l c = q from balanced f A eq] at h
    exact h
  rw [lift A, lift B]
  unfold Node.x
  rw [← defect_sum]
  simp only [c, chart, Offplane.Line.dot, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The far measure satisfies the support certificate, including axial sites. -/
theorem far_certificate (f : Frame p k l v e b) (A B : Node p k l v e)
    (hf : FarOutside p q k l e S) :
    part p q k l Sᶜ (first A B) + part p q k l Sᶜ (second A B) ≤
      part p q k l Sᶜ (fun s => defect p k l s A.x B.x) := by
  unfold part
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  by_cases jk : j = k
  · simp [jk, charges_left (index_ne f.distinct)]
  by_cases jl : j = l
  · simp [jl, charges_right]
  obtain ⟨hq, side⟩ := hf j (mem_compl.mp hj) jk jl
  rw [charges_other jk jl, ← mul_add]
  rcases hq.eq_or_lt with z | pos
  · simp [← z]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have h := DefectWall.far f A B (side pos)
  rwa [psi, sub_nonneg, le_sub_iff_add_le, add_comm] at h

/-- The strict directed comparison with any set of near sources. The algebra
is Chain.level_step_strict. The positive base pairing makes the far bound
strict after replacing the far base pairing by the negative near base pairing. -/
theorem strict_drop (f : Frame p k l v e b) (A B : Node p k l v e)
    (hf : FarOutside p q k l e S) (ha : Ridge.Maximum p q v b A.x)
    (hb : Ridge.Maximum p q v b B.x) (ne : A.x ≠ B.x) :
    part p q k l S (psi A B) < value q A - value q B := by
  let D (s : Space) := defect p k l s A.x B.x
  let F := part p q k l Sᶜ
  let N := part p q k l S
  have full : F D + N D = value q A - value q B :=
    (split_part p q k l S D).symm.trans (level_eq f A B ha.1)
  have firstStrict : 0 < F (first A B) + N (first A B) :=
    (first_pos f A B ha ne).trans_eq (split_part p q k l S _)
  have secondWeak : 0 ≤ F (second A B) + N (second A B) :=
    (second_nonneg f A B hb).trans_eq (split_part p q k l S _)
  have far : F (first A B) + F (second A B) ≤ F D := far_certificate f A B hf
  have strict : -N (first A B) + F (second A B) < F D := by linarith only [firstStrict, far]
  have step := Chain.level_step_strict strict (neg_add_cancel (N (first A B))).symm
    (rfl : F (second A B) + N (second A B) = _) le_rfl secondWeak full
  simpa only [part, psi, mul_sub, sum_sub_distrib, N, D] using step

/-- Strictly above a closed far support there is at most one actual maximum.
The marked strengths are arbitrary. Extra zero labels may lie anywhere. -/
theorem empty_near (f : Frame p k l v e b)
    (hq : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j ∧ (0 < q j → ⟪e, p j - p k⟫ ≤ 0)) :
    {x ∈ {x | 0 < ⟪e, x - p k⟫} | Ridge.Maximum p q v b x}.Subsingleton := by
  rintro x ⟨ax, hx⟩ y ⟨ay, hy⟩
  obtain ⟨A, rfl⟩ := exists_node f hx.2.1 ax
  obtain ⟨B, rfl⟩ := exists_node f hy.2.1 ay
  by_contra ne
  have hf : FarOutside p q k l e ∅ := fun j _ => hq j
  have ab := strict_drop f A B hf hx hy ne
  have ba := strict_drop f B A hf hy hx (Ne.symm ne)
  simp only [part, sum_empty] at ab ba
  linarith

/-- With one near source the directed comparison uses its strength and its
geometric Ψ at the two maxima. -/
theorem one_near (f : Frame p k l v e b) (A B : Node p k l v e)
    {m : Fin n} (mk : m ≠ k) (ml : m ≠ l) (hf : FarOutside p q k l e {m})
    (ha : Ridge.Maximum p q v b A.x) (hb : Ridge.Maximum p q v b B.x) (ne : A.x ≠ B.x) :
    q m * psi A B (p m) < value q A - value q B := by
  simpa only [part, sum_singleton, charges_other mk ml] using strict_drop f A B hf ha hb ne

/-- The five strict cycle conditions are necessary for any three distinct maxima
in one half-plane with a single near label. Their levels are the actual potential values. -/
theorem five_near (f : Frame p k l v e b) (X : Fin 3 → Node p k l v e)
    {m : Fin n} (mk : m ≠ k) (ml : m ≠ l) (hf : FarOutside p q k l e {m})
    (hX : ∀ i, Ridge.Maximum p q v b (X i).x) (inj : Function.Injective fun i => (X i).x) :
    Cycles.FiveStrict (fun i j => q m * psi (X i) (X j) (p m)) := by
  apply Cycles.strict_iff.mp
  exact ⟨fun i => value q (X i), fun i j ne =>
    one_near f _ _ mk ml hf (hX i) (hX j) (inj.ne ne)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Defect
