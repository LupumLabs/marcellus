import Max.Remeshing.RemeshingScalarAffine
import Max.Remeshing.RemeshingScalarThreeStar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-scalar two-cycle midpoint obstructions

The unsigned balance selects the possible endpoint amplitudes. The affine
contradiction retains the trace on the shared central edge at every amplitude.
-/

namespace Max.RemeshingScalarRankTwo

open RemeshingScalarAffine
open RemeshingScalarThreeStar (SpokeMatch threeStar_zero)
open RemeshingScalarCycle (det)

set_option autoImplicit false

/-- Successive face sums alternate the moment along a chain with zero outer values. -/
theorem alternating_endpoint (moment : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, moment (i + 1) = -moment i) :
    moment n = moment 0 ∨ moment n = -moment 0 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) with same | opposite
    · exact Or.inr ((step n (Nat.lt_succ_self n)).trans (congrArg Neg.neg same))
    · left
      rw [step n (Nat.lt_succ_self n), opposite, neg_neg]

/-- A zero terminal moment propagates down the degree-two joining path. -/
theorem chain_moment_eq_zero_of_start_eq_zero (moment : ℕ → ℝ) (n : ℕ)
    (start : moment 0 = 0) (step : ∀ i < n, moment (i + 1) = -moment i) : moment n = 0 := by
  rcases alternating_endpoint moment n step with same | opposite
  · exact same.trans start
  · simpa only [start, neg_zero] using opposite

/-- A nonzero reversed chain that fits the two-ray bound has a single cell. -/
theorem flipped_chain_eq_one {moment : ℕ → ℝ} {n : ℕ}
    (step : ∀ i < n, moment (i + 1) = -moment i) (active : moment 0 ≠ 0)
    (flipped : moment n = -moment 0) (short : n ≤ 2) : n = 1 := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact False.elim (active (by linarith only [flipped]))
  · rfl
  · have two : moment 2 = moment 0 := by
      rw [step 1 (by decide), step 0 (by decide), neg_neg]
    exact False.elim (active (by linarith only [flipped, two]))

/-- The nonzero source leaves only matched endpoints or a reversed pair with
zero moment on the central edge. -/
theorem theta_endpoint_cases {a b farA farB central : ℝ} (source : a ≠ 0)
    (first : a + b + central = 0) (last : farA + farB + central = 0)
    (left : farA = a ∨ farA = -a) (right : farB = b ∨ farB = -b) :
    (farA = a ∧ farB = b) ∨
      (farA = -a ∧ farB = -b ∧ b = -a ∧ central = 0) := by
  rcases left with sameA | flipA
  · exact Or.inl ⟨sameA, by linarith⟩
  rcases right with sameB | flipB
  · exact False.elim (source (by linarith))
  · exact Or.inr ⟨flipA, flipB, by linarith, by linarith⟩

/-- At a terminal star the source-free chain has already fused and has value
zero at the apex. The branch has two independent homogeneous spoke rows. -/
theorem terminal_outer_moment_eq_zero {chain branch : PlaneAffine} {p u v : ℝ × ℝ}
    (nonparallel : det (u - p) (v - p) ≠ 0)
    (apex : chain.value p = 0) (mean : branch.value p + branch.value u + branch.value v = 0)
    (midpoint : branch.midpoint p u = chain.midpoint p u)
    (first_trace : branch.trace p u = chain.trace p u)
    (second_trace : branch.trace p v = chain.trace p v) : branch.midpoint u v = 0 := by
  have same := eq_of_midpoint_and_two_traces nonparallel midpoint first_trace second_trace
  have at_apex : branch.value p = 0 := by simpa only [same] using apex
  have value := PlaneAffine.value_eq_neg_two_midpoint_of_sum_zero mean
  linarith only [value, at_apex]

/-- The fused source-free run supplies all three source vertex values through
its two shared midpoints and the zero outer moment. A nonzero load on a spoke
cannot be matched by the resulting equal gradients. -/
theorem source_fan_refuses {source chain : PlaneAffine} {p u v : ℝ × ℝ}
    (nonparallel : det (u - p) (v - p) ≠ 0)
    (apex : chain.value p = 0) (mean : source.value p + source.value u + source.value v = 0)
    (rim : source.midpoint u v = 0)
    (first_spoke : source.midpoint p u = chain.midpoint p u)
    (second_spoke : source.midpoint p v = chain.midpoint p v)
    (load : source.trace p u ≠ chain.trace p u) : False := by
  have source_apex : source.value p = 0 := by
    rw [PlaneAffine.value_eq_neg_two_midpoint_of_sum_zero mean, rim, mul_zero]
  have at_p : source.value p = chain.value p := source_apex.trans apex.symm
  unfold PlaneAffine.midpoint at first_spoke second_spoke
  have same := eq_of_three_vertex_values nonparallel at_p
    (by linarith only [at_p, first_spoke]) (by linarith only [at_p, second_spoke])
  exact load (congrArg (fun piece : PlaneAffine => piece.trace p u) same)

/-- Matching the two legs of a path matches the trace of its chord. When the
endpoint value difference is fixed, the two pieces differ by that constant. -/
theorem value_difference_of_two_traces {f g : PlaneAffine} {u p v : ℝ × ℝ}
    {difference : ℝ} (distinct : u ≠ v)
    (at_start : f.value u - g.value u = difference)
    (at_end : f.value v - g.value v = difference)
    (first_trace : f.trace u p = g.trace u p)
    (second_trace : f.trace p v = g.trace p v) :
    f.value p - g.value p = difference := by
  let shifted : PlaneAffine := ⟨f.gradient, f.offset - difference⟩
  have shift (x : ℝ × ℝ) : shifted.value x = f.value x - difference := by
    simp [shifted, PlaneAffine.value]
    ring
  have chord : shifted.trace u v = g.trace u v := by
    change f.trace u v = g.trace u v
    rw [← PlaneAffine.trace_add f u p v, ← PlaneAffine.trace_add g u p v,
      first_trace, second_trace]
  have equal : shifted = g :=
    eq_of_endpoint_values_and_trace distinct (by rw [shift]; linarith)
      (by rw [shift]; linarith) chord
  have middle := congrArg (fun piece : PlaneAffine => piece.value p) equal
  rw [shift] at middle
  linarith

/-- Endpoint and trace agreement on the central seam fuse the branch pieces.
The two matching traces to the remote piece force zero source amplitude. -/
theorem source_eq_zero_of_equal_endpoints {left right remote : PlaneAffine}
    {o p u v : ℝ × ℝ} {a b : ℝ}
    (central_distinct : o ≠ p) (ends_distinct : u ≠ v)
    (at_o : left.value o = right.value o) (at_p : left.value p = right.value p)
    (left_apex : left.value p = -2 * a) (remote_apex : remote.value p = 0)
    (left_end : left.value u = 2 * (a + b)) (right_end : right.value v = 2 * (a + b))
    (remote_start : remote.value u = 2 * b) (remote_end : remote.value v = 2 * b)
    (central_trace : left.trace o p = right.trace o p)
    (first_trace : left.trace u p = remote.trace u p)
    (second_trace : right.trace p v = remote.trace p v) : a = 0 := by
  have fusion := eq_of_endpoint_values_and_trace central_distinct at_o at_p central_trace
  have last : left.value v = 2 * (a + b) := fusion ▸ right_end
  have trace : left.trace p v = remote.trace p v := fusion ▸ second_trace
  have middle := value_difference_of_two_traces ends_distinct
    (show left.value u - remote.value u = 2 * a by linarith)
    (show left.value v - remote.value v = 2 * a by linarith) first_trace trace
  linarith

/-- A theta core with a source-free remote star has zero outer moments at the
two branch faces. The remote chain has already fused. Its two-ray size bound
applies when its first spoke is nonzero, and a single-cell chain completes
the three positively oriented cells of the remote star. -/
theorem theta_outer_moments_eq_zero {left right remote : PlaneAffine}
    {o p u v : ℝ × ℝ} (central_distinct : o ≠ p) (ends_distinct : u ≠ v)
    (left_mean : left.value p + left.value o + left.value u = 0)
    (right_mean : right.value p + right.value v + right.value o = 0)
    (remote_apex : remote.value p = 0)
    (central : SpokeMatch right left p o)
    (first_spoke : SpokeMatch left remote p u)
    (last_spoke : SpokeMatch remote right p v)
    (moment : ℕ → ℝ) (n : ℕ) (first : moment 0 = left.midpoint p u)
    (last : moment n = right.midpoint p v) (step : ∀ i < n, moment (i + 1) = -moment i)
    (ray_bound : moment 0 ≠ 0 → n ≤ 2)
    (one_cell : n = 1 → 0 < det (o - p) (u - p) ∧ 0 < det (u - p) (v - p) ∧
      0 < det (v - p) (o - p) ∧ remote.value p + remote.value u + remote.value v = 0) :
    left.midpoint o u = 0 ∧ right.midpoint o v = 0 := by
  let a := left.midpoint o u
  let b := left.midpoint p u
  let j := left.midpoint p o
  let farA := right.midpoint o v
  let farB := right.midpoint p v
  have far_b : farB = b := by
    rcases alternating_endpoint moment n step with same | flipped
    · exact last.symm.trans (same.trans first)
    by_cases zero : moment 0 = 0
    · have same : moment n = moment 0 := by simpa only [zero, neg_zero] using flipped
      exact last.symm.trans (same.trans first)
    obtain ⟨orientLeft, orientRemote, orientRight, remote_mean⟩ :=
      one_cell (flipped_chain_eq_one step zero flipped (ray_bound zero))
    have ⟨vanish, _, _⟩ := threeStar_zero orientLeft orientRemote orientRight
      central first_spoke last_spoke left_mean remote_mean right_mean
    exact False.elim (zero (by simpa [vanish, PlaneAffine.midpoint, PlaneAffine.value] using first))
  have left_balance : a + b + j = 0 := by
    dsimp [a, b, j, PlaneAffine.midpoint]
    linarith only [left_mean]
  have right_balance : farA + farB + j = 0 := by
    change right.midpoint o v + right.midpoint p v + left.midpoint p o = 0
    rw [← central.1]
    unfold PlaneAffine.midpoint
    linarith only [right_mean]
  have far_a : farA = a := by linarith only [left_balance, right_balance, far_b]
  have left_o : left.value o = -2 * b := by
    dsimp [b, PlaneAffine.midpoint]
    linarith only [left_mean]
  have right_o : right.value o = -2 * farB := by
    dsimp [farB, PlaneAffine.midpoint]
    linarith only [right_mean]
  have left_p : left.value p = -2 * a := by
    dsimp [a, PlaneAffine.midpoint]
    linarith only [left_mean]
  have right_p : right.value p = -2 * farA := by
    dsimp [farA, PlaneAffine.midpoint]
    linarith only [right_mean]
  have left_u : left.value u = -2 * j := by
    dsimp [j, PlaneAffine.midpoint]
    linarith only [left_mean]
  have right_v : right.value v = -2 * j := by
    have shared := central.1
    dsimp [j, PlaneAffine.midpoint] at shared ⊢
    linarith only [right_mean, shared]
  have remote_u : remote.value u = 2 * b := by
    have shared : remote.midpoint p u = b := first_spoke.1.symm
    unfold PlaneAffine.midpoint at shared
    linarith only [remote_apex, shared]
  have remote_v : remote.value v = 2 * b := by
    have shared : remote.midpoint p v = farB := last_spoke.1
    unfold PlaneAffine.midpoint at shared
    linarith only [remote_apex, shared, far_b]
  have central_trace : left.trace o p = right.trace o p := by
    rw [PlaneAffine.trace_swap left p o, PlaneAffine.trace_swap right p o, central.2]
  have first_trace : left.trace u p = remote.trace u p := by
    rw [PlaneAffine.trace_swap left p u, PlaneAffine.trace_swap remote p u, first_spoke.2]
  have zero := source_eq_zero_of_equal_endpoints central_distinct ends_distinct
    (by linarith only [left_o, right_o, far_b]) (by linarith only [left_p, right_p, far_a])
    left_p remote_apex (by linarith only [left_u, left_balance])
    (by linarith only [right_v, left_balance]) remote_u remote_v
    central_trace first_trace last_spoke.2.symm
  exact ⟨zero, far_a.trans zero⟩

private theorem values_of_midpoints {f : PlaneAffine} {x y z : ℝ × ℝ} {a b c : ℝ}
    (xy : f.midpoint x y = a) (yz : f.midpoint y z = b) (zx : f.midpoint z x = c) :
    f.value x = a + c - b ∧ f.value y = a + b - c ∧ f.value z = b + c - a := by
  unfold PlaneAffine.midpoint at xy yz zx
  exact ⟨by linarith only [xy, yz, zx], by linarith only [xy, yz, zx],
    by linarith only [xy, yz, zx]⟩

/-- Shared cyclic values in the order OC, OB, CP, PD, PE, OE, OP. Each equation
is an independent face sum after substituting the exterior midpoint zeros. -/
theorem six_face_moment_pattern (q : Fin 7 → ℝ)
    (obc : q 0 + q 1 = 0) (ocp : q 0 + q 2 + q 6 = 0)
    (cdp : q 2 + q 3 = 0) (pde : q 3 + q 4 = 0) (oeb : q 5 + q 1 = 0) :
    q = ![q 0, -q 0, q 2, -q 2, q 2, q 0, -q 0 - q 2] := by
  funext i
  fin_cases i
  · rfl
  · change q 1 = -q 0
    linarith only [obc]
  · rfl
  · change q 3 = -q 2
    linarith only [cdp]
  · change q 4 = q 2
    linarith only [cdp, pde]
  · change q 5 = q 0
    linarith only [obc, oeb]
  · change q 6 = -q 0 - q 2
    linarith only [ocp]

/-- The means-zero table in the six-face template forces zero source amplitude.
The four arguments are the affine pieces on OCP, CDP, PDE, and OPE. -/
theorem six_face_source_eq_zero {ocp cdp pde ope : PlaneAffine}
    {o p c d e : ℝ × ℝ} {s t : ℝ}
    (central_distinct : o ≠ p) (remote_distinct : p ≠ d) (ends_distinct : c ≠ e)
    (left : ocp.midpoint o c = s ∧ ocp.midpoint c p = t ∧ ocp.midpoint p o = -s - t)
    (farLeft : cdp.midpoint c d = 0 ∧ cdp.midpoint d p = -t ∧ cdp.midpoint p c = t)
    (farRight : pde.midpoint p d = -t ∧ pde.midpoint d e = 0 ∧ pde.midpoint e p = t)
    (right : ope.midpoint o p = -s - t ∧ ope.midpoint p e = t ∧ ope.midpoint e o = s)
    (central_trace : ocp.trace o p = ope.trace o p)
    (remote_trace : cdp.trace p d = pde.trace p d)
    (first_trace : ocp.trace c p = cdp.trace c p)
    (second_trace : ope.trace p e = pde.trace p e) : s = 0 := by
  obtain ⟨ocp_o, ocp_c, ocp_p⟩ := values_of_midpoints left.1 left.2.1 left.2.2
  obtain ⟨cdp_c, cdp_d, cdp_p⟩ := values_of_midpoints farLeft.1 farLeft.2.1 farLeft.2.2
  obtain ⟨pde_p, pde_d, pde_e⟩ := values_of_midpoints farRight.1 farRight.2.1 farRight.2.2
  obtain ⟨ope_o, ope_p, ope_e⟩ := values_of_midpoints right.1 right.2.1 right.2.2
  have remote : cdp = pde := eq_of_endpoint_values_and_trace remote_distinct
    (by linarith only [cdp_p, pde_p]) (by linarith only [cdp_d, pde_d]) remote_trace
  have far_end : cdp.value e = 2 * t := remote ▸ (show pde.value e = 2 * t by linarith only [pde_e])
  have last : ope.trace p e = cdp.trace p e := remote ▸ second_trace
  exact source_eq_zero_of_equal_endpoints central_distinct ends_distinct
    (by linarith only [ocp_o, ope_o]) (by linarith only [ocp_p, ope_p])
    (by linarith only [ocp_p]) (by linarith only [cdp_p])
    (by linarith only [ocp_c]) (by linarith only [ope_e])
    (by linarith only [cdp_c]) far_end central_trace first_trace last

end Max.RemeshingScalarRankTwo

/-- info: 'Max.RemeshingScalarRankTwo.theta_outer_moments_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankTwo.theta_outer_moments_eq_zero

/-- info: 'Max.RemeshingScalarRankTwo.terminal_outer_moment_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankTwo.terminal_outer_moment_eq_zero

/-- info: 'Max.RemeshingScalarRankTwo.source_fan_refuses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankTwo.source_fan_refuses

/-- info: 'Max.RemeshingScalarRankTwo.six_face_source_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarRankTwo.six_face_source_eq_zero
