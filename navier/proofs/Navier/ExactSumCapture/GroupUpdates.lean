import Navier.ExactSumCapture.GroupGrid

/-! Mixed worker updates. A direct product, a velocity sample and a
scaled partial may occur in the same reduction tree. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

open Navier.SourceProofs.Word (exponent)

/-- A single update has its own bound, independent of the destination. -/
structure Increment where
  value : ℝ
  apply : Acc → Result Acc
  size : |value| ≤ 2^4160
  adds : ∀ dst, Good dst → Room (amount dst + value * 2^4352) →
    apply dst ⦃ r => Good r ∧ amount r = amount dst + value * 2^4352 ⦄

namespace Increment

private theorem units_size {x : ℝ} (bound : |x| ≤ 2^4160) : |x * 2^4352| ≤ 2^8512 := by
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^4352)]
  exact (mul_le_mul_of_nonneg_right bound (by positivity : (0:ℝ) ≤ 2^4352)).trans
    (by rw [← pow_add])

private theorem inserted {dst r : Acc} {z : ℤ} {v : ℝ} (canon : Canonical r.2 r.1)
    (eq : integer r = integer dst + z) (real : (z : ℝ) / 2^4352 = v)
    (room : Room (amount dst + v * 2^4352)) :
    Good r ∧ amount r = amount dst + v * 2^4352 := by
  have value : amount r = amount dst + v * 2^4352 := by
    change (integer r : ℝ) = (integer dst : ℝ) + _
    rw [eq, Int.cast_add, (div_eq_iff (by positivity : (2:ℝ)^4352 ≠ 0)).mp real]
  rw [← value] at room
  exact ⟨⟨canon, (guard_iff _ _ canon).mpr ((room_iff _).mp room)⟩, value⟩

def word (x : U64) (h : exponent x < 2047) : Increment where
  value := realValue x
  apply dst := kulisch.add_bits dst.2 dst.1 x
  size := (real_bound x h).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  adds dst good room := by
    obtain ⟨r, run, canon, eq⟩ := spec_imp_exists (add_bits_spec _ _ x good h)
    rw [run, spec_ok]
    exact inserted (dst := dst) canon eq (units_real x) room

def triple (a b c : U64) (ha : exponent a < 2047) (hb : exponent b < 2047)
    (hc : exponent c < 2047) : Increment where
  value := realValue a * realValue b * realValue c
  apply dst := (Contribution.triple a b c).add dst.2 dst.1
  size := by
    rw [abs_mul]
    apply (mul_le_mul (scale_bound _ _ ha hb) (real_bound c hc) (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  adds dst good room := by
    obtain ⟨r, run, canon, eq, repr⟩ := spec_imp_exists
      ((Contribution.triple a b c).add_spec _ _ good ⟨ha, hb, hc⟩)
    rw [run, spec_ok]
    exact inserted (dst := dst) canon eq repr room

def scaled (a b : U64) (ha : exponent a < 2047) (hb : exponent b < 2047)
    {source : Result Acc} {x : ℝ} (src : Represents source x) (margin : Margin a b x)
    (bound : |realValue a * realValue b * x| ≤ 2^4160) : Increment where
  value := realValue a * realValue b * x
  apply dst := do
    let p ← source
    scaleAdd a b p dst
  size := bound
  adds dst good room := by
    obtain ⟨p, call, valid, eq⟩ := spec_imp_exists src
    have repr : realValue a * realValue b * x * 2^4352 = realValue a * realValue b * amount p := by
      rw [mul_assoc, ← (div_eq_iff (by positivity : (2:ℝ)^4352 ≠ 0)).mp eq]
    have fits := Work.budget (n := 1) (by decide) (by simpa using units_size bound :
      |realValue a * realValue b * x * 2^4352| ≤ ((1:ℕ) : ℝ) * 2^8512)
    rw [repr] at fits room
    simp only [call, bind_tc_ok, repr]
    exact scale_group a b p dst ha hb valid good (eq.symm ▸ margin) fits room

/-- A source made from at most two binary64 factors fits at any scale. -/
def rescale (a b : U64) (ha : exponent a < 2047) (hb : exponent b < 2047)
    {source : Result Acc} {x : ℝ} {m n : ℕ} (src : Represents source x)
    (grid : OnGrid m x) (size : |x| ≤ 2^n) (low : m ≤ 2176) (high : n < 2112) : Increment :=
  scaled a b ha hb src (Margin.general grid size low (by omega)) (by
    rw [abs_mul]
    apply (mul_le_mul (scale_bound a b ha hb) size (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega))

theorem next (i : Increment) (dst : Acc) (ok : Good dst) {n : ℕ}
    (count : n + 1 < 2^64) (bound : |amount dst| ≤ (n : ℝ) * 2^8512) :
    i.apply dst ⦃ r => Good r ∧ |amount r| ≤ ((n + 1 : ℕ) : ℝ) * 2^8512 ∧
      amount r / 2^4352 = amount dst / 2^4352 + i.value ⦄ := by
  have size : |amount dst + i.value * 2^4352| ≤ ((n + 1 : ℕ) : ℝ) * 2^8512 := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add bound (units_size i.size))
  obtain ⟨r, call, good, eq⟩ := spec_imp_exists (i.adds dst ok (Work.budget count size))
  rw [call, spec_ok, eq, add_div, mul_div_cancel_right₀ _ (by positivity)]
  exact ⟨good, size, rfl⟩

end Increment

/-- Each slab appends its updates to the worker it ran on. -/
inductive Execution : List Increment → Result Acc → Prop
  | start : Execution [] (ok (empty, zeroWords))
  | add {xs p} (prior : Execution xs p) (i : Increment) :
      Execution (xs ++ [i]) (p >>= i.apply)
  | merge {xs ys p q} (left : Execution xs p) (right : Execution ys q) :
      Execution (xs ++ ys) (do
        let x ← p
        let y ← q
        kulisch.merge x.2 x.1 y.2 y.1 false)

namespace Execution

theorem compute {xs p} (h : Execution xs p) (count : xs.length < 2^64) :
    p ⦃ r => Good r ∧ |amount r| ≤ (xs.length : ℝ) * 2^8512 ∧
      amount r / 2^4352 = (xs.map Increment.value).sum ⦄ := by
  induction h with
  | start =>
    rw [spec_ok]
    exact ⟨initial, by simp [amount, empty_value initial.1]⟩
  | add _ i ih =>
    rw [List.length_append, List.length_singleton] at count
    obtain ⟨r, run, ok, size, eq⟩ := spec_imp_exists (ih (by omega))
    have update := i.next r ok count size
    rw [eq] at update
    simpa only [run, bind_tc_ok, List.length_append, List.length_singleton, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton] using update
  | @merge xs ys p q _ _ ihp ihq =>
    rw [List.length_append] at count
    obtain ⟨x, left, gx, bx, ex⟩ := spec_imp_exists (ihp (by omega))
    obtain ⟨y, right, gy, by', ey⟩ := spec_imp_exists (ihq (by omega))
    have cost : |amount x + amount y| ≤ ((xs.length + ys.length : ℕ) : ℝ) * 2^8512 := by
      rw [Nat.cast_add, add_mul]
      exact (abs_add_le _ _).trans (add_le_add bx by')
    obtain ⟨r, call, ok, eq⟩ := spec_imp_exists (merge_amount x y gx gy (Work.budget count cost))
    simp only [sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at eq
    simp only [left, right, bind_tc_ok, call, spec_ok, List.length_append, eq, add_div, ex, ey,
      List.map_append, List.sum_append]
    exact ⟨ok, cost, trivial⟩

theorem represents {xs p} (h : Execution xs p) (count : xs.length < 2^64) :
    Represents p (xs.map Increment.value).sum := by
  obtain ⟨r, run, good, _, eq⟩ := spec_imp_exists (h.compute count)
  rw [Represents, run, spec_ok]
  exact ⟨good, eq⟩

def serial (xs : List Increment) : Result Acc :=
  xs.foldl (fun (p : Result Acc) (i : Increment) => p >>= i.apply) (ok (empty, zeroWords))

theorem serial_spec (xs : List Increment) : Execution xs (serial xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact start
  | append_singleton xs i ih =>
    simpa only [serial, List.foldl_append, List.foldl_cons, List.foldl_nil] using ih.add i

end Execution
end Worker

/-- info: 'Navier.ExactSumCapture.Worker.Increment.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Increment.next

/-- info: 'Navier.ExactSumCapture.Worker.Execution.compute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Execution.compute

/-- info: 'Navier.ExactSumCapture.Worker.Execution.serial_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Execution.serial_spec

end
end Navier.ExactSumCapture
