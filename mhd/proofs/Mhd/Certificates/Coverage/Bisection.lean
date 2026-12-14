import Mhd.Certificates.Arithmetic.Enclosure
import Mathlib.Tactic.Linarith

/-! Closed midpoint subdivision. The supplied tree fixes the work at each
level. Exhausting the depth limit never certifies exclusion. -/

namespace Mhd.Certificates

def Band.left (a : Band) : Band := ⟨2*a.lo, a.lo+a.hi, 2*a.den⟩
def Band.right (a : Band) : Band := ⟨a.lo+a.hi, 2*a.hi, 2*a.den⟩

theorem Band.Holds.bisect {a : Band} {x : ℝ} (h : a.Holds x) :
    a.left.Holds x ∨ a.right.Holds x := by
  have hd := h.pos
  have hp : 0 < (2:ℝ)*a.den := mul_pos (by norm_num) hd
  have hl := (div_le_iff₀ hd).mp h.bounds.lo
  have hu := (le_div_iff₀ hd).mp h.bounds.hi
  simp only [Band.left, Band.right]
  rcases le_total (x * (2 * a.den)) ((a.lo:ℝ) + a.hi) with he | he
  · left
    refine ⟨by push_cast; exact hp, ?_⟩
    push_cast
    exact ⟨(div_le_iff₀ hp).mpr (by linarith only [hl]), (le_div_iff₀ hp).mpr he⟩
  · right
    refine ⟨by push_cast; exact hp, ?_⟩
    push_cast
    exact ⟨(div_le_iff₀ hp).mpr he, (le_div_iff₀ hp).mpr (by linarith only [hu])⟩

inductive Subdivision where
  | leaf
  | split (left right : Subdivision)

inductive Verdict where
  | certified
  | rejected
  | inconclusive
  deriving DecidableEq, Repr

namespace Subdivision

/-- A false leaf test means that this enclosure did not establish the claim. -/
def check (test : Band → Bool) : ℕ → Band → Subdivision → Bool
  | _, a, .leaf => test a
  | 0, _, .split _ _ => false
  | n+1, a, .split l r => check test n a.left l && check test n a.right r

def replay (test : Band → Bool) (depth : ℕ) (a : Band) (tree : Subdivision) : Verdict :=
  if !a.valid then .rejected
  else if check test depth a tree then .certified else .inconclusive

variable {test : Band → Bool} {P : ℝ → Prop} {depth : ℕ} {a : Band} {tree : Subdivision}

theorem sound (leaf_sound : ∀ (b : Band) x, b.Holds x → test b = true → P x)
    (ok : replay test depth a tree = .certified) {x : ℝ} (hx : a.Holds x) : P x := by
  have h : check test depth a tree = true := by simpa [replay, hx.valid] using ok
  clear ok
  induction tree generalizing depth a with
  | leaf => exact leaf_sound a x hx (by simpa [check] using h)
  | split l r ihl ihr =>
    cases depth with
    | zero => simp [check] at h
    | succ n =>
      rw [check, Bool.and_eq_true] at h
      exact hx.bisect.elim (fun hl => ihl hl h.1) (fun hr => ihr hr h.2)

end Subdivision
end Mhd.Certificates
