import Max.Remeshing.RemeshingWriteHalo
import Mathlib.Data.Fin.VecNotation

/-! The complete signed edge coordinates of one boundary midpoint split. -/

namespace Max.RemeshingWhitneyBoundarySplit

open RemeshingWriteHalo (DetailCoordinates)

set_option autoImplicit false

variable {K U : Type*} [Field K]

abbrev Coarse (K U : Type*) := Option U → K
abbrev Fine (K U : Type*) := U ⊕ Fin 3 → K
abbrev Details (K : Type*) := Fin 2 → K

/-- Fine special edges are the tail subedge, head subedge, and median, all
oriented toward the midpoint. `none` is the bisected coarse edge. -/
def oldEdge : Fine K U →ₗ[K] Coarse K U :=
  LinearMap.pi fun
    | none => LinearMap.proj (.inr 0 : U ⊕ Fin 3) - LinearMap.proj (.inr 1)
    | some e => LinearMap.proj (.inl e)

/-- The median functional supplies its signed Whitney injection row. -/
def inject (median : Coarse K U →ₗ[K] K) : Coarse K U →ₗ[K] Fine K U :=
  LinearMap.pi (Sum.elim (fun e => LinearMap.proj (some e))
    ![(1 / 2 : K) • LinearMap.proj none, (-1 / 2 : K) • LinearMap.proj none, median])

def insertDetail : Details K →ₗ[K] Fine K U :=
  LinearMap.pi (Sum.elim (fun _ => 0) ![LinearMap.proj 1, LinearMap.proj 1, LinearMap.proj 0])

def extractDetail (median : Coarse K U →ₗ[K] K) : Fine K U →ₗ[K] Details K :=
  LinearMap.pi ![LinearMap.proj (.inr 2) - median.comp oldEdge,
    (1 / 2 : K) • (LinearMap.proj (.inr 0) + LinearMap.proj (.inr 1))]

private theorem old_none (x : Fine K U) : oldEdge x none = x (.inr 0) - x (.inr 1) := rfl

private theorem injection_tail (median : Coarse K U →ₗ[K] K) (x : Coarse K U) :
    inject median x (.inr 0) = (1 / 2 : K) * x none := rfl

private theorem injection_head (median : Coarse K U →ₗ[K] K) (x : Coarse K U) :
    inject median x (.inr 1) = (-1 / 2 : K) * x none := rfl

private theorem injection_median (median : Coarse K U →ₗ[K] K) (x : Coarse K U) :
    inject median x (.inr 2) = median x := rfl

private theorem split_zero_detail : oldEdge.comp (insertDetail : Details K →ₗ[K] Fine K U) = 0 := by
  apply LinearMap.ext
  intro d
  funext e
  cases e with
  | none =>
    change d 1 - d 1 = 0
    exact sub_self _
  | some e => rfl

variable [CharZero K]

private theorem split_reproduces (median : Coarse K U →ₗ[K] K) :
    oldEdge.comp (inject median) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext e
  cases e with
  | none =>
    change oldEdge (inject median x) none = x none
    rw [old_none, injection_tail, injection_head]
    ring
  | some e => rfl

/-- Both detail columns and the coarse edge row reconstruct every fine field. -/
theorem detailCoordinates (median : Coarse K U →ₗ[K] K) :
    DetailCoordinates (inject median) oldEdge insertDetail (extractDetail median) := by
  refine ⟨split_reproduces median, split_zero_detail, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    funext k
    fin_cases k
    · change inject median x (.inr 2) - median (oldEdge (inject median x)) = 0
      have coarse : oldEdge (inject median x) = x := LinearMap.congr_fun (split_reproduces median) x
      rw [injection_median, coarse, sub_self]
    · change (1 / 2 : K) * (inject median x (.inr 0) + inject median x (.inr 1)) = 0
      rw [injection_tail, injection_head]
      ring
  · apply LinearMap.ext
    intro d
    funext k
    fin_cases k
    · change d 0 - median (oldEdge (insertDetail d)) = d 0
      have coarse : oldEdge (insertDetail d) = (0 : Coarse K U) :=
        LinearMap.congr_fun split_zero_detail d
      rw [coarse, map_zero, sub_zero]
    · change (1 / 2 : K) * (d 1 + d 1) = d 1
      ring
  · apply LinearMap.ext
    intro x
    funext e
    cases e with
    | inl e =>
      change x (.inl e) + 0 = x (.inl e)
      exact add_zero _
    | inr k =>
      fin_cases k
      · change inject median (oldEdge x) (.inr 0) + (1 / 2 : K) * (x (.inr 0) + x (.inr 1)) =
          x (.inr 0)
        rw [injection_tail, old_none]
        ring
      · change inject median (oldEdge x) (.inr 1) + (1 / 2 : K) * (x (.inr 0) + x (.inr 1)) =
          x (.inr 1)
        rw [injection_head, old_none]
        ring
      · change inject median (oldEdge x) (.inr 2) +
          (x (.inr 2) - median (oldEdge x)) = x (.inr 2)
        rw [injection_median]
        ring

omit [CharZero K] in
/-- The incident children contribute opposite median signs and preserve
the signed old edge sum on the parent. -/
theorem split_circulation (tail head median left right sign : K) :
    (sign * tail + left + median) + (-sign * head + right - median) =
      sign * (tail - head) + left + right := by ring

/-- Equal child areas and inherited magnetic material make the signed flux sum
the mass adjoint of parent flux divided equally between the children. -/
theorem split_flux_adjoint (weight parent left right : K) :
    (2 * weight) * (parent / 2) * left + (2 * weight) * (parent / 2) * right =
      weight * parent * (left + right) := by ring

end Max.RemeshingWhitneyBoundarySplit

/-- info: 'Max.RemeshingWhitneyBoundarySplit.detailCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyBoundarySplit.detailCoordinates
