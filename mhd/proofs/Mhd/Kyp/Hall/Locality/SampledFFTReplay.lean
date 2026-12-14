import Mhd.Kyp.Hall.Locality.SampledFFT

/-! Large-grid specialization. Any accepted byte string suffices. -/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled.LargeGrid

def halfSize : ℕ := 2^20
def degree : ℕ := 772451
def byteCount : ℕ := 8 * (halfSize+2)

private def coefficient (raw : ByteArray) (i : ℕ) (hi : 8*(i+1) ≤ raw.size) : ℤ :=
  let word := (8 : ℕ).fold (fun j _ (w : UInt64) =>
    (w <<< 8) ||| (raw[8*i + (7-j)]'(by omega)).toUInt64) (0 : UInt64)
  word.toInt64.toInt

/-- Signed little-endian 64-bit coefficients, primal first. -/
def check (raw : ByteArray) : Bool :=
  if h : raw.size = byteCount then
    have hd : degree ≤ halfSize := by decide
    let p := Array.ofFn fun i : Fin (degree+1) =>
      coefficient raw i (by rw [h]; unfold byteCount; omega)
    let q := Array.ofFn fun i : Fin (halfSize-degree+1) =>
      coefficient raw (degree+1+i.val) (by rw [h]; unfold byteCount; omega)
    checkFFT halfSize degree (2^128) p q
  else false

theorem sound {raw : ByteArray} (h : check raw = true) :
    scalarDegree 2097152 = 772451 ∧
      0.7366657257080078125 ≤ fraction ∧ fraction ≤ 0.736667156219482421875 := by
  unfold check at h
  split at h
  · obtain ⟨hd,hl,hu⟩ := degree_fraction_of_fft h
    refine ⟨hd,le_trans ?_ hl,le_trans hu ?_⟩ <;> norm_num [halfSize,degree]
  contradiction

private theorem signed_words :
    let raw := ByteArray.mk #[1,2,0,0,0,0,0,0,255,255,255,255,255,255,255,255]
    coefficient raw 0 (by decide) = 513 ∧ coefficient raw 1 (by decide) = -1 := by decide +kernel

end Mhd.Kyp.Hall.Model.Cycle.Sampled.LargeGrid
