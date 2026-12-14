-- Generated from the checked Charon Iterator::next wrapper at src/sum.rs:465:4.
-- Option::map(f64::from_bits) preserves the Option of binary64 words.
import Max.Generated.WordExpansionSource.Funs

open Aeneas.Std Result

namespace MaxWordExpansionSource.sum.WordExpansion

def iterator_next (self : MaxWordExpansionSource.sum.WordExpansion) :
    Result (Option U64 × MaxWordExpansionSource.sum.WordExpansion) := do
  let (word, updated) ← next_bits self
  match word with
  | none => ok (none, updated)
  | some bits => ok (some bits, updated)

end MaxWordExpansionSource.sum.WordExpansion
