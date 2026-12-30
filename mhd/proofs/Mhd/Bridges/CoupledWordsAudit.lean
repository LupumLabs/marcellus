import Mhd.Bridges.CoupledResidual

/-! Axiom checks for NativeCt quantization from finite binary64 source words. -/

/-- info: 'Mhd.CoupledRounding.nearest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.nearest_spec

/-- info: 'Mhd.CoupledRounding.Cell.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.Cell.scale

/-- info: 'Mhd.CoupledRounding.Cell.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.Cell.fits

/-- info: 'Mhd.CoupledRounding.too_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.too_large

/-- info: 'Mhd.CoupledRounding.too_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.too_small

/-- info: 'Mhd.CoupledRounding.quantize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.quantize_spec

/-- info: 'Mhd.CoupledRounding.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.source

/-- info: 'Mhd.CoupledRounding.from_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.from_words

/-- info: 'Mhd.CoupledRounding.residual_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.residual_spec

/-- info: 'Mhd.CoupledRounding.residual_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.residual_value

/-- info: 'Mhd.CoupledRounding.reported_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.CoupledRounding.reported_bits
