# Cubic corners

This inquiry corrects Probe 3.3, leaving its files and reports unchanged.
It studies the corner polynomial with a negative unit pole and determines which
background jets occur as the exact first three derivatives of physical potentials.
The cubic model allows a maximum but excludes simultaneous maxima on opposite
sides of the axis. This leaves S1 open for general physical charges.

| File | Status and endpoints |
| --- | --- |
| `Local.lean` | Library exports `nondegenerate_iff` and `strict_of_hess_neg` |
| `Cubic.lean` | Lean proved, `poly_deriv`, `poly_hess`, `model_deriv`, `model_hess` |
| `Family.lean` | Lean proved, `counterexample`, `max_iff`, `no_background_max`, `not_C1` |
| `Ellipse.lean` | Lean proved, `max_iff`, `planted_max_iff`, `interior` |
| `Radial.lean` | Lean proved, `angular` and `nonnegative` for the two-point radial expression |
| `Opposite.lean` | Lean proved, `no_pair`, `same_side` and `no_opposite` |
| `Taylor.lean` | Lean proved, `jet_poly`, `recover`, `jet_atom`, `jet_potential` |
| `Moments.lean` | Lean proved, `axis_sum`, `flank_sum`, `append_inj`, `append_ne` |
| `Physical.lean` | Lean proved, `on_axis`, `off_axis`, `classification`, `family_iff` |
| `Sampling.lean` | Float estimate of the cubic search yield, no input records |
| `reports/Correction.txt` | Exact correction, numerical audit and limits, as written |
| `reports/Opposite.txt` | Two-point derivation and coefficient tables, as written |
| `reports/Physical.txt` | Exact physical source construction and limits, as written |

The first nine files have also been independently reviewed. See
`../Campaign/reports/CornerReview.txt`. The numerical evidence is separate.

The generic tests in Local moved to the [library](../../../Local.lean) in
`4311ef5e`. The original names remain available in the Corner.Local namespace.

## Reproduce the proofs

From the checkout root with the two external volumes mounted and the AGENTS.md
environment exported, run in a shell with the pinned Lean toolchain.

```sh
cd proofs
W=$(mktemp -d "$TMPDIR/max.XXXXXXXX")
L=$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin
M=Max/Hypotheses/PolyMax/Scratch/Maxima
P=$M/Probe
C=$M/Corner
export LEAN_PATH="$W/olean:$(lake env printenv LEAN_PATH)"
E=Max/Hypotheses/Electrostatics
mkdir -p "$W/olean/$C" "$W/olean/$E"
B=Max/Hypotheses/PolyMax
"$L/lean" -DwarningAsError=true -o "$W/olean/$B/Local.olean" "$B/Local.lean" || exit 1
for f in Coulomb Kelvin; do
  "$L/lean" -DwarningAsError=true -o "$W/olean/$E/$f.olean" "$E/$f.lean" || exit 1
done
N=Max.Hypotheses.PolyMax.Scratch.Maxima.Corner
: > "$W/Audit.lean"
awk -v pre="Max.Hypotheses.PolyMax.Local." '/^theorem / {print "#print axioms " pre $2}' \
  "$B/Local.lean" > "$W/Names"
for f in Local Cubic Family Ellipse Radial Opposite Taylor Moments Physical; do
  "$L/lean" -DwarningAsError=true -o "$W/olean/$C/$f.olean" "$C/$f.lean" || exit 1
  echo "import $N.$f" >> "$W/Audit.lean"
  awk -v pre="$N.$f." '/^theorem / {print "#print axioms " pre $2}' "$C/$f.lean" >> "$W/Names"
done
cat "$W/Names" >> "$W/Audit.lean"
"$L/lean" -DwarningAsError=true "$W/Audit.lean"
```

## Reproduce the numerical checks

Use the same shell. The first command pair runs the independent verifier on its
known planted case and on a random ensemble with the linear coefficients solved
at a proposed stationary point. The second pair estimates the mean count per
random cubic in each original box by the change of variables in the report.

```sh
"$L/lean" -DwarningAsError=true -c "$W/Check.c" "$P/CheckCorner.lean"
"$L/leanc" -O2 "$W/Check.c" -o "$W/Check"
"$W/Check" ex
"$W/Check" plant 100000 20261220 0.9 0 3
"$L/lean" -DwarningAsError=true -c "$W/Sampling.c" "$C/Sampling.lean"
"$L/leanc" -O2 "$W/Sampling.c" -o "$W/Sampling"
"$W/Sampling" 1000000 20261220
"$W/Sampling" 10000000 60798
```

For the original Newton detector, replace only the entry point in a temporary copy
of the checked-in Probe program. The output gives b, t, the jet, the background
maxima found and the model maxima found.

```sh
sed '/^def main /,$d' "$P/Probe.lean" > "$W/Replay.lean"
cat >> "$W/Replay.lean" <<'LEAN'
def main (_ : List String) : IO Unit := do
  for (b, t) in [(3.0, 1.0), (3.0, 1.25), (3.0, 1.75), (2.5, 1.25)] do
    let p : Pit := { c := #[1.0, 0.0, -1.5, 0.0], h := #[-2.0, b, t],
                     l := #[1.5 - b, -(t + 1.0)] }
    IO.println (b, t, pitJet p 1.0 0.0 1.0, pitMaxima p 0.0 50.0, pitMaxima p 1.0 20.0)
LEAN
"$L/lean" -R "$W" -DwarningAsError=true -c "$W/Replay.c" "$W/Replay.lean"
"$L/leanc" -O2 "$W/Replay.c" -o "$W/Replay"
"$W/Replay"
```
