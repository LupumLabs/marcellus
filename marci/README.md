# MarCI

`marci` is an internal integration crate that wires Marcellus-specific
ecosystem workflows (`max`, `navier`, `mhd`) onto [`merci`](https://github.com/LupumLabs/merci).

It works against both a sibling-checkout layout (`~/max`, `~/navier`, `~/mhd`)
and the unified `marcellus` monorepo layout (`marcellus/{max,navier,mhd}`),
expecting a sibling `merci` checkout (`../merci` standalone, or `../../merci`
when nested inside `marcellus/marci`).

## Commands

```sh
marci status                              # inventory of components, captures, and verify suites
marci coherence                           # verify AGPL-3.0-only licensing and Charon/Aeneas pin alignment
marci hygiene                             # run merci hygiene with per-component Marcellus policies
marci verify mhd default --skip-lean      # run merci verify suites for a component
marci capture max --all                   # run merci capture checks for a component
```

Pass `--root DIR`, `--component max|navier|mhd` (repeatable), or `--json` on
any command.

## License

Licensed under `AGPL-3.0-only`. See [LICENSE](https://github.com/LupumLabs/marcellus/blob/main/marci/LICENSE).
