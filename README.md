# Can a Fixed Future Look Like Chance? The Lean 4 proofs

[![Build](https://github.com/BartlettCJ/rare-histories-lean/actions/workflows/build.yml/badge.svg)](https://github.com/BartlettCJ/rare-histories-lean/actions/workflows/build.yml)

This repository is the formal proof that accompanies the paper

> Chris Bartlett, *Can a Fixed Future Look Like Chance? Rare Histories and the Price of Memory on a Finite Cycle*, working paper, version 1.039.
> DOI [10.5281/zenodo.25757900](https://doi.org/10.5281/zenodo.25757900).

Every numbered result of the paper, Theorems 1, 2 and 4 to 7 and Lemma 3, is proved here. The files are the `lean/`
folder of the archive on the paper's Zenodo record. This README is the archive's own, with this preface added.

## Building from this repository

Install the Lean version named in `lean-toolchain` (for example with `elan`), then run `lake exe cache get` to fetch
mathlib's compiled files at the commits fixed in `lake-manifest.json`, and `lake build`. The build prints the axioms of
the audited declarations; `axioms.txt` records them. GitHub runs the same build on every push.

## The archive's README

Lean proofs for the working paper by Chris Bartlett, version 1.039, DOI 10.5281/zenodo.25757900.

The file RareHistories.lean contains the verified source with mathlib imports.
Lean 4.19.0 and mathlib at revision c44e0c8ee63ca166450922a373c7409c5d26b00b are required.
The file lake-manifest.json fixes the commits of mathlib's own dependencies.
`lake build` fetches and builds them. With those dependencies available, the direct check
from this directory is

    lake env lean -j1 -DwarningAsError=true RareHistories.lean

The original local check used the same compiler options and a pre-existing
mathlib cache through LEAN_PATH. The file axioms.txt records 402
selected declaration reports. SHA256SUMS gives the digest of each file here.

## Finding the results

Search the source for the short theorem names. All are in Observer or one
of its subnamespaces. The file contains the proof bodies and audit queries.

* theorem1_nonuniform, uniform_floor, theorem1_uniform give the optimum.
* lower and attain give the simultaneous finite tree optimum.
* orbit_converse and strict_orbit give the rare past.
* calibrated_limit, information_clt and theorem4 give the Gaussian results.
* Source.gaussian_liminf, Source.exact_order and Source.integral_bound give
  the general lower bound, positive order and both integral forms.
* explicit_gap and Numbers.gap_digits cover the two-word lower bound.
* Lattice.closed and Lattice.large cover the binary family for all t > 1.
* Janus.floor gives the interval for the critical floor. Janus.Box.root_box
  estimates the stopping gain at all horizons. Numbers.janus_prices checks
  the bit prices and their difference.
* Rounding.select, Rounding.cycle, realise, retain and sees give the finite
  selection, single ring and common depth needed by the upper bound.
* stationary_two, stationary_all and product_two give the explicit lengths.
* stationary_lengths and stationary_prescribed allow any set of test lengths.
  stationary_all_prescribed covers every sufficiently large prescribed period.
* single_error, de_bruijn_gap, de_bruijn_all and de_bruijn_20_10 compare
  absolute errors with conditional total variation on the same circle.
* Figures.memory and Figures.restriction check the illustrated eight positions.
* Theorem 5 is sharp_counts for one cycle at every prescribed size.
  PairRound.two_families gives the rounding lemma. Sharp.views uses it
  for the two sets of prefixes. Sharp.reconnect, Sharp.improve and
  Sharp.best control the joins. Sharp.matched and Sharp.read_ring bound
  each direction of error separately.
* Sharp.constant_law, Sharp.missing, sharp_lower and sharp_supremum
  certify the exact universal count bound. binary_coefficient rules out
  every slope below one with any fixed additive allowance on two letters.
  stationary_sharp_length, stationary_linear_lower, sharp_window and
  sharp_window_coefficient give the two length bounds and optimal leading
  coefficient.
* Theorem 6 starts with binary_counts for simultaneous binary counts.
  PairRound.pinned and Bits.proposals choose the two sets of proposals.
  Bits.start, Bits.best_aligned, Bits.joins and Bits.read_aligned keep
  the next bit exact. Bits.rare and Bits.frequent cover all switch counts.
* binary_minimax gives the exact worst-case count error Bits.value at
  every size and length. The flag through is false for a single length,
  true for all nonempty words up to that length. Bits.possible gives
  the construction and Bits.forced gives an attaining law. See
  Bits.long_lower, Bits.short_lower, Bits.fixed_half, Bits.through_upper,
  Bits.wrap_lower and Bits.singleton. binary_threshold is the exact
  strict frequency test for tolerances up to and including one half.
* Theorem 7 uses Fixed.apportion to choose letter counts. Fixed.transport
  and Fixed.pair_matrix produce the prescribed margins. Fixed.connected
  joins cycles and fixed_pairs gives both errors on one ring. sparse_counts
  treats all lengths when the expected departures per letter are at most
  one. fixed_lower supplies a mixture of constants for every N >= d*G-1.
* Base.supermodular, Base.laminar_constraints, Base.telescope, walk_gain,
  eventual_cycle and cycle_from_past are supporting mathematical results.

Source SHA-256 is 58060b58c3f53333d754a2b780ff7314f4ac320b6b7ba9c1a24f1de58d695587.
