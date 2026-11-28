# A 45-state Turing machine for the Riesel problem, proved in Lean

This repository has a Lean 4 proof that a 45-state, 2-symbol Turing machine halts on the blank tape if and
only if every odd k < 509203 has some n ≥ 1 with k·2ⁿ − 1 prime:

```lean
theorem halts_riesel45_iff : ConjectureMachines.Halts riesel45 ↔
    ∀ k, Odd k → k < 509203 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n - 1)
```

The full name is `ConjectureMachines.Riesel45.halts_riesel45_iff`. 509203 is a Riesel number (k·2ⁿ − 1 is
composite for every n ≥ 1), so deciding whether this one machine halts would settle whether 509203 is the
smallest Riesel number.

## Earlier machines

Earlier machines for the same statement, both with Lean proofs:

- 76 states, Charlie Reams ([calr3/tinycryptids](https://github.com/calr3/tinycryptids), `riesel/`, October 2026);
- 68 states, Loader3229 ([loader3229/tinycryptids](https://github.com/loader3229/tinycryptids), `riesel/`,
  October 2026), a redesign of Reams's machine. The
  [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) lists it as the record
  (credited to Loader3229 and DeepSeek).

This machine uses Reams's binary counter (groups of four bits with a marker) and the primality test of the
Goldbach machines: the anonymous 2016 machine, Andrew Yao and Yijun Leng's `goldbach_25` (2024), and
`goldbach_21` of Maxence Faldor and Moritz Firsching (2026). The rest of the design and the proof are new.

## The machine

The table is in [riesel_marks45.txt](riesel_marks45.txt), one state per line: the state name, then the cell
for reading 0, then the cell for reading 1 (`1 R f1_0` = write 1, move right, go to state `f1_0`; `---` =
undefined, the machine halts). `S` is the start state. Four cells are undefined; the run in the proof halts
only at `Dm` reading 0. In the Lean file, `tableText_eq` checks that the machine `riesel45` prints back as
these rows (comment lines dropped, spacing normalised).

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy, [Riesel/Machines.lean](Riesel/Machines.lean),
keeps lines 55–272 and 317–770 of the original unchanged. It leaves out the table loader, the list of other
machines, the `module` / `public` markers and three imports that only those parts need.

`Odd` and `Nat.Prime` are Mathlib's. The subtraction is on natural numbers; k·2ⁿ ≥ 2 here, so it is exact.

## How the machine works

The tape is `C 0 K 0…0 B`: a down-counter `C`, a block `K` of k + 1 ones, a gap of zeros and a block `B` of
k·2ⁿ ones. The machine runs k = 1, 3, 5, …, 509201 and, for each k, n = 1, 2, 3, ….

- **Seed** (10 states): from the blank tape, 128 steps write `C` = 254600 and `K` for k = 1, and make `B`
  for n = 1. `S` is also used after each prime, to start the copy of `K`.
- **Test** (15 states, plus two states shared with the loop): the Goldbach test checks whether |B| − 1 =
  k·2ⁿ − 1 is prime. It leaves the tape unchanged.
- **Composite** (loop, 9 states): one loop consumes `B` and writes a block twice as long, so n goes up by
  one. The consumed cells stay behind as zeros in the gap. The same loop, run on `K`, makes the first block
  of a new k.
- **Prime** (5 states): wipe `B`, cross the gap, add two cells to `K`, go to the counter.
- **Counter** (6 states): decrement `C`. If `C` was 0, the borrow runs past the top group and the machine
  halts; this happens only after the prime for k = 509201. Otherwise the machine copies `K` to start the
  next k at n = 1.

So the machine halts exactly when every odd k up to 509201 has found a prime.

## The proof

Everything is in [Riesel/Riesel45.lean](Riesel/Riesel45.lean) (about 1680 lines):

- the machine and one step lemma per cell, generated from the table file;
- `seed`: the blank tape reaches the first test entry (k = 1, n = 1, counter 254600), by computation;
- the primality test: ported from `Cryptids/Goldbach21.lean` and `Cryptids/Legendre21.lean` of
  google-deepmind/cryptids (commit `064db44`), with the states renamed; the composite exit is adapted from
  `Legendre21.lean`; the entry and `test_eval` are new (the file header lists every change);
- `test_spec`: what the test does on the tape of this machine;
- `consume`, `copy`: the doubling loop; `prime_path`: wipe and `K` += 2;
- `ctr_dec`, `next_k`, `halt_k`: the counter;
- `round_comp`, `round_prime`, `round_halt`: one test and what follows it;
- `reach`, `halts_iff_of_test`, `halts_riesel45_iff`: the main theorem.

There is no `sorry`. `halts_riesel45_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `tableText_eq` uses only `propext`. The end of the file checks these lists with
`#guard_msgs`, so the build fails if they change.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```
lake exe cache get
lake build
```

This uses Lean `v4.35.0-rc4` and Mathlib `1f414401` (pinned in `lake-manifest.json`). With the Mathlib cache
in place, the build takes a few minutes. Lake warns that the two files do not use Lean's module system;
this does not affect the proof.

## Licence

MIT ([LICENSE](LICENSE)), except [Riesel/Machines.lean](Riesel/Machines.lean), which is copied from
google-deepmind/cryptids and stays under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](LICENSE-APACHE)).
Parts of `Riesel45.lean` are adapted from the same repository (Copyright 2026 Google LLC, Apache 2.0): the
tape and step helpers from `Cryptids/ErdosTernary15.lean`, and the primality test lemmas from
`Cryptids/Goldbach21.lean` and `Cryptids/Legendre21.lean`; the file header says so.

Claude (Anthropic) was used as assistant.
