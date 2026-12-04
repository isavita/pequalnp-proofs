# One-negation circuits for table 13192798837

On the six-by-six one-hot input promise, a fan-in-two AND/OR circuit with at most one NOT gate for this table has at least 15 gates. The lower bound also allows circuits outside the desk’s reads-back restriction. A particular 16-gate circuit satisfies the reads-back restriction and represents all 36 promised inputs. Deciding whether 15 gates suffice remains open in this package. [Lower bound](Certificate15.lean). [Circuit and upper bound](Upper16.lean).

For any finite sampled Boolean domain, the proof also supplies a structural test on a live trace with at most one complemented gate. If the trace has at most as many gates as initial live inputs, its target is unate on the sample. With `d` additional gates, disjoint groups of inputs can feed `d` increasing signals. Each signal may depend increasingly on earlier signals. After fixing the signals, the target is monotone in a fixed choice of polarity for each remaining input. These are necessary conditions for such a trace. [Unate and single-signal cases](SharedSignal.lean). [Induction on the gate budget](SharedHierarchy.lean). [Explicit input assignments](SharedLayers.lean).

Use the research checkout of `pequalnp-proofs` with its pinned Lean 4.36 dependencies and the five fleet modules imported by `RootEngine` built. From the checkout root run the following command.

```sh
python3 research/one-hot-5577210073/bounds-13192798837/replay-bounds.py .
```

The replay verifies the source archive against its SHA-256 manifest, compiles the complete dependency closure in a temporary directory, checks the axiom reports, and runs `leanchecker` on each local module. The lower-bound calculation is the longest part. Add `--module Upper16` to check just the witness and its dependencies, or `--module SharedLayers` to check the structural test. [Manifest](bounds15-16.json). [Lean sources](bounds15-16-sources.tar.gz).

The supplemental proof excludes a 15-gate normalized trace on 42 of the 49 initial input sets that survive the initial checks. It also excludes 12 gates on each of five specified five-by-five restrictions with all inputs available. The proof also excludes 12 gates on 3 listed combinations of a restricted table and input set. These restrictions can be used in the remaining search. Run the same command with `--module VerifiedProgress` for the full partial lower bound or `--module StrongFact1` for the first five-by-five restriction. The manifest lists every checked input mask and the complete dependency order. [Proof statements](progress/VerifiedProgress.lean). [Masks and source hashes](progress/progress.json). [Supplemental Lean sources](progress/progress-sources.tar.gz).
