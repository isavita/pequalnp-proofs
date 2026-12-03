# Six-input table 12604639589583310928

Lean checks a 14-gate AND/OR/NOT circuit and proves that any circuit computing this table has at least 13 gates. The lower bound uses eleven binary gates and two NOT gates. All gates have fan-in at most two. Inputs are six ordinary Boolean bits.

[Bounds.lean](Bounds.lean) gives the interval. The circuit appears in [Upper14.lean](proofs/Upper14.lean). The count of necessary NOT gates comes from [InversionLower.lean](proofs/InversionLower.lean). The lower bound combines this with restrictions of the truth table in [PhysicalThirteen.lean](proofs/PhysicalThirteen.lean).

Run `bash replay.sh` from this directory in the proof repository. To use a different checkout of the proof repository, give its path as the first argument. The replay uses the repository’s pinned Lean toolchain and prints the axioms of the interval theorem. It has been checked with Lean 4.36.0. The exact minimum remains open in this bundle.

The independent-copy application is proved in [RecoveredDropPowers.lean](https://github.com/isavita/pequalnp-proofs/blob/98f8bd8c183a2bf8df5b9ce882dfa553e99bbcc8/lean/PEqualNP/Methods/RecoveredDropPowers.lean#L68).

## Remaining case

[Remaining.lean](Remaining.lean) proves that fifteen specific 48-row lower bounds suffice to establish an exact minimum of 14. Each row mask deletes one assignment to two input bits. On the retained rows, the goal is to rule out ten binary gates when complements are free. The theorem quantifies over all fifteen masks. Its hypotheses remain open.

The file gives the masks in hexadecimal, with bit `i` selecting input row `i`. [The verifier](proofs/ConditionalFourteen.lean) checks all 936 search cases against the listed hypotheses and the unconditional interval proof. Run `bash replay.sh /path/to/pequalnp-proofs --remaining` to reproduce both checks. The conditional theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
