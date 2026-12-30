# An upper bound of 588 for binary single-deletion-correcting codes of length 13

[Download verification archive (122 MB)](https://github.com/taekyunl/vt13-589/releases/download/v1.0.0/VT-13-589.zip) · [GitHub Release v1.0.0](https://github.com/taekyunl/vt13-589/releases/tag/v1.0.0) · [Zenodo DOI 10.5281/zenodo.25773012](https://doi.org/10.5281/zenodo.25773012)

Let $M(13)$ be the largest size of a binary code of length 13 that corrects one deletion. We show that

$$
586 \le M(13) \le 588.
$$

The zero-syndrome VT code attains 586. A computer-assisted proof rules out 589, improving the upper bound of 592 reported by [Weindel and Heckel, Table 1](https://arxiv.org/pdf/2504.00613v2#page=8). The cases 587 and 588 remain open in this work.

## Source code

| Component | What it establishes |
| --- | --- |
| [Lean 4 theorem](finish589/linked/PrefixRecord.lean) · [Terminal cases](finish589/linked/RecordEnd.lean) | The theorem proves the upper bound assuming the search covers every required case. Lean also checks the bounds for the 443 recorded sets. |
| [C++ search](vt/atlas/joined589/round20/ops/woven.cpp) · [Small-hole search](finish589/small/audit_two.cpp) | The searches enumerate the cases. Coverage and pruning are checked outside Lean. |
| [Python construction](lower.py) · [Record audit](audit589.py) · [Certificate checks](check_extra.py) | These scripts verify the 586-word construction, account for the search branches and check the saved evidence. |

## Verification

Run `python3 -B lower.py` from a clone to check the construction. The [Lean build script](finish589/integrate.py) collects all 138 modules. It uses Lean 4.31.0 and [this Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f).

For the full audit, extract [VT-13-589.zip](https://github.com/taekyunl/vt13-589/releases/download/v1.0.0/VT-13-589.zip) into a fresh directory. It includes the search logs and certificates. From the extracted directory, run

```sh
python3 -B lower.py
python3 -B check_extra.py
python3 -B audit589.py --full
```

These commands audit the saved evidence. The archive README explains how to rerun the search and replay the Lean proofs.

[VTBridge.lean](vt/uniform/VTBridge.lean) adapts definitions and a proposition from Google DeepMind’s Formal Conjectures project under the [Apache License 2.0](vt/uniform/LICENSE-FormalConjectures.txt).
