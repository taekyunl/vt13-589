# An upper bound of 588 for binary single-deletion-correcting codes of length 13

Let $M(13)$ be the largest size of a binary code of length 13 that corrects one deletion. We show that

$$
586 \le M(13) \le 588.
$$

The zero-syndrome VT code attains 586. A computer-assisted proof rules out 589, improving the upper bound of 592 reported by [Weindel and Heckel, Table 1](https://arxiv.org/pdf/2504.00613v2#page=8). The cases 587 and 588 remain open in this work.

## Verification

| Component | Scope |
| --- | --- |
| Lean 4 | Proves the upper bound assuming the search covers every required case. |
| C++ and Python | Enumerate the cases and check the integer certificates. Search coverage is verified outside Lean. |

Extract `VT-13-589.zip` from the GitHub Release and run the following commands from the archive root.

```sh
python3 -B lower.py
python3 -B check_extra.py
python3 -B audit589.py --full
```

These commands audit the saved evidence. The archive includes instructions for rerunning the search.
