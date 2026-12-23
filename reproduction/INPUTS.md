# Source and certificate index

Paths are relative to the extracted archive. All proof computations run offline with assertions enabled. After verifying the printed digest and `DATA.sha256`, see README.md for full commands and library versions. All paths in the paper of the form `three/...` or `four/...` are relative to `checks/`. Indices in the data and in the exports are zero-based. Parse terminating decimals and scientific notation as rational numbers before enclosing them. The reference outputs in `results/` are used for optional transcript comparison only.

Run `python3 -B audit_data.py --export decoded` to produce the following tab-separated tables without header lines. The exporter keeps file order. The ZIP already contains the three complete JSON inputs, so the tables are optional.

## Appendix D.2

`checks/four/tail.json` is an array containing the interruption weight 34/25, 63 directions and 255 pairs of a rule and a positive multiplier. The syntax is given in D.2.

* `directions.tsv` holds the row number and all five coordinates.
* `rules.tsv` holds the term number, the exact positive coefficient and either i alone for a derivative inequality, or i, x, h, t, j, sign for a transport inequality. There are 59 derivative and 196 transport inequalities, including pure interruptions with x = 0. Rational values are written as integers or fractions.

`checks/support_exact.py` uses rational endpoints, `checks/four/tail.py` uses balls with exact polynomial sign tests. Both form a 63 by 5 coefficient array. The normalization is the first component of the supporting point at row zero. See `results/support_exact.txt` and `results/four/tail.txt`.

## Appendix G.4

Each key of `checks/four/partition.json` gives one Base64 string containing zlib-compressed bytes. The export produces one `.bin` stream and one `.tsv` table per key. Columns are byte offset, operation (split or test) and coordinate index or test number. Bytes 32 to 35 split coordinates 0 to 3 of the stated rectangle at its midpoint, with both children closed. Read the lower subtree before the upper subtree. Other bytes designate leaf tests. There is no termination marker. The pending node count starts at one, increases by one for a split, decreases by one for a leaf and first reaches zero at the end.

| Keys | Ordered coordinates | Root partition | Tests |
|---|---|---|---|
| cone-0 | q, u, v, w | G.1, one rectangle | 1 through 10 |
| bounded-0, -3, -6, -10 | U, V, W, X | U endpoints 0, 3, 6, 10, 32 | 1 through 16 |
| fast-0, -8, -16, -24, -40, -80, -160 | A, B, C, x | 1024x endpoints 0, 8, 16, 24, 40, 80, 160, 256 | 1 through 10 |

Every initial leaf determines a reference box. Additional descendants inherit its test number and reference midpoints, while the variable quantities use the current subbox. No sign or claimed successful exit is encoded. `checks/four/cover.py` and `checks/four/second.py` interpret every leaf and add subdivisions where needed. Their logs in `results/four/` separate original nodes and additional splits. The stationary neighborhood is checked by `checks/four/local.py`. Appendix C.4 has a separate rational tree in `certificates/tree.txt`.

## Appendix J

`checks/four/support.json` contains the exact arrays `basis`, `point` and `arcs`. An unsigned index in 0 through 566 is 63i + 9k + j. An unsigned index in 567 through 1007 is 567 + 49i + 7k + l. In the signed lists an offset of 1008 negates a word. The matrix rows are flattened in row-major order.

* `basis.tsv` gives the 16 row positions and the unsigned indices at interruption weight 1.7.
* `point.tsv` gives target index, constraint index and weight (129 entries). The ten targets follow J.1 in positive, negative order for each of the five matrices. Rows 0 through 2015 are signed words. Rows 2016 through 2019 are inequalities and 2020, 2021 are equalities.
* `arcs.tsv` gives the band of the interruption weight, third of the interruption interval, cubic Bernstein index, constraint index and coefficient (541 entries). Bands 0 and 1 are [1.358,1.5] and [1.5,1.7], with duration caps 0.8 and 0.65. Thirds 0, 1, 2 are ordered by increasing duration. Each has four lists in order 0 to 3. The five successive blocks of constraints are 0–2015 for the cross-time functional, 2016–4037 for the final pairing, 4038–6059 for the initial pairing, 6060–6065 for the six crossing inequalities, and 6066–6068 for the three equalities. Read the inequalities in the order and sign of J.3. Only equality rows allow negative multipliers. Omitted coefficients are zero.

`checks/four/switches.py` verifies the inverse row sum, each point combination including the residual, and all seven Bernstein coefficients on each of the six intervals. `checks/four/resegment.py` uses direct exponentials and a centered power expansion. The logs are in `results/four/`. For a per-coefficient printout, `python3 -B audit_focus.py` also uses the row evaluator with interpolation of the cubic constraints at 0, 1/3, 2/3 and 1.

## Other covers

The order-three calculation is driven by `checks/three/verify.py`. The 96-bit F.1 transcript in `results/cubic.txt` uses counter order (nodes, test 1, test 3, test 4, algebra, test 2, transfer). The F.2 order is (nodes, two direct tests, three Taylor tests in first, second, combined order, concavity, affine, unused). `checks/three/large.py` has separate direct tests in `pointwise` and the fixed-duration Taylor test in `taylor` with `top=True`. The first interval is never split in its reciprocal variable. `audit_focus.py` repeats this interval with branch counts. The block calculations are `checks/three/blocks.py` and `checks/four/blocks.py`. Their rectangle subdivisions use the rules of K.2 and K.3. Numerical decisions to try a test or choose an axis only concern the order of work. The programs check the inequalities on closed enclosures.

The manifest covers every member needed to run or rebuild. `make_data.py` uses a fixed timestamp, sorted file names and uncompressed ZIP entries. It generates `proof-id.tex` from the complete archive bytes. Neither this derived file nor the rendered PDF is needed inside the attachment.
