# Seeds: the 6-nets of minimum degree 5 with 12 to 41 vertices

`md5-n.txt`: 99,275 nets in all (none at 13), one per line, the 2n − 4 oriented faces in the source order, three characters
per face, label v as the character 48 + v. Read by lean/TetvolSeeds.lean; checksums in SHA256SUMS.

Sources (both buckygen, Brinkmann, Goedgebeur and McKay): 12–40 from
shared/exchange/math-scripts/dual-circuits/fullerene-cuts/nets-12-40.tgz (sha256 3a482210…, listed there); 41 from the
buckygen of SageMath 10.4, run 2026-12-06. Packed by scripts/pack-seeds.py.

Check (2026-12-16): primegen's buckygen (peterdoyle1717/primegen e7e24f7, src/buckygen.c sha256 e379e793…), run on doob for
12–41, gives the same 99,275 labelled nets, size by size (scripts/cmp-seeds-pc.py). Completeness of the lists is not proved
in Lean: it is the hypothesis `Seeds5Complete seeds n`.
