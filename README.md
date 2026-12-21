# Tetvol

Tetrahedral filling volume of triangulated spheres.

The Lean speaks for itself. The linked declarations give the exact statements.

This work was done by AI, with some human input. Anthropic and OpenAI provided support.

## Theorems

- Exact tetvol for 6-nets of sweepgirth at most six. [`Tetvol.exact_sixNet`](https://github.com/peterdoyle1717/tetvol/blob/c90dbdca82d274d793bf88b7571e7ae154e913f1/lean/TetvolFinal.lean#L27)
- Which of these 6-nets are tetmaximal, meaning that coning from a vertex of maximum degree gives a smallest filling. [`Tetvol.tetmaximal_sixNet_iff`](https://github.com/peterdoyle1717/tetvol/blob/c90dbdca82d274d793bf88b7571e7ae154e913f1/lean/Tetvol/Tetmaximal.lean#L208)

Both theorems assume [`Tetvol.Seeds5Complete`](https://github.com/peterdoyle1717/tetvol/blob/c90dbdca82d274d793bf88b7571e7ae154e913f1/lean/Tetvol/Cover/Coverage.lean#L14) for sizes 12 through 34. The finite certificates use `native_decide`.

## Background

Daniel D. Sleator, Robert E. Tarjan, and William P. Thurston introduced tetrahedral filling volume while studying rotation distance between binary trees. They proved that the largest filling volume for a triangulated sphere with $v$ vertices is $2v-10$ for all sufficiently large $v$, and conjectured the same for every $v \ge 13$ [1].

Claire Mathieu and William Thurston developed a flow method for the lower bound [2]. Lionel Pournin settled the motivating problem of the maximum flip distance between triangulations of a convex polygon [3]. Peter Doyle, Matthew Ellison, and Zili Wang used capped cylinders from the Eisenstein lattice to prove the filling conjecture [4].

Zili Wang showed that flip distance can exceed filling volume [5]. Matthew Ellison studied gaps between rational and integral filling volumes [6]. In *Taut fillings*, Peter Doyle, Matthew Ellison, and Zili Wang showed that minimizing the integral filling norm gives the minimum number of tetrahedra in a ball filling [7].

The Lean development uses *Taut fillings* for filling volume and *Phyllohedra* for sweepgirth and the tube theorem [8, 9]. The prime census uses *primegen* [10], which uses *buckygen* by Gunnar Brinkmann, Jan Goedgebeur, and Brendan D. McKay [11].

## Build

From `lean/`, run `lake exe cache get` and `lake build TetvolFinal +Tetvol.Tetmaximal`. The generated certificate sources and seed lists are included. The build uses Mathlib [12] and can take hours to run the finite checks. To regenerate the dependency manifest, run `lake update` first.

## References

1. Daniel D. Sleator, Robert E. Tarjan, and William P. Thurston. *Rotation distance, triangulations, and hyperbolic geometry*. J. Amer. Math. Soc. 1 (1988), 647–681. DOI [10.1090/S0894-0347-1988-0928904-4](https://doi.org/10.1090/S0894-0347-1988-0928904-4)
2. Claire Mathieu and William Thurston. *Rotation distance using flows*. 1992 manuscript, posted to arXiv in 2024. DOI [10.48550/arXiv.2409.17905](https://doi.org/10.48550/arXiv.2409.17905)
3. Lionel Pournin. *The diameter of associahedra*. Adv. Math. 259 (2014), 13–42. DOI [10.1016/j.aim.2014.02.035](https://doi.org/10.1016/j.aim.2014.02.035)
4. Peter Doyle, Matthew Ellison, and Zili Wang. *Filling a triangulation of the 2-sphere*. arXiv, 2023. DOI [10.48550/arXiv.2303.10773](https://doi.org/10.48550/arXiv.2303.10773)
5. Zili Wang. *Flip distance and triangulations of a polyhedron*. J. Graph Theory 106 (2024), 676–685. DOI [10.1002/jgt.23096](https://doi.org/10.1002/jgt.23096)
6. Matthew Ellison. *Lower bounds and integrality gaps in simplicial decomposition*. arXiv, 2024. DOI [10.48550/arXiv.2404.01279](https://doi.org/10.48550/arXiv.2404.01279)
7. Peter Doyle, Matthew Ellison, and Zili Wang. *Taut fillings*. arXiv, 2025. DOI [10.48550/arXiv.2505.09736](https://doi.org/10.48550/arXiv.2505.09736)
8. *Taut fillings*, v1.0.2. Zenodo. DOI [10.5281/zenodo.25246594](https://doi.org/10.5281/zenodo.25246594)
9. *Phyllohedra*, v0.1.1. Zenodo. DOI [10.5281/zenodo.25401498](https://doi.org/10.5281/zenodo.25401498)
10. *primegen*, v0.1.0. Zenodo. DOI [10.5281/zenodo.25432755](https://doi.org/10.5281/zenodo.25432755)
11. Gunnar Brinkmann, Jan Goedgebeur, and Brendan D. McKay. *The generation of fullerenes*. J. Chem. Inf. Model. 52 (2012), 2910–2918. DOI [10.1021/ci3003107](https://doi.org/10.1021/ci3003107)
12. The mathlib Community. *The Lean mathematical library*. CPP 2020. DOI [10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824)

Tetvol archive v0.1.0, DOI [10.5281/zenodo.25432796](https://doi.org/10.5281/zenodo.25432796)
