# Tetvol

The tetrahedral volume, or **tetvol**, of a triangulated sphere is the least number of oriented tetrahedra, counted with multiplicity, in an integer 3-chain on its vertices whose boundary is the sphere. A **6-net** is a triangulated sphere in which each vertex has degree at most six. Its **sweepgirth** is the least possible maximum length of an edge loop in a sweepout of the sphere.

For every 6-net of sweepgirth at most six, the Lean theorem `Tetvol.exact_sixNet` determines its tetvol from a certified census entry, a sporadic entry, or a capped tube. The theorem assumes that the supplied lists of 6-nets of minimum degree five on 12 to 34 vertices are complete. The certificate checks use Lean's `native_decide`.

The theorem `Tetvol.tetmaximal_sixNet_iff` classifies the 6-nets in this range for which coning from a vertex of maximum degree is optimal. The classification gives finite catalogues and a rule for admissible capped tubes.

## Build

From `lean/`, run `lake update` if you need to regenerate the dependency manifest, then `lake exe cache get` and `lake build TetvolFinal +Tetvol.Tetmaximal`. The generated certificate sources and seed lists are included. The final target runs the finite checks and can take hours.

## Background

The filling volume comes from Taut fillings [1]. The tube theorem and the definition of sweepgirth come from Phyllohedra [2]. The prime census was generated with primegen [3], which uses buckygen [4].

Thanks to the Lean and Mathlib contributors, to Claude, GPT, DeepSeek, and GLM for contributions to the research, and to Anthropic and OpenAI for supporting the research program.

## References

1. Peter G. Doyle. *Taut fillings*, v1.0.2. Zenodo. DOI [10.5281/zenodo.25246594](https://doi.org/10.5281/zenodo.25246594)
2. Peter G. Doyle. *Phyllohedra*, v0.1.1. Zenodo. DOI [10.5281/zenodo.25401498](https://doi.org/10.5281/zenodo.25401498)
3. Peter G. Doyle. *primegen*, v0.1.0. Zenodo. DOI [10.5281/zenodo.25432755](https://doi.org/10.5281/zenodo.25432755)
4. Gunnar Brinkmann, Jan Goedgebeur, and Brendan D. McKay. *The generation of fullerenes*. J. Chem. Inf. Model. 52 (2012), 2910–2918. DOI [10.1021/ci3003107](https://doi.org/10.1021/ci3003107)
5. The mathlib Community. *The Lean mathematical library*. CPP 2020. DOI [10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824)
