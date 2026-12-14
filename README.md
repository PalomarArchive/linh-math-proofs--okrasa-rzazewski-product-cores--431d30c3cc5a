# Disproof of Conjecture 3 of Okrasa and Rzążewski via Fiber-Pinned Direct Products

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24878135](https://doi.org/10.5281/zenodo.24878135)  
**Source Problem:** [arXiv:1906.08371](https://arxiv.org/abs/1906.08371)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

We disprove Conjecture 3 of Okrasa and Rzążewski (SIAM J. Comput., 2021; arXiv:1906.08371), which asserts that the direct product H₁ × H₂ of any two connected, directly indecomposable, homomorphically incomparable cores is again a core. Starting from any finite, connected, triangle-free simple graph M with chromatic number χ(M) ≥ 4 and any vertex w ∈ V(M), we adjoin a single vertex z to K₃ × M adjacent precisely to the fiber K₃ × {w} and pass to the core B of the resulting graph. Product-colouring rigidity of K₃ × M forces χ(B) ≥ 4 and pins z together with all three vertices of K₃ × {w} inside B. Consequently deg_B(z) = 3, which blocks any nontrivial direct factorization of B, whereas the pinned fiber allows a non-injective fiber-collapse endomorphism of K₃ × B. Taking M to be the 11-vertex Grötzsch graph yields a counterexample pair (K₃, B) with |V(B)| ≤ 34.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 6 Lean modules (1,224 lines total), including the 178-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (178 lines, SHA-256 `b301782872d2c08f…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `OkrasaRzazewski1906.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `OkrasaRzazewski1906.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `OkrasaRzazewski1906.directProd` | Direct product H₁ × H₂ of two simple graphs |
| `OkrasaRzazewski1906.IsCore` | Core property: every endomorphism G → G is bijective |
| `OkrasaRzazewski1906.Incomparable` | Homomorphic incomparability: H₁ ↛ H₂ and H₂ ↛ H₁ |
| `OkrasaRzazewski1906.relProd` | Direct product (X, r) × (Y, s) of symmetric binary relations (loops allowed) |
| `OkrasaRzazewski1906.IsLoopedPoint` | Single looped vertex K₁* |
| `OkrasaRzazewski1906.Indecomposable` | Direct indecomposability (allowing loops in candidate factors) |
| `OkrasaRzazewski1906.ProductCoreConjecture` | Conjecture 3 of Okrasa and Rzążewski (arXiv:1906.08371v3, Section 5) |
| `OkrasaRzazewski1906.exists_core` | Existence of a core B = G[S] of a finite simple graph G (Hell–Nešetřil, 1992) |
| `OkrasaRzazewski1906.indecomposable_of_core_deg_le_three` | Lemma 3 (Low-degree indecomposability): connected non-bipartite core with a vertex of degree ≤ 3 is directly indecomposable |
| `OkrasaRzazewski1906.fiberPinnedGraph` | Fiber-pinned extension B₀(M, w) = (K₃ × M) ∪ {z} with N(z) = K₃ × {w} |
| `OkrasaRzazewski1906.fiberPinned_not_three_colorable` | χ(B₀(M, w)) ≥ 4 via Greenwell–Lovász product-colouring propagation |
| `OkrasaRzazewski1906.core_apex_mem / core_fiber_mem` | Persistence of z and the pinned fiber K₃ × {w} inside every core B of B₀(M, w) |
| `OkrasaRzazewski1906.fiberCollapse / prod_K3_core_not_isCore` | Fiber-collapse maps c_i and non-injective endomorphism F(i, b) = (i, e(c_i(b))) of K₃ × B |
| `OkrasaRzazewski1906.theorem_fiberPinned_counterexample` | Theorem 1 (general fiber-pinned counterexample pair (K₃, B) with |V(B)| ≤ 3|V(M)| + 1) |
| `OkrasaRzazewski1906.grotzschGraph` | The 11-vertex Grötzsch graph μ(C₅) of Mycielski (1955) |
| `OkrasaRzazewski1906.corollary_grotzsch_counterexample` | Corollary 2 (explicit counterexample pair (K₃, B) with |V(H₁)| = 3 and |V(H₂)| ≤ 34) |
| `OkrasaRzazewski1906.answer` | Boolean witness false, refuting Conjecture 3 |
| `OkrasaRzazewski1906.main_target` | Main target: ¬ ProductCoreConjecture |

**Scope:** Proves ¬ ProductCoreConjecture (with answer := false): it is false that for all finite types V₁, V₂ and connected, directly indecomposable, homomorphically incomparable cores H₁ : SimpleGraph V₁ and H₂ : SimpleGraph V₂ (where Indecomposable quantifies over all finite symmetric binary relations r, s with possible loops), the direct product H₁ × H₂ is a core. Also proves the general fiber-pinning theorem (Theorem 1, theorem_fiberPinned_counterexample) for every finite connected triangle-free simple graph M with χ(M) ≥ 4 and the Grötzsch instantiation (Corollary 2, corollary_grotzsch_counterexample, with |V(H₁)| = 3 and |V(H₂)| ≤ 34). Independently verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** Formalized in Lean using only standard axioms: the full specification of Conjecture 3 (including direct indecomposability over arbitrary finite symmetric relations with possible loops), finite core extraction, Lemma 3 (low-degree indecomposability), the general fiber-pinning construction and Theorem 1 (including self-contained Greenwell–Lovász propagation, persistence of z and K₃ × {w} in the core B, and the fiber-collapse endomorphism of K₃ × B), the explicit 11-vertex Grötzsch graph with proofs of connectivity, triangle-freeness, and non-3-colourability, Corollary 2, and the top-level disproof main_target. Prose-only: the opening context, literature lineage, and intuition remarks in Section 1 and the Overview.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=6 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `b301782872d2c08f…`, `Defs.lean` `bc04d532adf1f18f…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/okrasa-rzazewski-product-cores
cd okrasa-rzazewski-product-cores
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms OkrasaRzazewski1906.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`FiberPinning.lean`](FiberPinning.lean), [`Grotzsch.lean`](Grotzsch.lean), [`LowDegreeIndecomposable.lean`](LowDegreeIndecomposable.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_okrasa_rzazewski_product_cores,
  author       = {Linh V. H. Le},
  title        = {Disproof of Conjecture 3 of Okrasa and Rzążewski via Fiber-Pinned Direct Products},
  year         = {2026},
  doi          = {10.5281/zenodo.24878135},
  url          = {https://doi.org/10.5281/zenodo.24878135}
}
```
