# Review guide: Disproof of Conjecture 3 of Okrasa and Rzążewski via Fiber-Pinned Direct Products

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24878135](https://doi.org/10.5281/zenodo.24878135)
- **Source problem:** [arXiv:1906.08371](https://arxiv.org/abs/1906.08371)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 178 | `b301782872d2c08fd0766ed43309be1833bea1c5928a11e3d96266c39a7dca93` |
| [`Defs.lean`](Defs.lean) | 104 | `bc04d532adf1f18f26d0ad8e4dd401ad720ecd1ee7b90f00b5767659d4ece7e5` |
| [`comparator.json`](comparator.json) | 15 | `7a37d23c2b2f9da91d46927e95d84f6765fbc1c2ad43d65b7891419089d34a17` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `OkrasaRzazewski1906.main_target`
- **Exported answer/definition(s):** `OkrasaRzazewski1906.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.RelIso.Basic

@[expose] public section

/-!
# Okrasa–Rzążewski (2019/2021), Conjecture 3: Direct Product of Incomparable Indecomposable Cores

Formal specification of Conjecture 3 from:
Karolina Okrasa and Paweł Rzążewski,
*Fine-grained complexity of the graph homomorphism problem for bounded-treewidth graphs*,
`arXiv:1906.08371v3` (18 Feb 2020), Section 5 ("Conclusion"), Conjecture 3, PDF p. 19
(published in *SIAM J. Comput.* 50(2):487–508, 2021).

> **Conjecture 3.** Let `H₁` and `H₂` be connected, indecomposable, incomparable cores.
> Then `H₁ × H₂` is a core.

## Mathematical model and notation dictionary

All graphs in the paper are finite, undirected, and without parallel edges; loops are allowed in
general graphs (Section 2, p. 4). By Observation 2(c) (`arXiv:1906.08371v3`, Section 2.1, p. 4),
the only core with a loop is the single looped vertex `K₁*`, to which every graph admits a
homomorphism; consequently, incomparable cores are automatically loopless (`SimpleGraph`s).
Factors in direct-product decompositions are still permitted to have loops (matching Theorem 9 of
the paper, McKenzie 1971).

| Paper symbol / term | Lean declaration | Meaning |
| :--- | :--- | :--- |
| `H₁ × H₂` (direct product) | `directProd H₁ H₂` | `(x₁, y₁) ~ (x₂, y₂)` iff `x₁ ~ x₂` and `y₁ ~ y₂` |
| `H` is a core | `IsCore H` | Every endomorphism `H →g H` is bijective |
| `H₁, H₂` are incomparable | `Incomparable H₁ H₂` | `¬ Nonempty (H₁ →g H₂) ∧ ¬ Nonempty (H₂ →g H₁)` |
| `r × s` (general product) | `relProd r s` | Direct product of symmetric relations (loops allowed) |
| `K₁*` (single looped vertex) | `IsLoopedPoint r` | Unique vertex `a` with `r a a` |
| `H` is indecomposable | `Indecomposable H` | `H.Adj ≃r relProd r s` (finite symmetric `r, s`) implies `K₁*` factor |
| `H` is connected | `SimpleGraph.Connected H` | Nonempty vertex set and every pair connected by a walk |
| Conjecture 3 | `ProductCoreConjecture` | Universal statement of Conjecture 3 |
-/

namespace OkrasaRzazewski1906

/-- The direct (tensor / categorical) product `H₁ × H₂` of two simple graphs: vertices are pairs
`(x, y) ∈ V₁ × V₂`, and `(x₁, y₁)` is adjacent to `(x₂, y₂)` iff `H₁.Adj x₁ x₂` and `H₂.Adj y₁ y₂`
(`arXiv:1906.08371v3`, Section 2.2, p. 5). -/
def directProd {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ × V₂) where
  Adj p q := H₁.Adj p.1 q.1 ∧ H₂.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨H₁.symm.symm _ _ h.1, H₂.symm.symm _ _ h.2⟩⟩
  loopless := ⟨fun p h => H₁.loopless.irrefl p.1 h.1⟩

/-- A graph `G` is a *core* if every endomorphism `f : G →g G` is bijective. For finite graphs,
this is equivalent to every endomorphism being a graph automorphism and to `G` admitting no
homomorphism to any proper subgraph (`arXiv:1906.08371v3`, Section 2.1, p. 4; see
`sanity_isCore_iff_automorphism`). -/
def IsCore {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ f : G →g G, Function.Bijective f

/-- Two graphs `H₁` and `H₂` are *incomparable* if there is neither a homomorphism `H₁ →g H₂`
nor a homomorphism `H₂ →g H₁` (`arXiv:1906.08371v3`, Section 2.1, p. 4). -/
def Incomparable {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) : Prop :=
  ¬ Nonempty (H₁ →g H₂) ∧ ¬ Nonempty (H₂ →g H₁)

/-- Direct product of two binary relations `r` on `α` and `s` on `β`: `(a₁, b₁)` relates to
`(a₂, b₂)` iff `r a₁ a₂` and `s b₁ b₂`. Used to represent direct products of undirected graphs
with possible loops (`arXiv:1906.08371v3`, Section 2.2, p. 5). -/
def relProd {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) :
    (α × β) → (α × β) → Prop :=
  fun p q => r p.1 q.1 ∧ s p.2 q.2

/-- A relation `r` on `α` is isomorphic to `K₁*` (the single-vertex graph with a loop,
`arXiv:1906.08371v3`, Section 2, p. 4) iff `α` has a unique vertex `a` satisfying `r a a`. -/
def IsLoopedPoint {α : Type*} (r : α → α → Prop) : Prop :=
  ∃ a : α, (∀ x : α, x = a) ∧ r a a

/-- A graph `G` is *directly indecomposable* (or *indecomposable*) if whenever `G` is isomorphic
(as a binary relation) to the direct product `relProd r s` of two finite undirected graphs with
possible loops, at least one factor is isomorphic to `K₁*` (`arXiv:1906.08371v3`, Section 2.2,
p. 5 & Theorem 9). -/
def Indecomposable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (α β : Type) [Finite α] [Finite β]
    (r : α → α → Prop) (s : β → β → Prop),
    (∀ x y, r x y → r y x) → (∀ x y, s x y → s y x) →
    Nonempty (G.Adj ≃r relProd r s) →
    IsLoopedPoint r ∨ IsLoopedPoint s

/-- Conjecture 3 of Okrasa and Rzążewski (`arXiv:1906.08371v3`, Section 5 "Conclusion", PDF p. 19):
if `H₁` and `H₂` are finite, connected, directly indecomposable, incomparable cores, then their
direct product `H₁ × H₂` is a core. -/
def ProductCoreConjecture : Prop :=
  ∀ (V₁ V₂ : Type) [Finite V₁] [Finite V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂),
    H₁.Connected → H₂.Connected →
    IsCore H₁ → IsCore H₂ →
    Indecomposable H₁ → Indecomposable H₂ →
    Incomparable H₁ H₂ →
    IsCore (directProd H₁ H₂)

/-- Sanity anchor 1 (Normalization of `IsCore`, `arXiv:1906.08371v3`, Section 2.1, p. 4):
for any finite simple graph `G`, `IsCore G` (every endomorphism is bijective) is equivalent to:
(i) every endomorphism of `G` is a graph automorphism `G ≃g G`,
(ii) every endomorphism of `G` is injective, and
(iii) every endomorphism of `G` is surjective. -/
theorem sanity_isCore_iff_automorphism {V : Type} [Finite V] (G : SimpleGraph V) :
    (IsCore G ↔ ∀ f : G →g G, ∃ e : G ≃g G, ∀ v, e v = f v) ∧
    (IsCore G ↔ ∀ f : G →g G, Function.Injective f) ∧
    (IsCore G ↔ ∀ f : G →g G, Function.Surjective f) := by
  sorry

/-- Sanity anchor 2 (Normalization for graphs with loops, Observation 2(c) of
`arXiv:1906.08371v3`, Section 2.1, p. 4): any relation with a loop whose every endomorphism is
bijective is isomorphic to `K₁*` (`IsLoopedPoint r`), and every relation maps homomorphically into
`K₁*`. Hence incomparable cores cannot have loops, so restricting `H₁, H₂` to `SimpleGraph` loses
no generality. -/
theorem sanity_looped_core_is_K1star :
    (∀ (α : Type) (r : α → α → Prop),
      (∃ v : α, r v v) →
      (∀ f : α → α, (∀ x y, r x y → r (f x) (f y)) → Function.Bijective f) →
      IsLoopedPoint r) ∧
    (∀ (α β : Type) (r : α → α → Prop) (s : β → β → Prop),
      IsLoopedPoint r → ∃ f : β → α, ∀ x y, s x y → r (f x) (f y)) := by
  sorry

/-- Sanity anchor 3 (Positive witness from paper Figure 2 & Section 5, p. 19): the triangle `K₃`
(`⊤ : SimpleGraph (Fin 3)`) is connected, is a core, and is directly indecomposable. -/
theorem sanity_K3_core_and_indecomposable :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
    IsCore (⊤ : SimpleGraph (Fin 3)) ∧
    Indecomposable (⊤ : SimpleGraph (Fin 3)) := by
  sorry

/-- Sanity anchor 4 (Necessity of `Incomparable`, Observation 10(c) & Observation 20 of
`arXiv:1906.08371v3`, Sections 2.2 & 4.2): whenever `H₁` admits a homomorphism to `H₂` with `V₁`
nonempty and `V₂` having at least two vertices, `H₁ × H₂` is not a core. -/
theorem sanity_comparable_product_not_core {V₁ V₂ : Type}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (h₁ : Nonempty V₁) (h₂ : ∃ b₁ b₂ : V₂, b₁ ≠ b₂)
    (hHom : Nonempty (H₁ →g H₂)) :
    ¬ IsCore (directProd H₁ H₂) := by
  sorry

/-- Sanity anchor 5 (Non-triviality of `Indecomposable`, Observation 10(c) of `arXiv:1906.08371v3`,
Section 2.2, p. 5): `K₃ × K₃` is neither indecomposable nor a core. -/
theorem sanity_K3_prod_K3_decomposable :
    ¬ Indecomposable (directProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3))) ∧
    ¬ IsCore (directProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3))) := by
  sorry

/-- Sanity anchor 6 (Non-vacuity of `ProductCoreConjecture`, paper Figure 2 & Section 5, p. 19):
there exists a pair of finite, connected, directly indecomposable, incomparable cores (witnessed
by `K₃` and the 11-vertex Grötzsch graph `G_G`), showing the hypotheses of `ProductCoreConjecture`
are genuinely satisfiable. -/
theorem sanity_hypotheses_nonvacuous :
    ∃ (V₁ V₂ : Type) (_ : Finite V₁) (_ : Finite V₂)
      (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂),
      H₁.Connected ∧ H₂.Connected ∧
      IsCore H₁ ∧ IsCore H₂ ∧
      Indecomposable H₁ ∧ Indecomposable H₂ ∧
      Incomparable H₁ H₂ := by
  sorry

/-- Open truth polarity of `ProductCoreConjecture` (Conjecture 3 of `arXiv:1906.08371v3`,
Section 5, p. 19): `true` if every direct product of two connected, indecomposable, incomparable
cores is a core; `false` if a counterexample pair exists. -/
def answer : Bool := sorry

/-- Main target: settle Conjecture 3 of Okrasa and Rzążewski (`arXiv:1906.08371v3`, Section 5,
PDF p. 19) either affirmatively (`answer = true`) or negatively (`answer = false`). -/
theorem main_target :
    if answer then ProductCoreConjecture else ¬ ProductCoreConjecture := by
  sorry

end OkrasaRzazewski1906

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves ¬ ProductCoreConjecture (with answer := false): it is false that for all finite types V₁, V₂ and connected, directly indecomposable, homomorphically incomparable cores H₁ : SimpleGraph V₁ and H₂ : SimpleGraph V₂ (where Indecomposable quantifies over all finite symmetric binary relations r, s with possible loops), the direct product H₁ × H₂ is a core. Also proves the general fiber-pinning theorem (Theorem 1, theorem_fiberPinned_counterexample) for every finite connected triangle-free simple graph M with χ(M) ≥ 4 and the Grötzsch instantiation (Corollary 2, corollary_grotzsch_counterexample, with |V(H₁)| = 3 and |V(H₂)| ≤ 34). Independently verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** Formalized in Lean using only standard axioms: the full specification of Conjecture 3 (including direct indecomposability over arbitrary finite symmetric relations with possible loops), finite core extraction, Lemma 3 (low-degree indecomposability), the general fiber-pinning construction and Theorem 1 (including self-contained Greenwell–Lovász propagation, persistence of z and K₃ × {w} in the core B, and the fiber-collapse endomorphism of K₃ × B), the explicit 11-vertex Grötzsch graph with proofs of connectivity, triangle-freeness, and non-3-colourability, Corollary 2, and the top-level disproof main_target. Prose-only: the opening context, literature lineage, and intuition remarks in Section 1 and the Overview.
- **Statement divergences from source paper:** No divergence in statement, scope, or proof architecture: Theorem 1, Corollary 2, and Lemma 3 of the Research Note are all proved in Lean. The only expository difference is that the Research Note cites Greenwell–Lovász (1974), Hell–Nešetřil (1992), and Mycielski (1955) as classical shelf results, whereas the Lean modules prove finite core extraction (exists_core), Greenwell–Lovász fiber-colouring propagation (fiberPinned_not_three_colorable), and the connectivity, triangle-freeness, and non-3-colourability of the 11-vertex Grötzsch graph (Grotzsch.lean) directly from first principles.

## 3. Proof architecture and module map

Defs.lean defines directProd, IsCore, Incomparable, relProd, IsLoopedPoint, Indecomposable, and ProductCoreConjecture over Mathlib's SimpleGraph. LowDegreeIndecomposable.lean proves finite core extraction (exists_core), Lemma 3 (indecomposable_of_core_deg_le_three), and the admissibility of K₃. FiberPinning.lean constructs fiberPinnedGraph M w, proves it is connected, triangle-free, and not 3-colourable, establishes persistence of the apex and pinned fiber in any core B to deduce Indecomposable B and ¬ IsCore (directProd K₃ B), and packages Theorem 1 (theorem_fiberPinned_counterexample). Grotzsch.lean builds the 11-vertex Grötzsch graph μ(C₅) and verifies its hypotheses, and Solution.lean instantiates Theorem 1 on μ(C₅) to prove Corollary 2 (corollary_grotzsch_counterexample) and main_target with answer := false.

Total Lean source: **6 modules** (**1,224 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 178 | Okrasa–Rzążewski (2019/2021), Conjecture 3: Direct Product of Incomparable Indecomposable Cores — `directProd` (L49), `IsCore` (L59), `Incomparable` (L64), `relProd` (L70), `IsLoopedPoint` (L76), `Indecomposable` (L83), +9 more |
| [`Defs.lean`](Defs.lean) | 104 | Okrasa–Rzążewski (2019/2021), Conjecture 3: Direct Product of Incomparable Indecomposable Cores — `directProd` (L49), `IsCore` (L59), `Incomparable` (L64), `relProd` (L70), `IsLoopedPoint` (L76), `Indecomposable` (L83), +1 more |
| [`FiberPinning.lean`](FiberPinning.lean) | 416 | Fiber-Pinned Direct Products (Theorem 1) — `fiberPinnedAdj` (L39), `fiberPinnedGraph` (L48), `fiberPinned_connected` (L83), `fiberPinned_triangleFree` (L96), `fiberPinned_not_three_colorable` (L176), `coreMap` (L195), +10 more |
| [`Grotzsch.lean`](Grotzsch.lean) | 163 | The 11-Vertex Grötzsch Graph `μ(C₅)` — `GrotzschVertex` (L29), `grotzschVertexEquiv` (L36), `grotzschVertex_card` (L52), `c5Adj` (L57), `grotzschAdj` (L67), `grotzschGraph` (L76), +3 more |
| [`LowDegreeIndecomposable.lean`](LowDegreeIndecomposable.lean) | 287 | Low-Degree Direct Indecomposability and Finite Graph Cores — `exists_core` (L30), `indecomposable_of_core_deg_le_three` (L181), `K3_connected` (L255), `K3_isCore` (L259), `K3_not_two_colorable` (L267), `K3_indecomposable` (L277) |
| [`Solution.lean`](Solution.lean) | 76 | Disproof of Conjecture 3 of Okrasa and Rzążewski (`arXiv:1906.08371v3`) — `corollary_grotzsch_counterexample` (L44), `answer` (L62), `main_target` (L66) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms OkrasaRzazewski1906.main_target'
```
