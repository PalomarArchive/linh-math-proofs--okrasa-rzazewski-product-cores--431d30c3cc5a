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

end OkrasaRzazewski1906

end
