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
