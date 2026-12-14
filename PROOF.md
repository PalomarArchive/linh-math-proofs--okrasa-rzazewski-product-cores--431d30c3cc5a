# Disproof of Conjecture 3 of Okrasa and Rzążewski via Fiber-Pinned Direct Products

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/okrasa-rzazewski-product-cores>
- **Source problem:** arXiv:1906.08371
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24878135>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We disprove Conjecture~3 of Okrasa and Rz\k{a}\.{z}ewski (*SIAM J. Comput.*, 2021; arXiv:1906.08371), which asserts that the direct product $H_1 \times H_2$ of any two connected, directly indecomposable, homomorphically incomparable cores is again a core. Starting from any finite, connected, triangle-free simple graph $M$ with chromatic number $\chi(M) \ge 4$ and any vertex $w \in V(M)$, we adjoin a single vertex $z$ to $K_3 \times M$ adjacent precisely to the fiber $K_3 \times \{w\}$ and pass to the core $B$ of the resulting graph. Product-colouring rigidity of $K_3 \times M$ forces $\chi(B) \ge 4$ and pins $z$ together with all three vertices of $K_3 \times \{w\}$ inside $B$. In $B$, the vertex $z$ has degree $3$, which blocks any nontrivial direct factorization of $B$, whereas the pinned fiber allows a non-injective fiber-collapse endomorphism of $K_3 \times B$. Taking $M$ to be the $11$-vertex Gr\"otzsch graph yields a counterexample pair $(K_3, B)$ with $|V(B)| \le 34$.

## Context, conventions, and main result

In their study of the fine-grained complexity of bounded-treewidth graph homomorphisms, Karolina Okrasa and Pawe\l{} Rz\k{a}\.{z}ewski~\cite{OR21} observed (Observation~20 of `arXiv:1906.08371v3`) that if a direct product $H_1 \times H_2$ with $H_1, H_2 \not\cong K_1^*$ is a connected non-trivial core, then $H_1$ and $H_2$ must be connected, homomorphically incomparable cores. Motivated by exhaustive computer checks confirming that $K_3 \times H$ is a core whenever $H$ is the Gr\"otzsch, Chv\'atal, or Brinkmann graph or any $4$-vertex-critical triangle-free graph on at most $14$ vertices---and noting a parallel in spirit to Hedetniemi's conjecture, disproved by Shitov~\cite{Shi19}---they asked whether the converse holds and posed the following conjecture (Section~5 of `arXiv:1906.08371v3`; see also Naserasr and Pujol~\cite{NP25} for recent sufficient conditions under which categorical products of cores remain cores):

\medskip
\noindent**Conjecture 3** (Okrasa--Rz\k{a}\.{z}ewski~\cite{OR21}).
*Let $H_1$ and $H_2$ be connected, indecomposable, incomparable cores. Then $H_1 \times H_2$ is a core.*
\medskip

We follow Section~2 of~\cite{OR21} for finite graphs, homomorphisms, cores~\cite{HN92}, and direct products, writing $K_1^*$ for the looped vertex. Following McKenzie~\cite{McK71} (Theorem~9 of~\cite{OR21}), *direct indecomposability* allows loops in candidate factors (finite symmetric binary relations $R, S$), whereas incomparable cores are automatically loopless simple graphs since every graph maps to $K_1^*$.

**Theorem.** 
Let $M$ be any finite, connected, triangle-free simple graph with $\chi(M) \ge 4$, and let $w \in V(M)$. Let $B_0(M, w)$ be the simple graph obtained from $K_3 \times M$ by adjoining one new vertex $z$ adjacent precisely to the three vertices of the fiber $K_3 \times \{w\}$, and let $B$ be a core of $B_0(M, w)$. Then $K_3$ and $B$ are finite, connected, directly indecomposable, homomorphically incomparable cores with $|V(B)| \le 3|V(M)| + 1$ whose direct product $K_3 \times B$ is not a core.

**Corollary.** 
Conjecture~3 of Okrasa and Rz\k{a}\.{z}ewski~\cite{OR21} is false. Explicitly, taking $M$ in Theorem~(thm:main) to be the $11$-vertex Gr\"otzsch graph of Mycielski~\cite{Myc55} yields a counterexample pair $(H_1, H_2) = (K_3, B)$ with $|V(H_1)| = 3$ and $|V(H_2)| \le 34$.

**Proof.** 
The $11$-vertex Gr\"otzsch graph (the Mycielskian of $C_5$, shown in Figure~2 of~\cite{OR21}) is finite, connected, triangle-free, and $4$-chromatic~\cite{Myc55}. Applying Theorem~(thm:main) with any vertex $w$ yields $|V(B)| \le 3 \cdot 11 + 1 = 34$.

The mechanism behind Theorem~(thm:main) is *fiber pinning*. Although $K_3 \times M$ itself is a core when $M$ is the Gr\"otzsch graph, it acts as a scaffold for a failure one level higher. Because $M$ is connected and $\chi(M) \ge 4$, the product-colouring theorem of Greenwell and Lov\'asz~\cite{GL74} forces every proper $3$-colouring of $K_3 \times M$ to use all three colours on every $K_3$-fiber. Adjoining a single vertex $z$ adjacent to one fiber $K_3 \times \{w\}$ therefore raises the chromatic number from $3$ to $4$ without creating triangles. Passing to the core $B$ of $B_0(M, w)$ must retain $z$ and all three vertices of $K_3 \times \{w\}$, which simultaneously forces $\deg_B(z) = 3 < 2 \cdot 2$ (blocking any nontrivial direct factorization) and preserves a multi-vertex $K_3$-fiber that collapses upon multiplying by a second copy of $K_3$. For the $11$-vertex Gr\"otzsch graph, the extension $B_0$ has $34$ vertices and its core $B$ satisfies $|V(B)| \le 34$, whereas the computer checks of~\cite{OR21} covered only $4$-vertex-critical triangle-free graphs on at most $14$ vertices together with the Gr\"otzsch, Chv\'atal, and Brinkmann graphs.

## Direct indecomposability at low minimum degree

A single degree obstruction certifies direct indecomposability for both factors $K_3$ and $B$: in any nontrivial factorization $G \cong R \times S$ of a connected non-bipartite core, neither factor can contain a loop or a vertex of degree $1$ (a leaf folds onto a sibling neighbour, or forces a $K_2$ component), so every vertex of $G$ would have degree at least $2 \cdot 2 = 4$.

**Lemma.** 
Every finite, connected, non-bipartite simple graph $G$ that is a core and contains a vertex $z$ of degree at most $3$ is directly indecomposable.

**Proof.** 
Since $G$ is connected and non-bipartite, $z$ is not isolated (otherwise $V(G) = \{z\}$, which is bipartite), so $z$ has a neighbour $y \sim_G z$. Let $\Phi \colon V(G) \to X \times Y$ be a relation isomorphism from $G$ onto the direct product of finite symmetric binary relations $(X, r)$ and $(Y, s)$. Since $z \in V(G)$, both $X$ and $Y$ are nonempty. Every relation-preserving map $T \colon X \times Y \to X \times Y$ transports via $\Phi^{-1} \circ T \circ \Phi$ to an endomorphism of the core $G$, and is therefore injective.

If $r(a, a)$ holds for some $a \in X$, then $T(x, b) = (a, b)$ preserves $r \times s$; injectivity of $T$ evaluated on $X \times \{\pi_2(\Phi(z))\}$ forces $X = \{a\}$, so $(X, r) \cong K_1^*$. Symmetrically, if $s(b, b)$ holds for some $b \in Y$, then $(Y, s) \cong K_1^*$.

Assume now that both $r$ and $s$ are irreflexive, and write $\Phi(z) = (a_0, b_0)$ and $\Phi(y) = (a_1, b_1)$, so $r(a_0, a_1)$ and $s(b_0, b_1)$ hold with $a_1 \ne a_0$ and $b_1 \ne b_0$. Because $\Phi$ is an isomorphism, the neighbourhood of $z$ in $G$ corresponds bijectively to $N_r(a_0) \times N_s(b_0)$, where $N_r(a_0) = \{x \in X : r(a_0, x)\}$ and $N_s(b_0) = \{b \in Y : s(b_0, b)\}$. Thus $|N_r(a_0)| \cdot |N_s(b_0)| = \deg_G(z) \le 3$, and since both factors are positive, at least one has size $1$. By symmetry between $(X, r)$ and $(Y, s)$, we may assume $N_r(a_0) = \{a_1\}$.

If $a_1$ admits an $r$-neighbour $a_2 \ne a_0$, define $T \colon X \times Y \to X \times Y$ by $T(a_0, b) = (a_2, b)$ and $T(x, b) = (x, b)$ for $x \ne a_0$. For any $(x, b)$ and $(x', b')$ with $r(x, x')$ and $s(b, b')$, irreflexivity of $r$ excludes $x = x' = a_0$; if $x = a_0 \ne x'$, then $x' = a_1 \ne a_0$ because $N_r(a_0) = \{a_1\}$, and $r(a_2, a_1)$ holds by symmetry of $r$ (and symmetrically if $x' = a_0 \ne x$). Hence $T$ preserves $r \times s$ and must be injective, contradicting $T(a_0, b_0) = (a_2, b_0) = T(a_2, b_0)$ with $a_0 \ne a_2$.

Otherwise $N_r(a_1) = \{a_0\}$ as well. Then the set $\{v \in V(G) : \pi_1(\Phi(v)) \in \{a_0, a_1\}\}$ contains $z$ and is closed under $G$-adjacency, so by connectivity of $G$ we have $\pi_1(\Phi(v)) \in \{a_0, a_1\}$ for every $v \in V(G)$. Because $r$ is irreflexive, $u \sim_G v$ implies $r(\pi_1(\Phi(u)), \pi_1(\Phi(v)))$ and hence $\pi_1(\Phi(u)) \ne \pi_1(\Phi(v))$, so $\pi_1 \circ \Phi$ is a proper $2$-colouring of $G$, contradicting that $G$ is non-bipartite.

## Proof of Theorem~(thm:main
)

**Proof (Proof of Theorem~(thm:main)).** 
Take $V(K_3) = \{0, 1, 2\}$ with adjacency $i \ne j$, and write $B_0 = B_0(M, w)$ on vertex set $(\{0, 1, 2\} \times V(M)) \sqcup \{z\}$, where $(i, u) \sim_{B_0} (j, v)$ if and only if $i \ne j$ and $u \sim_M v$, and $z \sim_{B_0} (i, u)$ if and only if $u = w$. Clearly $|V(B_0)| = 3|V(M)| + 1$.

We first verify that $B_0$ is connected, triangle-free, and not $3$-colourable. In $B_0$, the vertex $z$ is adjacent to $(i, w)$ for every $i \in \{0, 1, 2\}$; whenever $u \sim_M v$ and $(j, u)$ is reachable from $z$ for all $j \in \{0, 1, 2\}$, each $(i, v)$ is adjacent to $(i + 1 \bmod 3, u)$ and is therefore reachable from $z$. Connectivity of $M$ thus propagates reachability from $z$ to all of $V(B_0)$. Any triangle in $K_3 \times M$ would project via $(i, u) \mapsto u$ onto a triangle in $M$, which is impossible, while $N_{B_0}(z) = \{0, 1, 2\} \times \{w\}$ is an independent set because $M$ is loopless; hence $B_0$ is triangle-free. Finally, because $M$ is connected and $\chi(M) \ge 4$, the product-colouring theorem of Greenwell and Lov\'asz~\cite{GL74} implies that $K_3 \times M$ is uniquely $3$-colourable, so every proper $3$-colouring of $K_3 \times M$ has the same colour classes $\{i\} \times V(M)$ ($i \in \{0, 1, 2\}$) as the first projection. In particular, every proper $3$-colouring of $K_3 \times M$ uses all three colours on the fiber $K_3 \times \{w\}$, leaving no colour for its common neighbour $z$; therefore $\chi(B_0) \ge 4$.

Next we verify that $K_3$ and $B$ satisfy all hypotheses of Conjecture~3. The triangle $K_3$ is connected, non-bipartite, and a core (every endomorphism of a finite complete graph is injective, hence bijective), and every vertex of $K_3$ has degree $2 \le 3$, so $K_3$ is directly indecomposable by Lemma~(lem:low-deg). By Hell and Ne\v{s}et\v{r}il~\cite{HN92}, the core $B$ of $B_0$ is realized as an induced subgraph $B = B_0[S]$ ($S \subseteq V(B_0)$) admitting a surjective homomorphism $e \colon B_0 \to B$; in particular $|V(B)| = |S| \le 3|V(M)| + 1$, and $B$ is connected as the homomorphic image of the connected graph $B_0$. Since $B \subseteq B_0$ is triangle-free, $K_3 \not\to B$. Conversely, any homomorphism $B \to K_3$ would compose with $e \colon B_0 \to B$ to properly $3$-colour $B_0$, contradicting $\chi(B_0) \ge 4$; hence $B \not\to K_3$ (so $K_3$ and $B$ are incomparable, and $B$ is non-bipartite). On $B_0 \setminus \{z\} = K_3 \times M$, the first projection $(j, u) \mapsto j$ is a proper $3$-colouring, and for any $j_0 \in \{0, 1, 2\}$ this projection extends to a proper $3$-colouring of $B_0 \setminus \{(j_0, w)\}$ by assigning colour $j_0$ to $z$. Because $B = B_0[S]$ is not $3$-colourable, neither $z$ nor any $(j_0, w)$ can lie outside $S$. Thus $z \in S$ and $(0, w), (1, w), (2, w) \in S$, giving $N_B(z) = \{(0, w), (1, w), (2, w)\}$ of cardinality $3$. Applying Lemma~(lem:low-deg) shows that $B$ is directly indecomposable.

It remains to show that $K_3 \times B$ is not a core. For each $i \in \{0, 1, 2\}$, define the fiber-collapse map $c_i \colon V(B_0) \to V(B_0)$ by
\[
  c_i(j, u) = (i, u) \qquad \text{and} \qquad c_i(z) = z.
\]
Whenever $i \ne i'$ in $K_3$ and $p \sim_{B_0} q$, we have $c_i(p) \sim_{B_0} c_{i'}(q)$: if $p = (a, u)$ and $q = (b, v)$, then $u \sim_M v$ gives $(i, u) \sim_{B_0} (i', v)$; if $p = z$ and $q = (b, w)$ (or vice versa), then $z \sim_{B_0} (i', w)$ (respectively $(i, w) \sim_{B_0} z$). It follows that the map
\[
  F \colon V(K_3 \times B) \to V(K_3 \times B), \qquad F(i, b) = \bigl(i,\, e(c_i(b))\bigr),
\]
is an endomorphism of $K_3 \times B$. Since $(0, w)$ and $(1, w)$ are distinct vertices of $B$ satisfying $c_0(0, w) = (0, w) = c_0(1, w)$, we obtain
\[
  F\bigl(0, (0, w)\bigr) = \bigl(0,\, e(0, w)\bigr) = F\bigl(0, (1, w)\bigr).
\]
Thus $F$ is not injective, and $K_3 \times B$ is not a core.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.24878135>.

## References

- **[GL74]** D.~L. Greenwell and L.~Lov\'asz, *Applications of product colouring*, Acta Math. Acad. Sci. Hungar. **25** (1974), no.~3--4, 335--340. `doi:10.1007/BF01886093`

- **[HN92]** P.~Hell and J.~Ne\v{s}et\v{r}il, *The core of a graph*, Discrete Math. **109** (1992), no.~1--3, 117--126.

- **[McK71]** R.~McKenzie, *Cardinal multiplication of structures with a reflexive relation*, Fund. Math. **70** (1971), no.~1, 59--101. `doi:10.4064/fm-70-1-59-101`

- **[Myc55]** J.~Mycielski, *Sur le coloriage des graphs*, Colloq. Math. **3** (1955), no.~2, 161--162.

- **[NP25]** R.~Naserasr and C.~Pujol, *On core of categorical product of (di)graphs*, arXiv:2505.07463 (2025).

- **[OR21]** K.~Okrasa and P.~Rz\k{a}\.{z}ewski, *Fine-grained complexity of the graph homomorphism problem for bounded-treewidth graphs*, SIAM J. Comput. **50** (2021), no.~2, 487--508; extended abstract in SODA 2020, pp.~1578--1590; arXiv:1906.08371.

- **[Shi19]** Y.~Shitov, *Counterexamples to Hedetniemi's conjecture*, Ann. of Math. (2) **190** (2019), no.~2, 663--667.
