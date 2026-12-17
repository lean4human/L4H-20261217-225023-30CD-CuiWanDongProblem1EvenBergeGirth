# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cui, Wan and Dong’s Problem 1 on even Berge girth and DP coloring

## Original statement

    Let $H=(V,E)$ be a finite simple hypergraph with a nonempty vertex set, where $E$ is a set of subsets of $V$ and every edge has at least two vertices. Suppose $H$ has finite even Berge girth. Must there exist a positive integer $N$, which may depend on $H$, such that $P_{\mathrm{DP}}(H,k)<P(H,k)$ for every integer $k\ge N$?

## Source or original work

    Ruiyi Cui, Liangxia Wan and Fengming Dong, DP color functions versus chromatic polynomials for hypergraphs (I), arXiv:2602.06747v1 (2026). Problem 1 and the eventual inequality are on p. 2, the standing assumptions and proper colorings are on p. 3, and §2.2 defines the DP color function on pp. 4–5.

## Definitions and assumptions

    A Berge cycle of length $p\ge 2$ has $p$ distinct vertices $v_1,\ldots,v_p$ and $p$ distinct edges $e_1,\ldots,e_p$ with $\{v_{i-1},v_i\}\subseteq e_i$ for all $i$, cyclically indexed. The Berge girth is the minimum attained cycle length. An acyclic hypergraph has no finite girth. A proper coloring from the palette $[k]=\{1,\ldots,k\}$ assigns colors to all vertices and gives at least two vertices different colors in every edge. Its count is $P(H,k)$.
    
    Section 2.2 prints $V(H)$ in the domain inclusion. We use $\operatorname{dom}(\mathcal F)\subseteq E(H)$, as indicated by the natural cover and edge-deletion rule. A $k$-fold cover $\mathcal F$ is a family of partial maps to $[k]$, each with domain equal to an edge. Two distinct maps with the same domain must have disjoint function graphs. An edge may have an empty family. A coloring is allowed if its restriction to each edge differs from every forbidden map on that edge. The value $P_{\mathrm{DP}}(H,k)$ is the minimum number of allowed colorings over all $k$-fold covers. The natural cover forbids every constant map on each edge.
