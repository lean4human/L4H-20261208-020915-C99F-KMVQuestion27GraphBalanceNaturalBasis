# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kaygorodov–Martín González–Viruel Question 27 on natural-basis independence of graph balance

## Original statement

    Let $k$ be any field and $A$ a finite-dimensional evolution algebra over $k$, possibly degenerate. For any natural basis $B=(e_i)_{i\in I}$, let $\Gamma(A,B)$ be its directed graph: there is an arrow $i\to j$ exactly when the coefficient of $e_j$ in $e_i^2$ is nonzero.
    
    For a directed graph $\Gamma$, a path of length $n\geq 0$ consists of vertices $v_0,\ldots,v_n$ and actual arrows $a_1,\ldots,a_n$ of $\Gamma$, where $a_i$ is either $(v_{i-1},v_i)$ or $(v_i,v_{i-1})$. It is a cycle when $v_0=v_n$. Its signed balance and the graph balance are
    $$
    b(\gamma)=\#\{i:a_i=(v_{i-1},v_i)\}-\#\{i:a_i=(v_i,v_{i-1})\},\qquad
    b(\Gamma)=\gcd\{|b(\gamma)|:\gamma\text{ a cycle in }\Gamma\}.
    $$
    All finite cycle lengths and repetitions are included. The displayed cardinality formula counts a loop in both sets, and the gcd of all zero values (or the empty set) is zero.
    
    Is it true that for any two natural bases $B,F$ of $A$,
    $$
    b(\Gamma(A,B))=b(\Gamma(A,F))?
    $$

## Source or original work

    Ivan Kaygorodov, Cándido Martín González, Antonio Viruel, Evolution algebras: a survey of results and a list of open problems, arXiv:2610.22248v1 (2026), §2.2.4, Question 27 (Basis-independent graph invariants), final question, p. 24; §1.1, p. 3.

## Definitions and assumptions

    The product is a commutative bilinear map $A\times A\to A$, and a natural basis consists of basis vectors satisfying $e_i e_j=0$ whenever $i\ne j$. The field is arbitrary, and there are no restrictions on the annihilator, perfection, characteristic or connectivity. The signed paths retain actual arrows, including antiparallel choices, as in Definitions 2.1, 2.2 and 2.4 of arXiv:2607.15154v1.
