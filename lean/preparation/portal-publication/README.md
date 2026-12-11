# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting elements of trace zero with inverses of trace zero

## Original statement

    Determine, for every such $m$, the number of parameters
    $$
    N_m=\#\{w\in K^\times : T_m(w)=0,\ T_m(w^{-1})=0\}.
    $$
    Give the exact count by establishing the following formula. Let $(a_j)_{j\ge 0}$ be the integer sequence defined by
    $$
    a_0=2,\qquad a_1=-1,\qquad a_{j+2}=-a_{j+1}-2a_j\quad(j\ge 0).
    $$
    Then prove that
    $$
    4N_m=2^m-3-a_m.
    $$

## Source or original work

    Daniele Bartoli and Pantelimon Stănică, Reduced APN permutations and a disproof of the Galois-ring lifting conjecture, third preprint version, October 17, 2026. Section Eight, final paragraph, page Twenty Three. The trace family is defined in Theorem Two dot Four, page Five.

## Definitions and assumptions

    Let $m\ge 5$ be an odd integer and let $K=\mathbb{F}_{2^m}$. Write
    $$
    T_m(w)=\sum_{i=0}^{m-1}w^{2^i}
    $$
    for the absolute trace from $K$ to $\mathbb{F}_2$.
