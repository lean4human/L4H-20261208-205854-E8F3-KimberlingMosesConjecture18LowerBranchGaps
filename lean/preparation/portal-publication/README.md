# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling–Moses Conjecture 18 on gaps between lower-branch indices

## Original statement

    Put $s_i=b_{3i+1}$ for $i\ge 0$ and let $L=\{i\ge 0:s_i=4i+2\}$. Prove that the set of gaps between consecutive elements of $L$ is exactly
    $$
    \{j-i:i,j\in L,\ i<j,\ L\cap(i,j)=\varnothing\}=\{1,2,3,4,5\}.
    $$
    The zero-based indices begin $1,5,7,10,13,14,17,\ldots$. The printed list $2,6,8,11,14,15,18,\ldots$ uses the one-based positions returned by Mathematica's Position, which give the same gaps.

## Source or original work

    Clark Kimberling and Peter J. C. Moses, Complementary Equations with Advanced Subscripts, Journal of Integer Sequences 24 (2021), Article 21.3.3. §5, Conjecture 18 and equation (16), printed p. 15. Theorem 17 is on pp. 13–14, and Program 7.4 is on p. 19.

## Definitions and assumptions

    The sequences $a=(a_n)_{n\ge 0}$ and $b=(b_n)_{n\ge 0}$ are strictly increasing sequences of positive integers. Their ranges are disjoint and together contain every positive integer. They satisfy $b_0=1$ and $a_n=b_n+b_{2n}$ for all $n\ge 0$.
