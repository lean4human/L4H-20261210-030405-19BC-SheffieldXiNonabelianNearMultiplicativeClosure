# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nearly multiplicatively closed sets in finite groups (Sheffield–Xi Lemma 1)

## Original statement

    Is there an absolute constant $K>0$ with the following property? Let $G$ be any finite group, let $S\subseteq G$ be nonempty, and let $\varepsilon>0$. Suppose that
    $$
    \frac{\bigl|\{(a,b)\in S\times S:ab\in S\}\bigr|}{|S|^2}\ge 1-\varepsilon.
    $$
    Must there be a subgroup $H\le G$ satisfying
    $$
    |H|\le (1+K\varepsilon)|S|
    \qquad\text{and}\qquad
    |H\cap S|\ge (1-K\varepsilon)|S|.
    $$

## Source or original work

    Nathan S. Sheffield and Zoe Xi, Graphs With the Same Edge Count in Each Neighborhood, arXiv:2507.14473v1 (19 July 2025). §4.2, final paragraph after the proof of Lemma 1, p. 9. See also §1.1, Lemma 1 and the paragraph immediately after it, p. 2.

## Definitions and assumptions

    Products use the order $ab$ in $G$. The numerator counts ordered pairs, including pairs with $a=b$, so the ratio is the probability for independently and uniformly sampled $a,b\in S$. The subset $S$ is arbitrary and the same $K$ must work for all $G$, $S$, and $\varepsilon$.
