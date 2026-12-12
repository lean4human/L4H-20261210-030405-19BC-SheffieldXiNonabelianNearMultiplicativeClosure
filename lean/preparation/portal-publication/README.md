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

## Source attribution

Authors: Nathan S. Sheffield, Zoe Xi

Location: arXiv:2507.14473v1, §4.2, final paragraph after the proof of Lemma 1, printed and PDF p. 9. §1.1, Lemma 1 and the paragraph immediately after it, printed and PDF p. 2.

Sheffield and Xi give the linear bounds for finite abelian groups in Lemma 1 on p. 2 and prove that case in §4.2 on p. 9.

Previous manuscript commit: `f196d6c4f31f0491e0e7981c05cba26c075e89ac`

## 中文题面

是否存在绝对常数 $K>0$，使下述结论成立？设 $G$ 为任意有限群，$S\subseteq G$ 非空，$\varepsilon>0$。假设
$$
\frac{\bigl|\{(a,b)\in S\times S:ab\in S\}\bigr|}{|S|^2}\ge 1-\varepsilon.
$$
是否必存在子群 $H\le G$，满足
$$
|H|\le (1+K\varepsilon)|S|,\qquad
|H\cap S|\ge (1-K\varepsilon)|S|.
$$
