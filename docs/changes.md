# Changes from version 1

## §§1, 10 · Proof details

The selected order is an explicit floor. A factorization for two arbitrary orders proves global optimality and classifies all ties, including the endpoints. This sharpens the presentation of the adjacent-order argument.

## §5 · Pointwise estimate

- Test the variation on arbitrary finite sets of edges in the integer line. Disjoint segments show directly that passing to a subsequence does not increase variation. The exact geometric estimate $4\|\alpha\|_{\mathbb R/\mathbb Z}\,|\sum b_j e(j\alpha)|\le \operatorname{Var}(b)$ follows by translation and the sine bound. At an integral frequency the identity still holds.
- After Möbius inversion write the norm of the uncut sum as at most one plus its positive excess over one. Charge the unit once per divisor of $n$. The excess has both the length bound $Z/f$ and the geometric bound for **all** $f$. This avoids a separate tail at $f>Z$.
- Use signed coordinates $(mz+tNq/H)/(qu)$ and split into unit strips on either side of zero. Equal strip and sign imply equal product since the differences of coordinates are integers. The nonzero residue forces the product to be nonzero even for a nonunit. The number of representations is bounded by the divisor count of its absolute value. Harmonic summation replaces the dyadic shells.
- One allowance bounds $\tau$ up to $Y^{2A+2}$ and $1+\log(2Y)$. Its fourth power suffices in (pt), and its $(a+9)$-th power in (bigtwo). The constants after absorbing these powers are uniform in all rows and representatives. Only $N\le Y$ and the lower bounds on $Y,H$ are needed from the scale restrictions here.

Lemma 5.1 is proved in full. Lemma 5.2, the analytic moment, sieve input and estimates for prime counts remain open. The changes above concern the reasoning recorded in Lean. No change has been made to the published article.
