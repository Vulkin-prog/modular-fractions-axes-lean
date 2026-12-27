# Changes from version 1

## §§1, 10 · Proof details

The selected order is an explicit floor. A factorization for two arbitrary orders proves global optimality and classifies all ties, including the endpoints. This sharpens the presentation of the adjacent-order argument.

## §5 · Pointwise estimate

- Test the variation on arbitrary finite sets of edges in the integer line. Disjoint segments show directly that passing to a subsequence does not increase variation. The exact geometric estimate $4\|\alpha\|_{\mathbb R/\mathbb Z}\,|\sum b_j e(j\alpha)|\le \operatorname{Var}(b)$ follows by translation and the sine bound. At an integral frequency the identity still holds.
- After Möbius inversion write the norm of the uncut sum as at most one plus its positive excess over one. Charge the unit once per divisor of $n$. The excess has both the length bound $Z/f$ and the geometric bound for **all** $f$. This avoids a separate tail at $f>Z$.
- Use signed coordinates $(mz+tNq/H)/(qu)$ and split into unit strips on either side of zero. Equal strip and sign imply equal product since the differences of coordinates are integers. The nonzero residue forces the product to be nonzero even for a nonunit. The number of representations is bounded by the divisor count of its absolute value. Harmonic summation replaces the dyadic shells.
- One allowance bounds $\tau$ up to $Y^{2A+2}$ and $1+\log(2Y)$. Its fourth power suffices in (pt), and its $(a+9)$-th power in (bigtwo). The constants after absorbing these powers are uniform in all rows and representatives. Only $N\le Y$ and the lower bounds on $Y,H$ are needed from the scale restrictions here.

## §5 · Real sums of fractions

Take $M=\lfloor L\rfloor+1$. The square of the norm of
$$\sum_{0\le j<M}e(jy/6)$$
is at least $M^2/4$ whenever $|y|\le1/L$. All terms then have real part at least $1/2$. Expanding this square produces only the differences of sample indices. The noncentral products $n\,\mathrm{round}(\theta/n)$ are handled by the same unit strips as in the modular estimate. In the central part one factor of the product retains decay in the difference of the sample indices, with harmonic loss. The remaining factors use the length bound.

This replaces the integral against a smooth autocorrelation for (near). It allows arbitrary translates of the integer intervals and any positive number of fractions. The original form with real intervals contained in $[-H,H]$ and at least two entries is a separate corollary. No change of the hypotheses in the published statement is required.

## §7 · Shortening

The step from (K) to (shrunk) holds for any finite set of positive moduli, arbitrary nonnegative modulus weights and any finite positive measure in the real variable. In particular the weights and the measure are unchanged in the shortening. The norm is the real root of the sum of integrals of the appropriate powers. Integrability is established in the proof.

- Use Bézout's identity to permute the nonzero residues by $xf\overline r$ when $r$ is coprime to the modulus. The other moduli have zero contribution before the comparison.
- Use $H'=\max(1,H/f)$ also for $f>H$, where the restricted rows vanish. This replaces a sum depending on the support by the full divisor sum. The inequalities for $Y'$, $H'/Z'$ and the moment budget continue to hold.
- Jensen's finite power inequality followed by integration gives the exact factor $\tau(r)$. The proof only needs roughness for the shortened rows. The stated result follows from roughness of the original rows. No minimality or attainment of $K$ is used. The proof of Proposition 4.1 below supplies a bounded constant in (K).

## §§5–6 · Summing the cost of the missing residue

- The harmonic estimate works with a continuously differentiable cutoff. A uniform Riemann sum estimate followed by Möbius inversion treats every scale. The coefficient is identified by evaluating a constant test function at a mesh whose denominator equals the full product. This avoids a separate Euler product computation. The change of variable for the reciprocal cutoff is performed on a compact interval away from zero.
- For a nonzero signed numerator the sign of the new divisor is forced. Keeping its absolute value converts the weight to the reciprocal cutoff and leaves both removed zero residues explicit. The orthogonality identity allows a nonunit additive argument.
- A telescoping kernel with weights $1/i-1/(i+1)$ controls the singular sum over all lists, including repeated denominators and zero numerators. It also covers $U<1$ without a separate bound. The weighted comparison requires primitivity and pairwise coprimality only on the support of the multiplying weight. It holds for arbitrary bounded complex weights there.
- The result controls the difference of the two sums in §6. The estimate for the new sum is combined with this comparison in the proof of the full moment.

## §6 · Deterministic separation of the pairs

The averaging over random signs in (signpair) can be replaced by an explicit average over one residue for each unordered pair of rows. Choose any integer $M>2N$. For an edge $i<j$, use additive characters of opposite signs on the two divisor sums, retaining the Möbius factor at $i$. Orthogonality then forces the two divisors to agree as integers, since both are strictly less than $M$. The row multiplier has size at most $\tau(n)^{s-1}$. The formula applies to any function of the entire list, even if some denominators coincide. No extra independence premise or constant is needed.

## §6 · Uniform Fourier separation

For the auxiliary variables $z=Sy$ and $l=\log(P/N^s)$ take the compact family with parameters $(-T/S,U/(dS))$. The second parameter stays bounded away from zero even when $d$ is negative. A smooth bump in $l$ and the support of $W$ now confine both variables to a single rectangle. Fubini gives either order of the two one-dimensional transforms. Decay of order $2j$ in each variable taken separately implies a product of two bounds of order $j$. This also proves absolute integrability for the inversion. Changing $u$ to $t/S$ gives exactly the factor $1/S$ of (ftswitch).

The original support can have gaps. The interval hull of each nonzero row preserves its diameter, whereas the primitive restriction stays in the weight. The identity $W(|x|)=W(x)+W(-x)$ lets the two signs use a common finite range before we separate the rows. The list formulas still hold on added lists with noncoprime denominators. No new divisor switch is applied to those lists.

## §6 · The moment before and after the switch

The integration argument first uses only finiteness of the frequency measure and its characteristic function. This makes the contribution of the lists with a shared denominator factor explicit and keeps it unchanged through the switch. Conjugation of a row sends each difference at $j$ to a conjugate difference in reverse order at $-j-1$. There is no cost in variation. Interchanging the inverse Fourier integrals with the finite expansion uses the integrability of each slice established in the inversion proof.

## §6 · Positive integral over each block

Take the ceiling of the binary logarithm of each positive modulus, beginning with index zero at modulus one. The final block may stop before its upper endpoint. The comparison with the positive integral holds for any subset of a block. Integrability is established before interchanging sums and integrals. The two signs are combined only after the estimate at fixed Mellin frequency. This permits signed and complex coefficients in each arithmetic row.

## §6 · Reducing the exponent without truncating the frequency

Apply Lemma 5.1 at the enlarged scale $Y(1+|u|)$. For an exponent at most one this costs at most $1+|u|$ on each of two factors. Bound the other $2k-2$ factors by the largest modulus to that power, then by the sum of those powers. The weight $(1+|u|)^{-6}$ still leaves $(1+|u|)^{-4}$. This works at $k=1$ as well, even when all row sums vanish. No truncation or estimate for the discarded tail is needed.

## §6 · The weighted lower moment from nested intervals

For a nonnegative function $g$, suppose the integral on $[-m,m]$ is at most $Am^2$ at each positive integer $m$. Majorize the quartic weight on $[-N,N]$ by the sum of $m^{-4}$ times the indicators of those intervals up to $m=N+1$. The term with $m=1+\lfloor |u|\rfloor$ suffices pointwise. A telescoping bound on $\sum m^{-2}$ gives an integral at most $2A$ on the whole line. Dilation supplies the required quadratic growth for the sharp moment. The case $k=0$ follows separately from the exact mass, retaining every nonzero residue.

## §6 · The three terms and the original coprime contribution

For each active block, $DT\le MU$ and $U\le DS$ suffice to give $N^2\mathcal B_{k-1}(D,S)\le M\mathcal B_k(Q,T)$ with exactly the same $M\ge1$. The argument includes $k=1$. An explicit common polynomial in the original scale controls the secondary scales, the logarithmic count and all divisor weights. The final estimate is for the sum before switching, on arbitrary normalized rows. In particular it applies to the conjugate rows of the moment. Only the sharp-interval induction hypothesis at order $2k-2$ is used.

## §7 · A marked vertex

Use the graph contraction on the full finite sum of nontrivial assignments. One endpoint must have least common multiple different from one. Summing over the choice of that endpoint costs the number of vertices. The square sum at the marked endpoint can then be restricted to the exceptional labels, including the small-label case. The bound is valid for arbitrary finite sets of positive labels. The Möbius weights can first be left intact.

## §7 · Signs and exceptional divisors

On each edge the label runs from $1$ to $\lfloor 2N\rfloor$. The Möbius product imposes pairwise coprimality exactly. Only after removing the all-ones assignment is absolute value taken. The row at the marked vertex has least common multiple different from one. If it is at most $p_0$, the row vanishes on the rough support. Thus at every point the error is bounded by $2k$ times the product of the square root over $r>p_0$ and $2k-1$ copies of the full square root, without a residue average or any loss.

## §7 · Weighted powers

For a finite sum $\sum_i w_i f_i$ with $w_i>0$ and $f_i\ge0$, let $c_i>0$ satisfy $\int f_i^k\le H c_i^k$. Apply convexity of $x^k$ to $f_i/c_i$ with weights proportional to $w_i c_i$ and then integrate. This gives $H(\sum_i w_i c_i)^k$ for the moment of the sum. The proof treats an empty set separately. The application takes $c_i=b(i)^2$ from Lemma 7.1.

## §7 · No lower-order square function for the shared terms

Write $s=2k$. Let $U$ be the full square sum, $V$ the one with $r>p_0$. For any $a>0$, either $s\sqrt V\le a\sqrt U$ or $\sqrt U\le(s/a)\sqrt V$. Hence

$s\sqrt V(\sqrt U)^{s-1}\le aU^k+s(s/a)^{s-1}V^k.$

Split each square sum at $R=N/Z$. The same long part bounds both long sums. Jensen and Lemma 7.1 control the two short parts. First choose $a$ small using the total of the convergent series $\sum_r\tau(r)^{s-1}b(r)^2$, then choose $p_0$ using its tail. Each short term costs at most one eighth of the putative bound. This replaces both the Euler product for the nontrivial assignments and the interpolation between orders $2k$ and $2k-2$. It gives a direct linear absorption at order $2k$. Proposition 6.1 still uses the preceding order.

## §7 · Finite descent on the moment coefficient

The starting coefficient may depend on the scale bound. Proposition 6.1 and the long-divisor estimate give a number D independent of that bound. The two short terms send any admissible coefficient L for the full power to D + L/4. Increase the initial estimate to n + 2D + 2 with n a natural number. Each step removes at least one unit of n, down to 2D + 2. This replaces the choice of a least admissible norm constant and leaves the measure and Q,T fixed throughout.

## §7 · Restoring the coefficients

Dividing by small primes produces the exact finite partition by smooth factors. Both parts, above and below N/Z, admit the same weight r^(−η). For short divisors use the elementary divisor bound with exponent 1/2. For long divisors use r ≤ 2N to pay for r^η from the unused N^η in the cost. Thus only one convergent sum over integers supported on a fixed set of primes is needed. The logarithmic count of smooth integers and the truncation in the real variable can be omitted.

## §4 · Two weight assumptions can be removed

The final two bounds hold for any nonnegative Schwartz weight with compactly supported Fourier transform. The smooth version works for any nonnegative smooth modulus cutoff supported in a compact subinterval of the positive axis. Neither weight needs a lower bound in these conclusions. The proof uses fixed auxiliary majorants in the induction. In the real variable a normalized bump of integral two supported in [−1/6,1/6] gives the square of a Fourier transform. Plancherel expresses its transform as an autocorrelation, supported in [−1/3,1/3]. The integral is normalized by 1/T exactly as in the paper.

## §8 · A deterministic block inequality

The zero-frequency estimate uses the fourth-power decay weight already available in §6. The denominator-block inequality follows by adding one block at a time. For complex numbers u and v the parallelogram identity and convexity give
2(|u|^(2k) + |v|^(2k)) ≤ |u+v|^(2k) + |u−v|^(2k).
After aggregation, choose the better sign. This choice is common to all moduli and all residues, so the resulting rows are admissible. There is no need to construct independent random signs.

## §8 · Denominator maximum

The full level costs no extra factor. The selected interval may vary with the modulus and residue. Bounding the loss for the levels by a small power of the scale gives the same short-row budget as at frequency zero.

## §8 · No variation loss at a numerator cut

In the v1 proof a restriction to an interval costs at most a factor three in variation. For each finitely supported row, the clipped sequence is the original sequence sampled along a nondecreasing map. Map every integer to itself inside the interval. Below and above, choose fixed indices beyond the support, one on either side. Each new difference is a sum of old differences over an interval disjoint from all the others. Both the supremum and total variation are nonincreasing. The best factor is one, with equality when the interval already contains the support.

## §8 · The reduced estimate beyond the comparison N ≤ Q

The proof for reduced fractions first keeps the loss as a small power of 3 + Q + H + N. This removes the need to compare N with Q at this stage. At k = 1 it permits any one common numerator interval, since clipping to that interval preserves variation.

## §8 · Independent signs in the two intervals

The full result, with a small power of 3 + Q + H + N, permits separate numerator and denominator intervals on the positive and negative sides of the numerator. Each interval can depend on the pair (q,x). At order two the two numerator intervals must each be common to all indices. The restriction N ≤ Q is unnecessary with this scale. The standard parameter range recovers the original Q^ε form.

## §2 · Left endpoint

The optional row n = N can be separated before the estimate. Its absolute value is at most 3H, and its moment contributes at most 2Q(3H)^(2k). This is within the stated bound because H ≤ N. Both conventions and the k = 1 restriction have been checked.

## §9 · A finite approximation of the counting function

For an interval of length `y` with `0 ≤ y ≤ X`, write `C` for the number of shifts `s ∈ ℤ` with `0 < x+s ≤ y`. On a grid of size `b = (p+1)l`, normalize the `2(p+1)`-th power of a geometric sum to have total mass one. Add or remove `w` cells at each end of the grid interval. If `(p+1)² ≤ w`, `2w ≤ b ≤ X` and `2X³ ≤ w^(p+1)`, the two centered sums bracket `C-y` up to `4w/b` on each side. The proof uses disjoint half-open cells and applies even when either endpoint is integral. This is the first step of a finite alternative to the transformations of §9.

## §9 · Common rows for the grid

In the finite expansion leave a single numerator variable free. It runs over consecutive frequencies, including a possible zero that disappears on centering. The row equals `β n / 5` for `0 < |h| ≤ b` and zero elsewhere. Four jumps and the supremum cost at most one. Partial summation absorbs the phase of a grid translation using the same closed maximum for every grid point. At index `s` the resulting factor is at most `5(1+8|s|)/l`.

## §9 · The moving upper endpoint

For each grid index the condition on `u/n` cuts an initial segment out of the denominator interval. Thus summation in the opposite order works uniformly in the choice of the endpoint. If `u ≤ R N` and `bR+w ≤ A`, the total cost per centered grid is at most `135 A²/l` times one and the same maximum for the denominator block.

## §9 · Complex coefficients and congruence counting

For real numbers `v−D ≤ f ≤ u+D` one has `|f−u| ≤ u−v+3D`. The two common rows for `β` and `|β|` therefore suffice for arbitrary bounded complex coefficients. The count equals the cardinality of an explicit finite set of positive integers in the progression, including the upper endpoint. The factor `1_{(mn,q)=1}` is built into the remainder, so this also proves vanishing when `m` shares a factor with `q`.

## §9 · Sampling at the reduced class

The residue `a/m` is injective for `1 ≤ m < q` coprime to `q` whenever `a` is reduced. The proof uses the full set of nonzero residues on the large-sieve side. The two factors of `Q` in the resulting power bound come from the weight `1/q` and the simplification `Q+N^(2k)/Q ≤ 2Q`.

## §9 · The power cost of a block

Write `R = X/(QMN)` on the current block. For `w ≤ 4R` use the unit counting error. Otherwise take `l = ⌈w²/R⌉`. Squaring the grid cost and multiplying by its frequency width gives an upper bound of `2430² (p+1)^5 w^6 R`. The available power saving covers this cost and the target factor `1/w` if `X^ε w^(8k) ≤ U^(k−1)` with `U` the input saving on `M`. The argument uses real suprema, including a proof of boundedness. No assumption of attainment in the real endpoint is required.

## §9 · Theorem 9.1 and the saving exponent

The grid proof gives every `0 < c < σ(k−1)/(8k)` in place of `c = σ/200`, for fixed `k ≥ 2`. In particular `σ/17` works for every such `k`. Choose an intermediate exponent `η` strictly above `c` and below that threshold. Use `w = ⌊X^η⌋` and a fixed kernel order `p+1` with `η(p+1) ≥ 4`. A sufficiently small moment loss `ε > 0` has `ε + 8kη ≤ σ(k−1)`. The remaining two dyadic logarithms are absorbed by `X^(η−c)`. Both the original exponent and the whole open range are checked with the original constraints on `M,N,Q`. No claim of optimality is made.

## §10 · Input from Iwaniec (1971)

The inequalities with the full signed sums over the Rosser supports are available for both signs. The main terms can be compared with the case of all primes. The imported results concern the 1971 paper. The form of the error term quoted in the manuscript is from 1980. The next two steps give a separate proof for the remainder. The pinned Zeta23 and LeanLab dependencies emit deprecation and linter warnings under Lean 4.37.1. The selected port here builds without local warnings.

## §10 · An exact route to the remainder

The ordinary Rosser supports admit a deterministic split when the two length bounds satisfy `M N ≥ y T`, for sieve level `y` and slack `T ≥ 1`. Place each prime above `T` on the left if it fits and on the right otherwise. At each step the square of the next prime is at most the current level. For the remaining small primes take the longest fitting prefix on the left. If a tail is left, the unused budget there is smaller than `T`, so the whole tail fits on the right. Only the decisions above `T` need to be recorded. With a fixed positive power of `X` for `T`, their number is bounded independently of `X`.

A finite Fourier identity separates equality at cost one. Integer comparison then costs one per binary digit. Ranking the possible keys permits arbitrary real comparisons without a separation hypothesis. The coefficients in these identities may be complex. The aim is to feed the resulting logarithmic losses into the power saving of §9.

## §10 · Exact separation of the Rosser remainder

The finite split gives a direct alternative to importing the bilinear version of the 1980 sieve. For a fixed integer `l` with `T^l > y`, the extra cost is at most the number of binary words of length at most `l` times `(2+2 log X)^(31+6l)`. This crude upper bound on the sum of absolute coefficients is sufficient because Theorem 9.1 saves a power. It is independent of the number of terms in the representation.

For each word the two factor lists determine the original divisor uniquely. The suffix of small primes is recovered by concatenation. Its Rosser tests reduce to two maxima, one for each list, with the parity of the first list selecting the parity on the second. There is no truncation of the suffix and no averaging over the level. Squarefreeness supplies the identity for the Möbius sign. Applying the bilinear theorem to each separated term gives a nonnegative function of the modulus alone which majorizes the absolute signed error simultaneously for every reduced class and every endpoint in `[0,X]`. Its dyadic sum is eventually at most `X^(1-c)` for any fixed `0<c<σ(k−1)/(8k)` in the bilinear window, subject to `Rosser.Room`. These are statements about the remainder. The next calculation treats the main terms.

## §10 · Main terms and endpoints

At level `y=X^b`, use the upper sieve with cutoff `X^(b/3)`. The value at ratio three yields exactly the same leading coefficient `2/b`. For the lower bound the formula `(2/b) log(b/a−1)` holds throughout `2 ≤ b/a ≤ 4`. The uniform calculation retains the finite product over divisors `p|q` with `p≥X^a`. Its distance from one is at most the number of these primes divided by `X^a`, and the number is bounded in terms of `a>0` alone for `q≤2X`.

The exact count on `(u,v]` is compared with the required count on any set between `(u,v)` and `[u,v]`. On the upper side one may have to add the left endpoint and the unique possible prime below the cutoff in that class. On the lower side one may have to remove the right endpoint and the integer one. These give separate additive costs of at most two, also when the class is specified by a noncanonical natural representative.

## §§1 and 10 · A wider range in Theorem 1.2 and a quantitative choice

Both the prime and rough-number bounds hold outside one set of at most `8 Q X^(−δ)` moduli. The same proof allows `D/4 ≤ z < D/2` in Theorem 1.2 with the same expression for the lower coefficient, where `D=μ+ν`. Indeed, after replacing `D` by a slightly smaller `b>2z`, the ratio `b/z` is still at most four, the end of the first formula for the lower sieve function.

One can also keep `b` fixed and specify the saving. Take `0<b<D`, `b/4≤z≤b/2` and any
`0<δ<(k−1) min(μ,D−b)/(16k)`.
The two coefficients are then `2/b+ε` and `(2/b) log(b/z−1)−ε`. This uses `M=X^(μ−σ)`, `N=X^ν` and `T=X^(D−b−σ)`, where `16kδ/(k−1)<σ<min(μ,D−b)`. The savings for the bilinear estimate and the split are distinct. See `BrunTitchmarsh.tradeoff`.

The gap in the level comparison factors as
`(ω(k+2)−k)(k+1−ω(k+3)) / (k(k−1)(4−6(1−ω)))`.
This replaces the appeal to convexity by a finite identity and also gives the precise equality cases. The optimum is compared with every integral moment order `2j` for `j≥2`.

## §1 · Allowing the cutoff to vary with the modulus, class and interval

One exceptional set and one exponent `δ=δ(ω,ε)>0` suffice simultaneously for every `D/4≤z≤D/2`. With a fixed tolerance `ε/2`, a finite family of cutoffs `t<D/2` suffices. At each interior point use continuity of the lower coefficient to choose a slightly larger cutoff, then a neighborhood of the point on which the same choice works. Near `D/2` the relaxed coefficient is nonpositive, so the count is automatically large enough. Extract a finite subcover, combine the exceptional sets by decreasing the exponent, and use that the count decreases with the cutoff. The upper bound uses the same exceptional set. This argument yields no assertion at zero tolerance.

The upper excess on arbitrary intervals follows directly from the signed error majorant, without a separate short-interval argument. The estimate relative to prime moduli is a power saving as well. If the total exceptional size is at most `8 Q X^(−δ)`, then its ratio to the number of primes in the block is eventually at most `X^(−δ/2)`. For a cutoff `X^(1/d)`, equality in the factor-count bound is possible only for a prime `d`th power at the endpoint. Here `d` is any positive integer.

## §2 · Auxiliary examples

The sampling inequality is verified after raising both sides to `2k` with an arbitrary positive loss exponent. This also covers `k=1` under the stated convention on the first maximum. In the example at `N=H=Q^(1/k)`, the zero-residue subsum over primes alone is eventually at least `Q^4/(8·12^(2k) log Q)`. At those parameters the expression multiplying the small power in Theorem 2.1 is exactly `2Q^3`.

All nine numbered results are proved in Lean 4.37.1. The proof of the two sieve bounds uses the Rosser sieve and exact separation of its remainder. The changes above concern the reasoning recorded in Lean. No change has been made to the published article.

## Independent comparison

The [comparison](statements.md) includes the moment bounds, the bilinear
estimate, the sieve bounds and consequences. The definition of the
transform on real Schwartz functions uses the complex Fourier transform
in both files. Importing the same Mathlib classes for complex scalars gives
the same elaborated definition before the proofs are compared.
