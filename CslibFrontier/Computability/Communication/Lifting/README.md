# Constant-overhead lifting with balanced Index

Write $B_q(a,Y)=\mathbf 1[a\in Y]$ for $a\in[q]$ and $Y\subseteq[q]$ of size
$q/2$. Alice gets the addresses, Bob gets the sets, and the two players must
output a valid answer for the vector of membership bits.

**Theorem.** For every promise search relation $R$ on $m$ bits,

$$
D^{\mathrm{cc}}(R\circ B_8^m)
\ \le\ 50\,672\,D_{\mathbb R}(R\circ B_{16}^m).
$$

A bit protocol charges one unit for a bit sent by either player. A real protocol
charges one unit for testing $u(x)<v(y)$ with arbitrary local real functions
chosen according to the transcript. Both are deterministic binary trees with
an answer at each leaf. We allow all answers outside the promise on the logical
string.

[Balanced16.lean](Balanced16.lean) proves a stronger statement. Given a depth-$c$
comparison tree, fix $I\subseteq[m]$ of size at most $2^{50\,000c}$. The bit
protocol looks only at the smaller inputs on $I$. For **every** completion of
the lookup bits outside $I$, the original tree gives the bit protocol's answer
on some pair of inputs realizing that completion. The pair may vary with the
completion. The answer stays fixed.

This last quantifier matters. A set of even-parity strings can realize both
values of every coordinate while missing half the cube. To handle arbitrary
answer sets, we need to realize entire strings in the same rectangle.

## How four bits suffice

The proof uses two encodings of a four-bit address. On $I$, three bits encode
Alice's smaller address and one is free. Bob copies each entry of his smaller
table twice, after accounting for the encoding. The eight-entry table has
four ones, so the sixteen-entry table has eight.

Outside $I$, write the four bits as $(x_0,x_1,w)$ with $w\in\mathbb F_2^2$.
Bob uses a table of the form

$$
Y_{b,j,t}(x_0,x_1,w)=x_b\oplus\langle j,w\rangle\oplus t,
\qquad b,t\in\{0,1\},\quad j\in\mathbb F_2^2.
$$

Flipping $x_b$ toggles the answer, so these tables are [balanced](MaskTable.lean)
too. The two reads share the same $w$. This is what allows us to work with
sixteen addresses. The next estimate controls the dependence caused by sharing.

### The masked fourth moment

Pick independent uniform $j,k\in\mathbb F_2^2$ and bits $s,t$. Let $U$ record
$(j,s)$ and $(k,t)$. Draw $w$ uniformly and set

$$
x_0=s\oplus\langle j,w\rangle,\qquad
x_1=t\oplus\langle k,w\rangle.
$$

The address is uniform. For a function $f$ of the address let $Mf(U)$ be its
mean over $w$. Expanding in the Walsh basis gives

$$
Mf(U)=a+(-1)^s F_j+(-1)^t G_k+(-1)^{s+t}H_{j+k}.
$$

Here $a=\mathbb E f$ and the three coefficient families correspond to the
nonempty choices of data bits in a Fourier character. A character involving
only the mask averages to zero unless it is constant. Put
$V=\sum_j(F_j^2+G_j^2+H_j^2)$. The key observation is that **$j,k,j+k$ are
pairwise independent**. Averaging the fourth power over $s,t$ leaves a mixed
term $24aXYZ$ with $X=F_j,Y=G_k,Z=H_{j+k}$. Summing the three cyclic squares
$(aX-4YZ)^2$ bounds this term by
$a^2(X^2+Y^2+Z^2)+16(X^2Y^2+Y^2Z^2+Z^2X^2)$. Averaging over $j,k$ now gives

$$
\mathbb E (Mf)^4\le (a^2+\tfrac78 V)^2
\le \left(\sum_S \theta^{|S|}\widehat f(S)^2\right)^2,
\qquad \theta=(99/100)^2,
$$

since $\theta^4\ge 7/8$. See the [scalar estimate](MaskMoment.lean) and
[one-block calculation](MaskLocal.lean). The same inequality holds on a product
of blocks. Expand one block at a time, apply Cauchy–Schwarz to the cross terms,
and use that the [degree weights multiply](MaskEnergy.lean) under this
[partial Fourier expansion](MaskFourth.lean).

### Hitting every completion

Define the smoothed influence $J_i(f)$ by restricting the last Fourier sum to
sets meeting block $i$. For $0\le f,g\le1$ on addresses and probes, respectively,
the [one-sided hitting lemma](MaskHit.lean) applies when

$$
2^{256}\sum_i J_i(f)^2 < (\mathbb E f)^4(\mathbb E g)^4 .
$$

Then some address and probe in the two supports give zero in every coordinate.
XORing the probe offsets with any prescribed string preserves their density and
gives that string instead.

To see the connection, set $h=Mf$ and choose independently in each block which
of its two revealed bits to read. This gives a uniform probe $P$ consistent
with the address. Write $E_i$ for averaging out reveal $i$. The [local
estimate](TagStep.lean) and its [product form](TagProduct.lean) give

$$
(\mathbb E h)^4(\mathbb E g)^4
\le \mathbb E[h(U)g(P)]+2^{256}\sum_i\mathbb E(h-E_i h)^4 .
$$

The fourth-moment bound applied after centering on block $i$ makes the last
expectation at most $J_i(f)^2$. Thus the joint expectation is positive.
No influence condition on the retained columns is needed.

## Paying for the simulation

When $c=0$, every string can be realized and the fixed output suffices.
Suppose $c\ge1$. Set $J=336c$, $\epsilon=1/128$ and
$u=(1-\epsilon)^J\epsilon^c$.

1. **Split the comparisons.** Sort the public rows by Alice's current real
   value and halve them. Use $2^J$ identical copies of each row to avoid rounding.
   If one half has less than an $\epsilon$ fraction of Alice's remaining private
   representatives, keep the other half and retry. Otherwise Bob chooses a half
   and a comparison outcome valid throughout it for at least half his remaining
   columns. Ordering ensures that for each column one of the two halves works.
   This costs two bits per split. Bob loses a factor of at most two per completed
   comparison. Alice retains at least a fraction $u$ of her representatives.
   The [split induction](ComparisonSplit.lean) lists at most $4^J$ stopping row
   sets and at most $(33/16)^J32^c$ exceptional sets at the cutoff, each of
   density $2^{-J}$. Avoiding private density $u$ in every exceptional set
   forces termination before the cutoff.

2. **Fix the important coordinates.** Average out the row copies of each stopping
   set's indicator. For $\xi=2^{-49\,000c}$ the [energy bound](TagEnergy.lean)
   selects one $I$ with $|I|\xi\le64\cdot4^J$ such that each remaining influence
   has mean at most $\xi$ over uniform restrictions on $I$. Indeed, removing
   the degree discount on a block increases the energy by an amount proportional
   to its remaining influence. The energy of each function is at most one.
   The sum of its influences is at most $4096$.

3. **Choose representatives on $I$.** A seed chooses the free bit of each
   address and an XOR offset. For any fixed smaller row, the selected three
   positions are uniform after masking. For a test $0\le F\le1$, the second
   moment of its restricted average is at most $(\mathbb E F)^{8/7}$.
   A Fourier set of size $d$ survives with probability at most $(3/4)^d$,
   so [Boolean hypercontractivity](TripleAverage.lean) gives $2/(1+3/4)=8/7$.
   Apply this to the exceptional-set densities and to the restricted
   influences of the stopping sets. The two expected sums of squared averages,
   the second weighted by $K=2^{3000c}$, are bounded respectively by

$$
(33/16)^J32^c\,2^{-8J/7}\le u^2/4,
\qquad K\,4^J\cdot4096\,\xi^{1/7}\le u^2/4.
$$

Hence for each smaller row a random seed has probability at least $1/2$ of
making their sum less than $u^2$. A [list of $3|I|+1$ seeds](PromiseSeeds.lean)
suffices for all $2^{3|I|}$ smaller rows by a union bound. Alice sends the index
of a good seed. The [budget calculations](PromiseBudget.lean) bound this cost
by $50\,000c$ bits.

At a stopping set, let $f$ be its indicator averaged over copies and the
free bits on $I$. Its mean is at least $u$, and convexity gives
$\sum_i J_i(f)^2<u^2/K$ by the [choice of representatives](TripleRows.lean).
The surviving [probe columns](PromiseColumns.lean) have density at least
$2^{-c}$. Since $2^{256}u^2/K\le u^4 2^{-4c}$, the hitting lemma realizes
every outside string. Inside $I$ the smaller lookup bits are preserved by
construction. The bit cost is at most $50\,000c+2J=50\,672c$.

## All-field degree lifting with sixteen balanced addresses

Let $d_{\mathbb F}(R)$ be the least possible maximum degree of multilinear
polynomials over $\mathbb F$, one per answer, that vanish wherever the answer
is invalid and sum pointwise to one. Allow every answer outside the promise.
For every field and every finite answer set, [the partition theorem](SpacedRealDegree.lean)
gives

$$
d_{\mathbb F}(R) \le 608136\,D_{\mathbb R}(R\circ B_{16}^m).
$$

For [clause search](../../../Logics/Propositional/CNF/IndexLifting.lean)
this is Boolean-cube Nullstellensatz degree. Restricting Bob to balanced
tables also gives the lower bound for unrestricted sixteen-entry tables.

The key step is a [rank witness](RankGap.lean) on the **balanced eight**
addresses produced by the simulation. In the [alternating tree](AlternatingTree.lean)
a child at level $j$ has a sibling only if $j$ is divisible by four.
Alice's blocks alternate between three positions (two children and their parent)
and two positions (one child and its parent). Bob's blocks are unary.
The two kinds of Alice blocks use disjoint addresses. Bob selects one position
in one block and all or none of the other. This uses between one and four
ones among five letters, so three spare letters always suffice to balance the table.

There are $2^{H-\lceil j/4\rceil}$ vertices at level $j$ in the forest.
Maximizing the [weighted tail](LevelCount.lean) with weight $(9/8)^K$
gives a weight class whose upper tail at offset $a$ is at most $9(8/9)^a$
times its size. Each monomial missing $d$ variables forces one of the two
tensor weights to increase by at least $d/2$. Taking $a=6\lfloor d/12\rfloor$
and using $(9/8)^6>2$ gives $2^{\lfloor d/12\rfloor}\le18L$ for $L$ leaves.
For positive comparison depth $c$, use $L\le 2^{50672c}$ and absorb the rounding
loss into $12(50672+6)c$. At depth zero a single answer works everywhere.
