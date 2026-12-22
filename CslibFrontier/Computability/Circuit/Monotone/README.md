# Constant-size lifting to real communication and optimal bounds for monotone formulas and proof depth

## Three main theorems

### 1. Constant-overhead lifting from deterministic to real communication

**Every deterministic lower bound for a search relation lifted by balanced
eight-entry Index transfers to real communication with balanced sixteen-entry
Index.** The same outer relation and promise work on both sides.

For even $q$, put $B_q(a,Y)=\mathbf 1[a\in Y]$ for $a\in[q]$ and $|Y|=q/2$.
In $R\circ B_q^m$, Alice holds the addresses and Bob the sets. They must find
an answer valid for the string $z_i=B_q(a_i,Y_i)$. Write $D^{\mathrm{cc}}$ for
deterministic bit complexity and $D_{\mathbb R}$ for the minimum worst-case number
of adaptive comparisons of private real values.

For **every promise search relation** $R$ on $m$ bits,
[the Lean theorem](../../Communication/Lifting/Balanced16.lean) gives

$$
\boxed{D_{\mathbb R}(R\circ B_{16}^m)
\ \ge\ \frac{D^{\mathrm{cc}}(R\circ B_8^m)}{50\,672}.}
$$

Given a real protocol of depth $c$, the bit protocol reads only a fixed set of
at most $2^{50\,000c}$ coordinates. Its one answer works for **every promised
completion** of their lookup bits. The [proof](../../Communication/Lifting/README.md) explains how
four address bits suffice and why the cost has no additive $\log m$ term.

For unrestricted tables, write $R_q=R\circ\mathrm{Ind}_q^m$, where Bob may
use any $q$-bit table. The [unrestricted simulation](../../Communication/Lifting/PromiseSimulation.lean)
gives $D_{\mathbb R}(R_{256})\ge D^{\mathrm{cc}}(R_{16})/22\,768$.
The denominator improves to $775$ whenever each answer
is valid on a subcube or nowhere. This includes finding a falsified clause in
any unsatisfiable CNF, independently of its width.

**All-field degree bound.** For finite answer sets and every field $\mathbb F$,
the degree argument gives

$$
D_{\mathbb R}\bigl(R\circ\mathrm{Ind}_{256}^{m}\bigr)
\ \ge\ \frac{d_{\mathbb F}(R)}{3072}.
$$

Here $d_{\mathbb F}(R)$ is the minimum of $\max_j\deg p_j$ over multilinear
polynomials satisfying $\sum_j p_j(z)=1$ and $p_j(z)=0$ whenever $j$ is invalid
at $z$. All answers are allowed off the promise.
For clause search this bounds Boolean-cube Nullstellensatz degree.
[The linear dependence on degree is sharp](#constant-size-lifting-to-real-communication).

### 2. Optimal monotone formula lower bounds for linear-size circuits

For every integer $n\ge 2^{70}$, put $b=\lfloor n/(2^{56}\lfloor\log_2 n\rfloor)\rfloor$.
There exists a monotone Boolean function on $n$ bits with a binary monotone Boolean
circuit of **at most $4n$ gates**. For this same function, every monotone real
formula has **more than $2^b$ input leaves**, every monotone real circuit has
depth greater than $b$, and every monotone span program over any field has more
than $2^b$ rows. Real gates may be arbitrary coordinatewise nondecreasing
functions of arity at most two. Correctness is required on all Boolean inputs.
[The optimal formula size is $2^{\Theta(n/\log n)}$ in the worst case](#optimal-monotone-formula-size).

### 3. Optimal Stabbing Planes depth with linear-length Resolution

For every integer $k\ge32$, let $m$ be the vertex count of the Paul–Tarjan–Celoni
graph at parameter $k$ and put $N=264m$. The lifted pebbling CNF is unsatisfiable,
has width at most 27 and at most $(m+1)2^{24}$ clauses, and admits a Resolution
refutation of at most $(m+1)2^{793}$ lines. On this same CNF,

$$
N\le 2^{37}\lfloor\log_2 N\rfloor\,h
$$

for the depth $h$ of **every** Stabbing Planes refutation, every binary semantic
Cutting Planes refutation with arbitrary integer coefficients, and every real
protocol finding a false clause with Alice holding the addresses and Bob the tables.
[Stabbing Planes depth and real search cost are optimal at $\Theta(N/\log N)$](#optimal-proof-depth-with-short-resolution-refutations).

Lean proves the indicated simulation and degree bounds, the small circuits and the short
Resolution refutations. The matching upper bounds below are mathematical arguments
outside this formalization. Optimality for exponential size bounds is up to constants
in the exponent.

## Constant-size lifting to real communication

In one step, each player evaluates an arbitrary real-valued function of their
own input and the transcript so far. Both learn whether Alice's value is less
than Bob's. The values have unrestricted precision. One comparison can test a
linear inequality involving **every input bit**, by putting the two players'
contributions on opposite sides. This is why the model captures proof lines
with arbitrarily large coefficients.

Let $R$ be any search relation on $m$ bits with finitely many answers. In $R_q$,
Alice holds addresses $a_i\in[q]$ and Bob holds unrestricted $q$-bit tables $Y_i$.
They must give a valid answer for $z_i=Y_i[a_i]$. For a promise problem, allow
every answer outside the promise. Write $D_{\mathbb R}$ for the minimum worst-case
number of comparisons and $D$ for deterministic bit complexity.

Over a field $\mathbb F$, let $d_{\mathbb F}(R)$ be the least $d$ for which there
is one multilinear polynomial $p_j$ of degree at most $d$ per answer, satisfying
on the Boolean cube

$$
\sum_j p_j(z)=1,\qquad p_j(z)=0\ \text{whenever answer }j\text{ is invalid at }z.
$$

**Real lifting theorem.** For every such relation and every field,
[`exists_partition_of_real_protocol`](../../Communication/Lifting/RealDegree.lean)
gives

$$
d_{\mathbb F}(R)\ \le\ 3072\,D_{\mathbb R}(R_{256}).
$$

Thus even a degree lower bound over a finite field rules out shallow protocols
comparing real numbers. For the search problem of finding a false clause in an
unsatisfiable CNF, this degree is Boolean-cube Nullstellensatz degree. Each summand
is supported on assignments falsifying its clause. There is no width restriction.

### Why the linear dependence on degree is sharp

Take $R=\mathrm{OR}_m$. The polynomial for answer zero must be
$\prod_i(1-z_i)$, of degree $m$ over every field. Reading all the lookups takes at
most $9m$ comparisons, eight address bits and one reply per lookup. Thus the cost is
$\Theta(m)$.

The reduction in [Beame et al., §6.2.2][sp] now gives a sharp corollary outside
the Lean proof. On a universe of $256m$ elements, let Alice take the elements
$(i,a_i)$ and Bob take all $(i,j)$ with $Y_i[j]=1$. Their sets intersect exactly
when the lifted OR is true. Thus **set disjointness requires linear depth even
for real comparisons**. It also has a linear-size protocol. Test the elements
one at a time, testing $1-x_i<y_i$ to detect an intersection. This recovers
a bound that also follows from [Chattopadhyay, Lovett and Vinyals][clv] by
applying their greater-than estimate after Lemma 3.7 in the proof of Lemma 4.9.

### What constant size changes

[De Rezende, Nordström and Vinyals, Theorem 2.5][dnv] and
[Lovett, Meka, Mertz, Pitassi and Zhang, Theorem 22][sunflowers] lift decision-tree
complexity to real communication with growing tables. Here the gadgets have fixed size.
The two lower bounds use deterministic
communication on a smaller gadget and polynomial degree, respectively.
Degree can be much smaller than decision-tree depth. For instance,
allow answer $i$ if $z_i=1$ and answer $*$ if the Hamming weight differs from one.
The polynomials $z_i$ and $1-\sum_i z_i$ suffice, but on the zero input a decision
tree must inspect all $m$ bits to rule out a unique one.

For pebbling contradictions the two measures coincide
([de Rezende et al., Corollary 1.5][degree]). A query to one vertex costs at most
nine comparisons, so the real communication cost of the lift is **within a constant
factor of decision-tree depth** for these problems. In particular the hard graphs
below retain their $m/\log m$ lower bound with only $O(m)$ input bits.

### Why the simulation works for arbitrary promises

The [balanced proof](../../Communication/Lifting/README.md) uses a shared
random mask to fit the construction into sixteen addresses. Here is the
parallel argument for unrestricted tables.

A real comparison reveals one bit, but neither player alone may know it. The
[basic simulation](../../Communication/Lifting/ComparisonSimulation.lean)
represents each four-bit address by several eight-bit addresses. Alice can
discard representatives to settle comparisons while Bob's translated tables
preserve the lookup bits. For $c$ comparisons the cost is at most
$768c+\lceil\log_2(4m+1)\rceil$ bits. The second term pays for Alice to tell
Bob which encoding to use. It can exceed the entire comparison cost.

The [general simulation](../../Communication/Lifting/PromiseSimulation.lean)
uses this encoding only on a fixed set $I$ of coordinates. In each comparison
the players keep sets of rows and columns on which the simulated outcome agrees.
The difficulty is to ensure that the answer at the resulting leaf works for
every way of filling the coordinates outside $I$. For example, if a label is
valid exactly on even-parity strings, seeing both possible values at each
coordinate separately tells us nothing about its validity on the whole cube.

A [Fourier energy argument](../../Communication/Lifting/TagEnergy.lean) puts
coordinates of large smoothed influence into $I$ for all possible stopping sets
at once. The [seed list](../../Communication/Lifting/PromiseSeeds.lean) keeps
the surviving rows sufficiently spread out while making the encoding cost
at most $22\,000c$ bits. On the remaining coordinates Bob can use tables that
read a single address bit and optionally flip it. A
[one-sided hitting lemma](../../Communication/Lifting/TagHit.lean) then gives a
row and column in the retained rectangle for each target string outside $I$.
Different completions can use different pairs, all with the same leaf label.
This proves the bound $D(R_{16})\le 22\,768c$ even for $c\ll\log m$.

Two estimates retain better constants. For
[clause search](../../../Logics/Propositional/CNF/IndexLifting.lean) the
[subcube argument](../../Communication/Lifting/SubcubeSimulation.lean)
gives $D(R_{16})\le 775c$. For the degree bound, combine the basic simulation
with the [bit lifting theorem](../../Communication/Lifting/ConstantIndex.lean),
$d_{\mathbb F}(R)\le 4D(R_{16})+11$. Repeating independent copies and tensoring
[degree witnesses](../../Communication/Lifting/DegreePower.lean) makes the
additive terms vanish after division by the number of copies. This gives
$d_{\mathbb F}(R)\le 3072c$ for arbitrary promise relations.

## Optimal monotone formula size

A circuit can feed a gate's output to many other gates. A formula is a tree, so it
must repeat the computation or find a different way to compute the function.
For a budget of $s$ binary AND and OR gates, the largest possible **minimum**
monotone formula size is $2^{\Theta(s/\log s)}$, even allowing monotone real gates
of fan-in at most two.

For every sufficiently large $n$, there is a monotone Boolean function on $n$ bits with
a monotone Boolean circuit of at most $4n$ gates. The following bounds hold for that
**same function**.

| Model | Resource | Lower bound |
| --- | --- | --- |
| Monotone Boolean or real formula | Input occurrences | $2^{\Omega(n/\log n)}$ |
| Monotone Boolean or real circuit, with no size restriction | Depth | $\Omega(n/\log n)$ |
| Monotone span program over any field | Rows | $2^{\Omega(n/\log n)}$ |

All gates have fan-in at most two. A real gate can apply any coordinatewise
nondecreasing function, with unrestricted precision. Only the answers on Boolean
inputs have to agree with the Boolean function. Taking minimum and maximum for AND
and OR gives the Boolean cases. Formula size counts each occurrence of an input
variable and gives constants zero cost.

The precise theorem is [`exists_linear_circuit_hard_real_formula`](RealGenerationPadding.lean).
For $n\ge 2^{70}$, put $b=\lfloor n/(2^{56}\lfloor\log_2 n\rfloor)\rfloor$.
The bounds are strictly greater than $2^b$ leaves, $b$ levels and $2^b$ rows,
respectively. This is an existence theorem. Lean chooses the graphs noncomputably,
and padding can leave some inputs unused. The [Boolean-only theorem](GenerationPadding.lean)
has better constants.

### What improves on earlier work?

Karchmer and Wigderson proved a superpolynomial monotone formula lower bound for
connectivity. Raz and McKenzie obtained an exponential separation using **generation**
(GEN), where rules can require two previously generated objects.
[Bonet, Esteban, Galesi and Johannsen, Theorem 3.14][begj] showed that even monotone
real formulas for GEN require size $2^{\Omega(m^\varepsilon)}$ for some $\varepsilon>0$,
where $m$ counts the objects in GEN.

The closest quantitative comparison is
[de Rezende, Meir, Nordström, Pitassi, Robere and Vinyals, FOCS 2020, Theorem 4][focs].
They gave an explicit family on $n$ **input bits** with polynomial-size monotone Boolean
circuits and a $2^{\Omega(n/\mathrm{polylog}\,n)}$ monotone Boolean formula lower bound.
Their footnote 2 also covers monotone span programs. They singled out constant-size
lifting as a way to reach $n/\log n$ in the exponent. The result here attains that
exponent with a linear circuit budget and extends the formula lower bound to real gates.

The circuit budget matters. [Pitassi and Robere, STOC 2017, Theorem 1][strong] obtained
$2^{\Omega(n)}$ monotone Boolean formula size for an explicit monotone function in NP.
Requiring a linear-size monotone circuit rules out such a bound.

### Why a logarithm is unavoidable

Here is the upper-bound argument, outside the Lean proof. For a nonconstant function,
trim an $s$-gate circuit to the ancestors of its output. If the output is a gate, at most
$2s$ input vertices feed the gates, so at most $3s$ vertices remain. In the
[monotone Karchmer–Wigderson game](KarchmerWigderson.lean),
Alice has $x$ with $f(x)=1$ and Bob has $y$ with $f(y)=0$. They seek an input
$i$ with $x_i=1$ and $y_i=0$.

Color a vertex red if it evaluates to 1 for Alice and 0 for Bob, and blue otherwise.
The output is red. By [Chan, Corollary 1.1 and Definition 3.2][chan], the players can
find a red vertex with all predecessors blue in $O(s/\log s)$ color queries. Each
query costs two bits, one gate value from each player. Monotonicity forces every red
internal gate to have a red predecessor, so the vertex they find must be an input.

Replace Alice's protocol nodes by OR gates, Bob's by AND gates and the leaves by the
reported input variables. This gives a monotone formula of depth $O(s/\log s)$ and at
most $2^{O(s/\log s)}$ leaves. Taking $n=\lfloor s/4\rfloor$ in the lower bound matches
this up to constants in the exponent. The same upper bound on rows follows for
nonconstant functions by [compiling the formula into a span program](../SpanProgram/RankLowerBound.lean).

### How the lower bound works

**Keep the circuit small.** Use a variant of the graph-based generation problem of
[de Rezende, Nordström and Vinyals, Definition 9.3 and Lemmas 9.4–9.5][dnv].
Start with a DAG on $m$ vertices of indegree at most two and a designated target
$t$. Give each vertex 256 copies. For a vertex $v$ with parents $u,w$,
each rule $(u,i),(w,j)\to(v,k)$ has its own enable bit. A source needs no parents.
Accept if a generated target copy has its exit bit set. The [generation circuit](Generation.lean)
computes availability once per copy in topological order. There are at most $256^3$
rules per vertex, so the input length is $\Theta(m)$ and the circuit size is $O(m)$.
Letting the number of copies grow with $m$ would cost extra input bits per vertex.

**Hide a pebbling contradiction in the game.** Alice chooses one copy of each vertex
and enables the rules and exit for those copies. Bob marks an arbitrary subset of
copies at each vertex. He disables precisely the rules taking marked parents to an
unmarked copy, and permits exits only from unmarked copies. Alice can exit. Bob can
generate only marked copies, so he cannot exit.

Let $z_v$ say whether Bob marked Alice's chosen copy at $v$. A Karchmer–Wigderson
answer now gives a violated implication $\bigwedge_{u\to v}z_u\Rightarrow z_v$ or
a violation of $\neg z_t$ at the target $t$. Each $z_v$ is a lookup into Bob's table
at Alice's address. This is the lifted pebbling search problem.

**Preserve the degree bound with a fixed table.** In reversible pebbling, one may place
or remove a pebble at a vertex only while all its parents carry pebbles. On the
[Paul–Tarjan–Celoni graphs](../../Pebbling/ReversiblePTC.lean), reaching the target
requires $d=\Omega(m/\log m)$ pebbles. This gives a [degree gap](../../Pebbling/DegreeGap.lean).
There is a polynomial of degree $m$ that agrees, on the inputs falsifying any one
clause, with a polynomial of degree at most $m-d$ that can depend on the clause.

The constant-rank case of
[Pitassi and Robere, STOC 2018, Theorem 3.4][pr] assumes a linear gap. For a search
problem of finding a false clause in an $m$-variable CNF of Nullstellensatz degree $d$,
[de Rezende et al., Theorem 1][focs] require gadget rank at least $cm/d$ for a constant
$c$. At $d=\Theta(m/\log m)$ this grows like $\log m$. The
[rank argument here](../../Communication/Lifting/RankGap.lean) uses a fixed 16-entry
lookup. In a tensor basis indexed by tree levels, the full-degree term gives a large
diagonal block. The lower-degree polynomials give matrices supported on higher levels
with fewer rows or columns. The resulting rank ratio forces $2^{\Omega(d)}$ leaves
in a bit protocol and $2^{\Omega(d)}$ rows in a [span program](GenerationSpan.lean).

**Allow real comparisons.** A [balanced search](RealFormula.lean) in a formula with
$L$ input leaves solves the game in $O(\log L)$ comparisons of private real values.
The real lifting theorem forces $\Omega(d)$ comparisons, so $\log L=\Omega(d)$.
The [direct proof](../../Pebbling/RealLifting.lean) uses the subcube simulation
and the bit lower bound to obtain the same conclusion.

## Optimal proof depth with short Resolution refutations

How deep can a proof be forced to go if Resolution already has a linear-length
refutation? For Stabbing Planes, even allowing proofs of unlimited size, the
worst-case minimum depth is **$\Theta(N/\log N)$** on $N$ variables. The same
bound holds for real clause search, maximizing over variable partitions.

Start from the same $m$-vertex pebbling graph. The
[Lean family](../../Pebbling/PTCProofDepth.lean) has one block of eight address
bits and 256 table bits per vertex, so $N=264m$. Each clause forbids a choice of
addresses and selected entries witnessing a pebbling violation. A rule mentions
at most three vertices, giving width at most $3(8+1)=27$. The number of clauses
is linear. A false clause identifies a violated pebbling rule or the violated
target clause, so the real communication lower bound transfers directly.

| On the same CNFs | What Lean proves |
| --- | --- |
| [Resolution](../../Pebbling/Resolution.lean) | $O(N)$ lines |
| Real communication for finding a false clause | $\Omega(N/\log N)$ comparisons with addresses on one side and tables on the other |
| [Stabbing Planes](../../../Logics/Propositional/StabbingPlanes/LowerBounds.lean) | $\Omega(N/\log N)$ depth |
| [Binary semantic Cutting Planes](../../../Logics/Propositional/CuttingPlanes/SemanticDepth.lean) | $\Omega(N/\log N)$ depth with arbitrary integer coefficients |

**Why short proofs coexist with large depth.** Resolution derives that each vertex
reads true, proceeding in topological order. Each step uses only the vertex and its
parents, and later steps can reuse the result. Conversely, a shallow proof would
give a fast [real search protocol](../../Pebbling/LiftedCNF.lean). In binary semantic
Cutting Planes, start at the false conclusion. At least one premise is false, and
one comparison tells the players which premise to follow. In Stabbing Planes, one
comparison follows a branch. At the leaf, binary search in the infeasibility
certificate finds a false input clause in $O(\log N)$ more comparisons.

For arbitrary sufficiently large $N$, take the largest $k$ with
$264\cdot488\,k2^k\le N$ and pad with unused variables. The
[graph size bound](../../Pebbling/PaulTarjanCeloni.lean) ensures the blocks fit,
and the pebbling lower bound is still $\Omega(2^k)=\Omega(N/\log N)$.
The Lean statements use the family's own input lengths.

### Why the proof bounds are sharp

The same [pebbling bound of Chan][chan] used for circuits applies to the DAG of any
$T$-line Resolution refutation. Color false clauses red and true clauses blue.
Starting at the empty clause, $O(T/\log(2+T))$ queries find a false line with all
parents true. On a Boolean assignment this must be a false axiom. Testing one
clause takes one real comparison under any partition.

For Stabbing Planes, query whether the sum of the distinct literals of the clause
is at least one or at most zero. Even paths inconsistent with every Boolean input
must close over the reals. A false axiom contradicts an input inequality. A false
resolvent forces every nonpivot literal to vanish on the unit cube, so its two true
parents force the pivot to be both zero and one. A false weakening likewise forces
its premise false. Thus the same query bound gives Stabbing Planes depth
$O(T/\log(2+T))$. In particular, linear Stabbing Planes depth forces
$\Omega(N\log N)$ Resolution length.

For **binary semantic Cutting Planes**, the matching argument also uses bounded
width of the Resolution *proof lines*. This holds here because the local
derivations use at most three constant-size blocks. If every line has width at
most $w$, read its variables in at most $w$ queries. The resulting decision tree
has depth $O(wT/\log(2+T))$. At each leaf weaken the false axiom to exclude the
path, then resolve upwards. This gives a tree-like Resolution refutation, hence a
binary semantic Cutting Planes refutation of the same order of depth.

On this family even **tree-like binary semantic Cutting Planes size** is
$2^{\Theta(N/\log N)}$. The decision tree gives the upper bound. For the lower
bound, a proof tree of size $S$ can be searched in $O(\log S)$ comparisons.
For $S\ge 8$, follow larger children until the subtree first has at most $3S/4$
nodes. It still has at least $S/4$. Test its root. If false, search that subtree.
If true, collapse the subtree to a true leaf and search the rest. Either way the
tree shrinks by a constant factor, and only a false input axiom can be returned.
This tree-size argument and the matching depth upper bounds are outside the Lean proof.

### Comparison with earlier proof bounds

[Ben-Sasson, Impagliazzo and Wigderson, Theorem 1.1][biw] achieved linear Resolution
length versus $2^{\Omega(N/\log N)}$ tree-like Resolution size. Here that exponent
survives even for tree-like binary semantic Cutting Planes.

[Beame et al., Corollary 19][sp] exhibited CNFs with polynomial-size Stabbing
Planes refutations for which every Stabbing Planes refutation has depth
$\Omega(N^{1/8}/\log N)$. Here a linear-size Stabbing Planes tree follows by
testing the short Resolution proof in order and continuing only on true branches.
The tree minimizing depth can be different.

[Fleming et al., Theorem 1.6][fg]
proved linear semantic Cutting Planes depth for Tseitin formulas. The simultaneous
short Resolution refutations are essential to the comparison here.

**Scope of the formalization.** The working manuscript also gives a separate
parity-substituted family with $N^{1+o(1)}$ Resolution length and $\Theta(N)$
depth in both proof systems. That family remains outside this development.
The bounds proved here concern the direct, constant-width lift.

The separation and lifting arguments are from Sam McGuire's working manuscript
*Optimal monotone formula lower bounds for linear-size monotone circuits*.

[begj]: https://www.cs.upc.edu/~bonet/revistas/siam4.pdf
[focs]: https://jakobnordstrom.se/docs/publications/LiftingWithSimpleGadgets_FOCS.pdf
[strong]: https://www.cs.toronto.edu/~toni/Papers/rp-stoc17.pdf
[chan]: https://eccc.weizmann.ac.il/report/2013/042/download/
[pr]: https://www.cs.toronto.edu/~toni/Papers/pr-stoc18.pdf
[fg]: https://www.cs.mun.ca/~nfleming/papers/StabbingPlanes2.pdf
[dnv]: https://eccc.weizmann.ac.il/report/2021/006/download/
[sunflowers]: https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.104/LIPIcs.ITCS.2022.104.pdf
[degree]: https://arxiv.org/pdf/2001.02144
[sp]: https://eccc.weizmann.ac.il/report/2017/151/revision/3/download/
[biw]: https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/BIW03/biw03.pdf
[clv]: https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.14/LIPIcs.CCC.2019.14.pdf
