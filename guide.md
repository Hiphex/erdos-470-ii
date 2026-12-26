# How the proof of 470(ii) works

The [formal result](lean/Elementary470.lean) is stronger than infinitude. It gives a constant $c>0$ such that for every sufficiently large $N$, at least $cN^{1/3}/\log N$ primitive weird numbers up to $N$ have exactly three distinct prime factors. This guide explains the argument. The source files linked throughout carry the proofs.

## Why a pair of primes matters

A weird number has more than enough proper divisors, by total value, to add up to the number. Yet every choice of distinct proper divisors misses the target. Primitivity rules out making more examples by attaching extra factors to one we already have.

A useful number to track is the **excess** $E=\sigma(n)-2n$. The proper divisors sum to $n+E$. Taking the complement of a subset therefore shows that we can make $n$ exactly when we can make $E$.

For example, take $m=2^{11}$, $p=8147$ and $q=8233$. The product is
$$n=137\,368\,066\,048,\qquad E=5944.$$
All divisors using either prime are too large to contribute to $E$. Even taking every divisor of $m$ adds up to just $4095$. This proves weirdness. The argument below also shows that every proper divisor is deficient. Lean verifies this example and a second one in [Bridge.lean](lean/Bridge.lean).

For general $m$, suppose $\sigma(m)=2m-1=s$. Powers of two work. Put $X=2s=4m-2$ and seek two primes
$$p=X-t,\qquad q=X+u$$
with $0<u\le w\le t$. They will exceed $m$. Multiplying the divisor sums gives
$$E=s(1+t-u)+tu.$$
Even when $p$ and $q$ are farther apart than in the example, $E$ is small compared with $pq,mp,mq$. The four blocks of divisors are the divisors of $m$ multiplied by $1,p,q,pq$. Thus any representation of $E$ would give
$$E=a+bp+cq,\qquad 0\le a,b,c\le s.$$

The key is to leave a gap after reducing modulo $p$. The primes are odd, so $d=(t-u)/2$ and $v=(t+u)/2$ are integers. We have $q=p+2v$ and
$$E=s+tv+dp.$$
If an integer $j$ satisfies
$$jp+2cv<tv,\qquad s+tv<(j+1)p,$$
then the least nonnegative residue of $E-cq$ modulo $p$ is strictly between $s$ and $p$. This is impossible for $a$.

[Residue.lean](lean/Residue.lean) proves both inequalities at once for every possible $c$ with $cq\le E$. Its sufficient conditions are
$$100t\le X,\quad 100(t-u)t\le X,\quad 100t^3\le X^2,\quad
\frac15<\frac{w^2}{X}-j<\frac14.$$
The last condition locates $w^2$ between consecutive multiples of $X$. The first three limit the error from changing $X$ to $p$, $w^2$ to $tv$, and subtracting $2cv$. For the second example in the file, $m=2^{20}$, $p=4190083$, $q=4198517$. As $c$ goes from 0 to 6 the residues run from $3128342$ down to $3077738$. All exceed $s=2097151$.

To see primitivity, write $n=kd$ with $k>1$. Scaling all divisors of $d$ by $k$ omits at least one of $pq,mp,mq$ because these three have greatest common divisor 1. Each exceeds $E$, so $k\sigma(d)<\sigma(n)-E=2n$ and $\sigma(d)<2d$. This is the argument in the lemmas missing and all_deficient.

## How to force the primes to line up

For an integer $H$ just below $X^{2/3}$, put $A=\lfloor X/(1000H)\rfloor$. We look for a good $w$ in $(H,2H]$ and take primes in
$$X-w-A\le p\le X-w,\qquad X+w-A\le q\le X+w.$$
Then $0\le t-u\le 2A$, $t\le 3H$, and $u\le w\le t$. The constraints on $t$ and $t-u$ follow. We need both intervals to work for the same $w$, and the fractional part of $w^2/X$ needs to fall in $(1/5,1/4)$.

The solution allows some empty intervals. [Bridge.lean](lean/Bridge.lean) counts good offsets by fitting runs of consecutive integers into the strips
$$jX+X/5<w^2<jX+X/4.$$
It proves that even deleting a given set of up to $H/2500$ offsets cannot eliminate every usable one, subject to the stated scale conditions.

To measure the supply of primes, convolve the uniform probability on $0,\ldots,B-1$ with itself, where $B=\lfloor(A+2)/2\rfloor$, and call the resulting triangular weights $k(i)$. Define
$$f(y)=(\log X)\sum_{p\ \mathrm{prime}}k(y-p)-1.$$
Only $0\le y-p\le A$ contributes. [VarianceTarget.lean](lean/VarianceTarget.lean) specifies the estimate that drives the proof. There exists some fixed $e\in(0,0.001]$ such that for every sufficiently large integer $X$ and every integer
$$X^{2/3-e}\le H\le X^{2/3-e/2},\qquad
\sum_{|y-X|\le2H} f(y)^2\le H/100000.$$

This leaves at most $H/25000$ centers with $f(y)<-1/2$. Every other interval has at least $(A+1)/(6\log X)$ primes, since each weight is at most $3/(A+1)$. [LocalPairs.lean](lean/LocalPairs.lean) removes offsets with either center exceptional. At least $H/5000$ good offsets remain. A pair occurs for at most $A+1$ offsets, so the number of distinct pairs at this scale is at least
$$\frac{X}{180000000(\log X)^2}.$$

[LocalMulti.lean](lean/LocalMulti.lean) uses $H_j=\lfloor X^{2/3-e/2}/4^j\rfloor$ for $0\le j\le\lfloor e\log X/16\rfloor$. The intervals $H_j<X-p\le3H_j$ are disjoint. This gains a factor of order $\log X$. Different ordered prime pairs with $p<q$ give different products. For the final count, [LocalCounts.lean](lean/LocalCounts.lean) takes a power of two $m$ with $25m^3\le N\le(6m)^3$, so every product is at most $N$ and has prime factors exactly $2,p,q$.

## Where the prime estimate comes from

The formal proof spends most of its length on the variance bound. Here are its main dependencies in the order one encounters them walking back from the conclusion.

1. [SmoothTest.lean](lean/SmoothTest.lean) bounds the variance by testing against $g(n)=\sum_{|y-X|\le2H}f(y)k(y-n)$. Expanding and exchanging two finite sums gives the exact identity
   $$\sum_y f(y)^2=(\log X)\sum_{p\ \mathrm{prime}}g(p)-\sum_n g(n).$$
   We need bounds for a single function with special structure. The triangular kernel controls its size and first differences.
2. [TransferCost.lean](lean/TransferCost.lean) expresses the sum against primes, within a small error, by sums over products of integers with all prime factors large. Each new factor is at most $X^{0.64}$. The error estimates require control of the total mass and a divisor-weighted sum of discrepancies along progressions. The latter is proved in [ProgressionEstimate.lean](lean/ProgressionEstimate.lean) with finite Fourier sums.
3. [SmallBilinear.lean](lean/SmallBilinear.lean) groups the factors by where a product first crosses a cutoff. Either the product splits into two sufficiently large groups, or one factor is confined to a narrow band of exponents around $1/3$. The narrow band is bounded by counting. The two-group case uses [WeightedEstimate.lean](lean/WeightedEstimate.lean), which applies Cauchy–Schwarz and finite Fourier analysis on a lattice. Its remaining tests are quadratic phases with bounded rational slopes and a short interval of linear frequencies.
4. [SmoothWaves.lean](lean/SmoothWaves.lean) and [SmoothMass.lean](lean/SmoothMass.lean) treat these phases and the constant term. They reduce to prime estimates at a different factor cutoff. [SmoothLink.lean](lean/SmoothLink.lean) connects the estimates to cancellation in sums with periodic multipliers. This avoids assuming the very variance bound being proved.
5. [HCancel.lean](lean/HCancel.lean) proves that cancellation. The core is an argument with logarithmic weights. A sieve first gives a uniform slope $D<1$ in a bound for weighted prime sums on logarithmic intervals. A convolution identity for the von Mangoldt function upgrades any admissible $D$ to $D^2$. Repeating drives the slope to zero. Multiplication by an arbitrary bounded periodic function is allowed, because fixing one factor in the convolution leaves a periodic function of the other. This gives the cancellation needed in step 4.

[Elementary470.lean](lean/Elementary470.lean) assembles the steps. Each analytic hypothesis appearing in an intermediate result is proved before the final application. The [axiom reports](lean/replay.txt) show the dependencies after Lean has checked the proof terms.
