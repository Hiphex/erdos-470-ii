# Primitive weird numbers near powers of two

For every fixed $\varepsilon>0$, there is a $c_\varepsilon>0$ with the following property. For all sufficiently large integers $k$, let $X=2^{3k+4}$. There are at least
$$c_\varepsilon X^{1/3}/\log X$$
distinct primitive weird numbers $n$ with exactly three distinct prime factors satisfying **both**
$$
 X^{7/9}\le X-n\le X^{7/9+\varepsilon},
 \qquad
 X^{4/9}\le \sigma(n)-2n\le X^{4/9+\varepsilon}.
$$

Thus even when $\varepsilon$ is tiny, the count in just this window has the same order of lower bound as the original count up to $X$. The statement concerns every third exponent in the powers of two. The threshold and the constant may depend on $\varepsilon$. The theorem supplies no numerical starting point.

See [near_powers](ClusterPowers.lean) for the exact theorem, [excessOf](ClusterArithmetic.lean) for the excess, and the last lines of the [clean build and kernel replay](replay.txt) for the conclusion and axiom report. The proof is unconditional.

## What changes in the construction

Take $m=2^k$ and write $x=4m-2$. Keep the scale $H$ and the left prime window from the [original argument](../guide.md). Write $A=\lfloor x/(1000H)\rfloor$. Move the right window left by exactly $A$ integers. The two windows are now
$$
 [x-w-A,x-w],\qquad [x+w-2A,x+w-A].
$$
If $p=x-t$ and $q=x+u$ are the chosen primes, then
$$
 A\le t-u\le3A.
$$
This is the reason for the shift. In the original construction $t-u$ could be zero. Here it has order $x/H$, which controls the size of the excess as well as the distance from the power of two.

[ClusterVariance](ClusterVariance.lean) shows the variance estimate is available for every sufficiently small fixed $e>0$ and every integer $H$ with
$$x^{2/3-e}\le H\le x^{2/3-e/2}.$$
For the stronger variance bound $H/200000$, at most $H/50000$ centers are bad. Excluding them and their translates by $A$ still leaves enough offsets. The shifted right center is in the range of the estimate since $2A\le H$. [ClusterPairs](ClusterPairs.lean) gives at least $x/(180000000\log^2 x)$ distinct pairs on each scale.

Put $n=mpq$, $E=\sigma(n)-2n$ and $B=16m^3-n$. [ClusterArithmetic](ClusterArithmetic.lean) proves the exact identity
$$B+mtu=2mE+m(3x+4)$$
and the simultaneous bounds
$$
 H<q-p\le5H,\qquad
 m^2\le500HE,\qquad 10HE\le m^2,\qquad
 m^3\le250HB,\qquad 10HB\le m^3.
$$
Indeed, writing $s=2m-1$, the formulas are $E=s(1+t-u)+tu$ and $B=m(4x+4+x(t-u)+tu)$. The term $Htu$ is controlled by $H^3$.

The first prime separates the pairs at scales a factor of four apart. [ClusterCounts](ClusterCounts.lean) combines them and proves both a per-scale count and a bound of order $m/\log m$ on the full band. These statements hold for every sufficiently large $m$ with $\sigma(m)=2m-1$. [ClusterPowers](ClusterPowers.lean) converts to the powers in the theorem using $X=16m^3$ and a sufficiently small choice of $e$.

## Replaying the extension

Use the same [Lean installation and pinned Mathlib](../lean/README.md) as for the original proof. From this directory run

~~~sh
python3 -u -B verify.py --mathlib-root /path/to/project --kernel
~~~

This builds 181 original modules and five further modules in a new temporary directory. It checks 275 axiom reports, replays the declarations with leanchecker and verifies that all 186 inputs are unchanged. The script requires the sibling directory named lean.
