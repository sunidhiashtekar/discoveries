# Counting the two classes in Conjecture 2(1)

The source is Callan, Jelínek, and Mansour, [Inversion Sequences Avoiding a
Triple of Patterns of 3 Letters](https://doi.org/10.37236/11603).
We use positions starting at zero, so entry $e_i$ lies in $[0,i]$.
A pattern can use any three increasing positions.

The argument below gives the proof in ordinary mathematics.
`Class110.lean` checks the pattern rules and the interval update.
`Class110GapFormula.lean` proves the all-length formula for the abstract
gap tree, using the recurrence, fixed-point, and kernel proofs.
`Class110Left.lean` connects the gap tree to the original inversion
sequences. `Class110RightFormula.lean` proves the same count for the
021, 100, 101 class. The final theorem is `Class110.class110`, with
statement `Class110.Conjecture`. Lean's axiom audit lists only
`propext`, `Classical.choice`, and `Quot.sound`.

## The classes avoiding 101, 102 and 110

An equal pair $(a,a)$ requires all later entries to be at least $a$.
A descending pair $(a,b)$ requires all later entries to be strictly below
$a$. These are the only restrictions from existing pairs. Their intersection
is an interval. At the next position its upper endpoint is also capped by
the position bound.

Record the seen values in the interval. After the initial entry 0, its first
value is always seen. Split the interval immediately before every seen
value except the first. This produces a composition of the interval width
into gaps $g_1,\ldots,g_k$, each starting with a single seen value and
followed by its unused values. Call the state bounded if a descending pair
has set the upper cap. Otherwise the rightmost gap gains one new unused
value each time the position bound increases, provided the new move does
not create a descending pair.

Choosing a value in gap $g_i$ cuts off all subsequent gaps. Their seen
values are larger than the new entry, and the first such value supplies the
upper cap. If the chosen entry is seen, it also becomes the lower endpoint
and erases all preceding gaps. If it is unused, at distance
$1\le d<g_i$ from the start of the gap, it marks a new seen value and
splits the gap into $d,g_i-d$. The upper cap stays unbounded exactly when
it was unbounded before the move and the last gap was chosen. In that case
increase the resulting last gap by one. Thus the state determines all
continuation counts, including for prefixes with different values.

Write $f(\alpha)$ for the continuation series from a bounded composition
$\alpha$, and $u(\alpha,g)$ for the corresponding unbounded series with
prefix of gaps $\alpha$ and last gap $g$. The empty continuation counts
once. Use $f(\varnothing)=1$, and abbreviate $u(\varnothing,g)$ to $u_g$.
The transition rules give the equations

$$
\begin{aligned}
 f(\alpha,g)&=f(\alpha)+z f(g)
        +z\sum_{d=1}^{g-1} f(\alpha,d,g-d),\\
 u(\alpha,g)&=f(\alpha)+z u_{g+1}
        +z\sum_{d=1}^{g-1} u(\alpha,d,g-d+1).
end{aligned}
$$

Here the $f(\alpha)$ term includes the empty continuation and all choices
in gaps strictly before $g$. The series exist coefficientwise by induction
on continuation length, since every move has weight $z$.

Introduce formal series $A_g,B_g,C_g,D_g$ by the equations

$$
\begin{aligned}
A_g&=1+z\sum_{d=1}^{g-1}A_d A_{g-d},\\
B_g&=z(A_g+B_g)+z\sum_{d=1}^{g-1}(A_{g-d}B_d+B_{g-d}),\\
C_g&=1+z\sum_{d=1}^{g-1}C_{g-d+1}A_d,\\
D_g&=z(C_{g+1}+D_{g+1})
      +z\sum_{d=1}^{g-1}(C_{g-d+1}B_d+D_{g-d+1}).
end{aligned}
$$

These definitions also determine coefficients inductively in the power of
$z$. Substituting them in the two continuation equations and using
uniqueness gives
$f(\alpha,g)=A_g f(\alpha)+B_g$ and
$u(\alpha,g)=C_g f(\alpha)+D_g$. For this verification one can build the
candidate $f$ by iterating the affine maps along the composition, and
then define the candidate $u$ from it. The initial unbounded state,
immediately after reading the compulsory 0, has one gap of width two.
Since $C_1=1$, the equation for $D_1$ gives $D_1=zu_2$. Thus the
ordinary generating series for the original class, including the empty
sequence, is $1+D_1$.

Write $A,B,C,D$ for $\sum_{g\ge1}A_g t^{g-1}$ and the analogous sums.
Summing the equations above over $g$ gives

$$
\begin{aligned}
A &= (1-t)^{-1}+zt A^2,\\
B &= zA+z(1-t)^{-1}B+ztAB,\\
C &= (1-t)^{-1}+z(C-1)A,\\
D &= z(C+D-1-D_1)/t+z(C-1)B+z(D-D_1)/(1-t).
end{aligned}
$$

The numerator of the quotient by $t$ has zero constant term in $t$.
Equivalently, multiply the last equation by $t(1-t)$ before any
substitution. Let $T$ be the zero-constant-term solution of
$T(1-T)=z$. Substituting $t=T$ is valid since each summand contains
$T^{g-1}$. In the last equation all terms in $D$ cancel, leaving
$$
D_1=(C-1)(1-T+zB),
$$
where $A,B,C$ now stand for the evaluations at $T$.
Put $Y=(1-T)A$. The first three equations give
$$
Y=1+T^2Y^2,\qquad
B=\frac{TY}{1-T-T^2Y},\qquad
C-1=\frac{T}{(1-T)(1-TY)}.
$$
It follows that
$$
D_1
=\frac{T(1-T)}{(1-TY)(1-T-T^2Y)}
=\frac{z}{1-2T}.
$$
The last step uses
$(1-TY)(1-T-T^2Y)=1-T-TY+T^3Y^2=1-2T$.
Every denominator has constant coefficient one.
Differentiating $T(1-T)=z$ gives $T'=(1-2T)^{-1}$. Since $T$ is $z$
times the Catalan series, the coefficient of $z^n$ in $D_1=zT'$ is
$n\,\mathrm{Cat}_{n-1}=\binom{2n-2}{n-1}$ for $n\ge1$.

## The classes avoiding 021, 100 and 101

With the compulsory initial zero, the positive entries are weakly
increasing by 021 avoidance. After the first positive, at most one zero
can occur by 100 avoidance. If it occurs, the positive values on either
side of it are strictly separated by 101 avoidance. These three conditions
also suffice, as checked in Lean.

Let a prefix after its first positive have $g$ legal positive choices at
the next position. Once the late zero is unavailable, its continuation
series $P_g$ obeys
$$
P_g=1+z\sum_{k=2}^{g+1}P_k.
$$
Indeed the legal values are an interval up to the current position, and
choosing the $j$-th lowest one leaves $g+2-j$ legal positive choices.
This applies just after a late zero too, when the lower bound is strict.
Let $K=(1-T)^{-1}$, so $K-1=zK^2$. The displayed recurrence has unique
solution $P_g=K^g$, by the finite geometric sum.

When the late zero is available, it may be inserted at any of the $k+1$
gaps in a continuation with $k$ positive moves. Choosing the zero raises
the lower bound for positive moves by one, while the position bound rises
by one, leaving the same $g$. Thus the series with the late zero
available is $Q_g=P_g+z(P_g+zP_g')$.

For an initial string of $m\ge1$ zeros, the choices for the first
positive lead to $g=2,\ldots,m+1$. Including the all-zero sequences,
the series is therefore
$$
\frac{1+\sum_{g\ge2}z^gQ_g}{1-z}.
$$
The contribution of the $P_g$ terms is $K$, using $zK=T$.
For the derivative terms, $zK'/K=T/(1-2T)$ and
$\sum_{g\ge2}gT^g=T^2(2-T)/(1-T)^2$. Consequently the extra contribution
from allowing a late zero is
$$
\frac{z}{1-z}\left(
\frac{T^2}{1-T}
+\frac{T}{1-2T}\frac{T^2(2-T)}{(1-T)^2}
\right)
=\frac{T^3}{(1-T)(1-2T)}.
$$
Adding $K$ gives $1+z/(1-2T)$, the same as for the first class.
