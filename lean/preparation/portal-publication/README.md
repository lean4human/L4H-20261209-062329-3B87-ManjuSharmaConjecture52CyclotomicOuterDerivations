# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Manju–Sharma Conjecture 5.2 on nonzero outer twisted derivations of cyclotomic integers

## Original statement

    Let $\mathrm{Der}_{\sigma,\tau}$ be the $\mathbb{Z}$-module of all $\mathbb{Z}$-linear maps $D\colon O\to O$ satisfying
    $$D(xy)=D(x)\tau(y)+\sigma(x)D(y)\qquad(x,y\in O).$$
    Let $\mathrm{Inn}_{\sigma,\tau}$ be its submodule of maps for which a single $\gamma\in O$ satisfies $D(x)=\gamma\tau(x)-\sigma(x)\gamma$ for all $x\in O$. Write $[D]$ for the class of $D$ in $\mathrm{Der}_{\sigma,\tau}/\mathrm{Inn}_{\sigma,\tau}$.
    
    For every choice satisfying the assumptions, let $A$ be the matrix of multiplication by $\tau(\zeta)-\sigma(\zeta)$ in the ordered integral basis $(1,\zeta,\ldots,\zeta^{N-1})$, and for each $D\in\mathrm{Der}_{\sigma,\tau}$ let $C_D$ be the coordinate column of $D(\zeta)$ in this basis. The conjecture asserts both of the following.
    
    1. For every $D\in\mathrm{Der}_{\sigma,\tau}$,
       $$[D]\ne 0\quad\Longleftrightarrow\quad \frac{1}{p^e}\operatorname{Adj}(A)C_D\notin\mathbb{Z}^{N},$$
       where $\operatorname{Adj}(A)$ is the classical adjugate.
    2. $\mathrm{Inn}_{\sigma,\tau}\subsetneq\mathrm{Der}_{\sigma,\tau}$. Equivalently, for every such pair of twists there exists $D\in\mathrm{Der}_{\sigma,\tau}$ with $[D]\ne 0$.
    
    Decide whether this conjunction holds.

## Source or original work

    Praveen Manju and Rajendra Kumar Sharma posed Conjecture 5.2 in §5.2 of Twisted Derivations in Algebraic Number Fields. Its hypotheses come from §4 and Conjecture 4.3. Definition 2.1 and Remark 2.6 specify the meaning of a nonzero outer class.

## Definitions and assumptions

    Let $p$ be any rational prime, $k\in\mathbb{N}$ with $k\ne 1$, and $n=p^k\ge 3$. Let $\zeta$ be a primitive $n$th root of unity, $K=\mathbb{Q}(\zeta)$, $O=\mathcal{O}_K=\mathbb{Z}[\zeta]$ its full ring of integers, and $N=p^{k-1}(p-1)$. Take distinct nonzero unital $\mathbb{Z}$-algebra endomorphisms $\sigma,\tau\colon O\to O$ with $\sigma(\zeta)=\zeta^u$ and $\tau(\zeta)=\zeta^v$, where $1\le u,v<n$, $u\ne v$, and $\gcd(u,n)=\gcd(v,n)=1$.
    
    Write $|v-u|=p^e m$ with $e\in\mathbb{N}$, $m\in\mathbb{Z}_{>0}$, and $p\nmid m$. The source writes the positive factorization with $u<v$. Exchanging the twists preserves the spaces of derivations and inner derivations, and multiplies the adjugate by $(-1)^{N-1}$, which preserves integrality. The hypotheses come from Conjecture 4.3 and the setup in §4. The matrix $A$ is defined by multiplication, with its determinant left unrestricted.
