# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    No periodic travelling waves in the zero-bias spatial Volterra model

## Original statement

    For every directed cycle of length $n\ge 3$ and every common diffusion coefficient $D>0$, the one-dimensional zero-bias spatial replicator equation has no nonconstant periodic travelling wave of nonzero speed.

## Source or original work

    Matthew Visomirski and Christopher Griffin. Coherent Structures and Travelling Waves in Spatial Replicators from a Biased Volterra Lattice. First arXiv version, January 2026. Page fifteen, last paragraph of Section Three, immediately after Conjecture One. The travelling-wave equation is on page ten, and the cycle interaction is on page four.

## Definitions and assumptions

    Index the species by $i\in\mathbb{Z}/n\mathbb{Z}$, so all neighbour indices are taken modulo $n$. The bias parameter is $a=0$. The interaction matrix is skew-symmetric and the one-dimensional equation for the species fractions is
    $$
    \partial_t u_i(x,t)=u_i(x,t)\bigl(u_{i-1}(x,t)-u_{i+1}(x,t)\bigr)+D\,\partial_{xx}u_i(x,t).
    $$
    
    A periodic travelling wave has the form $u_i(x,t)=W_i(x+ct)$ with signed speed $c\in\mathbb{R}\setminus\{0\}$. The profiles $W_i\colon\mathbb{R}\to\mathbb{R}$ are twice continuously differentiable and share some period $P>0$. For every $z\in\mathbb{R}$ and every $i$ they obey $W_i(z+P)=W_i(z)$ and $W_i(z)\ge 0$, with $\sum_{i\in\mathbb{Z}/n\mathbb{Z}} W_i(z)=1$. At least one component takes different values at two points. The profiles satisfy, for every $i$ and $z$,
    $$
    D W_i''(z)=c W_i'(z)-W_i(z)\bigl(W_{i-1}(z)-W_{i+1}(z)\bigr).
    $$
