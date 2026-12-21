# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Arveson extreme points of graph quantum magic squares

## Original statement

    Characterize the full family of Arveson extreme points of graph quantum magic squares. For every finite simple graph $\Gamma$, every internal size $s\ge 1$, and every $X\in\mathcal M_s^{(\Gamma)}$, establish that $X$ is Arveson extreme if and only if the following homogeneous linear system in the vectors $\beta_{ij}\in\mathbb C^s$ has only the zero solution.
    
    $$
    \beta_{ij}\in\operatorname{im}X_{ij},\qquad
    \sum_{k\in V}\beta_{ik}=0,\qquad
    \sum_{k\in V}\beta_{kj}=0,\qquad
    \sum_{k\sim j}\beta_{ik}=\sum_{k\sim i}\beta_{kj}
    \qquad(i,j\in V).
    $$

## Source or original work

    Francesca La Piana, Graph Quantum Magic Squares and Free Spectrahedra, third arXiv version, Section Four, subsection Two, pages twenty and twenty-one. The author asks for a characterization of the full family. The linear system specifies the characterization to establish here.

## Definitions and assumptions

    Let $\Gamma=(V,E)$ be any finite simple graph with $n=|V|$, and write $k\sim j$ for adjacency. For each positive integer $s$, let $\mathcal M_s^{(\Gamma)}$ consist of all arrays $X=(X_{ij})_{i,j\in V}$ of positive semidefinite complex $s\times s$ blocks satisfying
    $$
    \sum_{k\in V} X_{ik}=I_s,\qquad
    \sum_{k\in V} X_{kj}=I_s,\qquad
    \sum_{k\sim j}X_{ik}=\sum_{k\sim i}X_{kj}
    \qquad(i,j\in V).
    $$
    Use the paper's dilation definition of an Arveson extreme point. A point $X\in\mathcal M_s^{(\Gamma)}$ is Arveson extreme if, for every positive integer $\ell$ and every $Y\in\mathcal M_{s+\ell}^{(\Gamma)}$ with blocks
    $$
    Y_{ij}=\begin{pmatrix} X_{ij} & B_{ij}\\ B_{ij}^{*} & C_{ij}\end{pmatrix}
    \qquad(i,j\in V),
    $$
    all the $s\times\ell$ blocks $B_{ij}$ vanish. The definition applies to all such arrays, including reducible ones.
