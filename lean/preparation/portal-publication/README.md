# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hughes’s Finite Representation-Erasure Problem

## Original statement

    Can a finite alphabet $\Sigma$ and finite languages $A,B\subseteq\Sigma^*$ have the following property? For every $u\in A$ and $v\in B$, the singleton spectrum $D(u,v)$ is an initial interval of the positive integers, yet there are integers $1\le q<r$ with $q\notin D(A,B)$ and $r\in D(A,B)$.

## Source or original work

    Charles E. Hughes, Undecidability of Adjacent Equality for Insertion, Shuffle, and Crossover Language Operations. Section Eleven, page nine, Problem One.

## Definitions and assumptions

    For $k\ge1$, write $I_k(A,B)$ for the set of words of the form $x_1y_1x_2y_2\cdots x_ky_kx_{k+1}$ with $y_1\cdots y_k\in A$ and $x_1\cdots x_{k+1}\in B$. Juxtaposition is concatenation, and every factor may be empty.
    
    The shuffle $\operatorname{Sh}(A,B)$ is $\bigcup_{k\ge1} I_k(A,B)$. For $w\in\operatorname{Sh}(A,B)$ put $d_{A,B}(w)=\min\{k\ge1:w\in I_k(A,B)\}$. Set $D(A,B)=\{d_{A,B}(w):w\in\operatorname{Sh}(A,B)\}$ and $D(u,v)=D(\{u\},\{v\})$. A set $D$ of positive integers is an initial interval if $r\in D$ implies $q\in D$ for each $1\le q\le r$.
