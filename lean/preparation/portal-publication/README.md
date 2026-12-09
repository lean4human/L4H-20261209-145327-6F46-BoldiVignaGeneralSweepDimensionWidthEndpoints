# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    General finite-poset sweep dimension and the two width endpoints (Boldi–Vigna)

## Original statement

    Let \(P\) be a finite poset with at least two elements, and let \(w(P)\) be its width, the maximum size of an antichain. An interval \(I\subseteq P\) is an order-convex subset. A sweep system of order \(k\) is a \(k\)-tuple of linear orders \((\preceq_i)_{i=1}^k\) on \(P\) such that, for every interval \(I\) and every \(y\in P\setminus I\), some \(i\) satisfies \(y\preceq_i x\) for every \(x\in I\). Write \(s(P)\) for the smallest such \(k\).
    
    Boldi and Vigna ask which posets attain the lower bound \(\max(2,w(P))\) or the upper bound \(2w(P)\). Prove the following classifications and the general formula supplied by the TrureTuring resolution. If \(\theta(P)\) is the largest cardinality of a subset containing no strict three-element chain, then \(s(P)=\theta(P)\). Moreover, \(s(P)=\max(2,w(P))\) if and only if \(P\) is a chain or an antichain, and \(s(P)=2w(P)\) if and only if \(P\) contains two disjoint antichains of size \(w(P)\) each.

## Source or original work

    Paolo Boldi and Sebastiano Vigna, The lattice of antichains of intervals: Dyck paths, level sets, and sweep dimension, arXiv:2610.41385v1 (2026). Section 6, second bullet, printed p. 31. The endpoint bounds are Corollary 2 on printed p. 26.

## Definitions and assumptions

    Intervals range over all order-convex subsets, including \(\varnothing\) and \(P\). Each sweep order may be any linear order on the carrier, and repetitions are allowed. The forbidden chain in the definition of \(\theta(P)\) has the form \(a<b<c\) in the original partial order. Each of the two antichains in the upper equality case has maximum cardinality. All three claims in the Lean target use the hypothesis \(|P|\ge 2\).
