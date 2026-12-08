#!/usr/bin/env python3
"""Executable reference model of Pruned Report-and-Run (PR&R).

Follows Algorithms 3 and 4 of Kawarabayashi, Kohara, Masuda,
"Pruned Report-and-Run: An Optimal APSP Algorithm under the
Path-Comparison Model" (arXiv:2612.10885) line by line, for
non-negative integer weights, and checks at run time the invariants
that the Isabelle/LLVM-with-Time formalization is built on:

  * the result equals the shortest-path tree with min-predecessor-ID
    tie-breaking (computed independently by Dijkstra on (dist, hop) keys);
  * C[x,u] = { s | s != x, x settled from s, succ(s,x) = u } at all times;
  * Lemma 9 (``once''): every pair (u, e) in V x E triggers at most one
    scan of C[x,u] in Additional Report, over the whole run;
  * the ghost-free potential argument: the set avail(u,x,t) used in the
    amortized time bound only ever shrinks, and every scan consumes an
    available pair;
  * the operation count stays within an explicit O(n(n+m)) budget.

Usage:  python3 -I model/prr_model.py [trials]
"""

import heapq
import random
import sys

INF = None  # infinity for distance pairs / keys


def lt(a, b):
    """Strict comparison with None as +infinity."""
    if a is None:
        return False
    if b is None:
        return True
    return a < b


class DelStack:
    """Deletable stack: list of (key, vertex) + membership map."""

    def __init__(self):
        self.items = []
        self.pos = {}

    def empty(self):
        return not self.items

    def top(self):
        return self.items[-1][0] if self.items else INF

    def top_vertex(self):
        return self.items[-1][1]

    def __contains__(self, v):
        return v in self.pos

    def push(self, key, v):
        assert v not in self.pos
        self.pos[v] = True
        self.items.append((key, v))

    def pop(self):
        _, v = self.items.pop()
        del self.pos[v]

    def remove_vertex(self, v):
        self.items = [(k, w) for (k, w) in self.items if w != v]
        del self.pos[v]

    def key_of(self, v):
        for k, w in self.items:
            if w == v:
                return k
        return INF


def reference_tree(n, adj, s):
    """Dijkstra on (dist, hop) with min-predecessor tie-break."""
    delta = [INF] * n
    pred = [None] * n
    delta[s] = (0, 0)
    done = [False] * n
    pq = [((0, 0), s)]
    while pq:
        d, x = heapq.heappop(pq)
        if done[x] or d != delta[x]:
            continue
        done[x] = True
        for t, w in adj[x]:
            nd = (d[0] + w, d[1] + 1)
            if lt(nd, delta[t]):
                delta[t] = nd
                heapq.heappush(pq, (nd, t))
    for v in range(n):
        if v == s or delta[v] is None:
            continue
        cands = [x for x in range(n) if delta[x] is not None
                 for (t, w) in adj[x]
                 if t == v and (delta[x][0] + w, delta[x][1] + 1) == delta[v]]
        pred[v] = min(cands)
    succ = [None] * n

    def get_succ(v):
        if succ[v] is None:
            succ[v] = v if pred[v] == s else get_succ(pred[v])
        return succ[v]

    for v in range(n):
        if v != s and delta[v] is not None:
            get_succ(v)
    return delta, pred, succ


def prr(n, edges, check=True):
    adj = [[] for _ in range(n)]
    for (a, b, w) in edges:
        adj[a].append((b, w))
    m = len(edges)
    ref = [reference_tree(n, adj, s) for s in range(n)] if check else None
    delta = (lambda s, v: ref[s][0][v]) if check else None

    D = [[INF] * n for _ in range(n)]
    P = [[None] * n for _ in range(n)]
    S = [[None] * n for _ in range(n)]
    settled = [[False] * n for _ in range(n)]
    L = [[] for _ in range(n)]
    H = [DelStack() for _ in range(n)]
    C = [[[] for _ in range(n)] for _ in range(n)]
    ptr = [0] * m
    cost = {"ops": 0}
    scanned = set()

    def tick(k=1):
        cost["ops"] += k

    def relax(s, x, t, w):
        tick()
        if settled[s][t]:
            return
        d = (D[s][x][0] + w, D[s][x][1] + 1)
        if D[s][t] is None or (d, x) < (D[s][t], P[s][t]):
            D[s][t] = d
            P[s][t] = x
            S[s][t] = t if s == x else S[s][x]

    def settle(s, x):
        tick()
        settled[s][x] = True
        L[s].append(x)
        if s != x:
            C[x][S[s][x]].append(s)
        for (t, w) in adj[x]:
            relax(s, x, t, w)
        while not H[s].empty() and settled[s][H[s].top_vertex()]:
            tick()
            H[s].pop()

    def offer(Q, inQ, s, t):
        tick()
        if settled[s][t]:
            return
        a = None if D[s][t] is None else (D[s][t], t)
        if lt(a, H[s].top()):
            if t in H[s]:
                H[s].remove_vertex(t)
            H[s].push(a, t)
            if not inQ[s]:
                inQ[s] = True
                Q.append(s)

    # ---- the potential-function bookkeeping (ghost, checked only) ----
    def lp(u, t):
        # derived "last pushed key": -inf if settled, key in H if present,
        # +inf otherwise.  Encoded as ('neg',) / key / None.
        if settled[u][t]:
            return ("neg",)
        return H[u].key_of(t) if t in H[u] else INF

    def key_of_edge(u, x, t, w):
        dx = delta(u, x)
        if dx is None:
            return INF
        return ((dx[0] + w, dx[1] + 1), t)

    def avail_set(Q, inQ):
        res = set()
        for u in range(n):
            for (x, t, w) in edges:
                k = key_of_edge(u, x, t, w)
                l = lp(u, t)
                if l == ("neg",):
                    continue
                if lt(k, l) or (l == k and k is not None and inQ[u]
                                and not H[u].empty() and H[u].top_vertex() == t):
                    res.add((u, x, t))
        return res

    def check_C():
        for x in range(n):
            for u in range(n):
                want = sorted(s for s in range(n) if s != x and settled[s][x]
                              and ref[s][2][x] == u)
                assert sorted(C[x][u]) == want, (x, u)

    # ---- PR&R main ----
    tick(n * n + m)  # initialization of matrices / arrays
    for s in range(n):
        D[s][s] = (0, 0)
        settle(s, s)

    prev_avail = None
    for r in range(1, n):
        Q, inQ = [], [False] * n
        tick()
        for e, (s, u, _) in enumerate(edges):  # Initial Report
            tick()
            while ptr[e] < len(L[u]) and settled[s][L[u][ptr[e]]]:
                tick()
                ptr[e] += 1
            if ptr[e] < len(L[u]):
                offer(Q, inQ, s, L[u][ptr[e]])
            elif not H[u].empty():
                offer(Q, inQ, s, H[u].top_vertex())
        if check:
            av = avail_set(Q, inQ)
            if prev_avail is not None:
                assert av <= prev_avail, "avail must only shrink"
            prev_avail = av
        while Q:  # Additional Report
            tick()
            u = Q.pop()
            inQ[u] = False
            t = H[u].top_vertex()
            x = P[u][t]
            if check:
                assert (u, x, t) in prev_avail, "scan must consume avail"
                assert (u, x, t) not in scanned, "Lemma 9 violated"
                assert H[u].top() == (D[u][t], t)
            scanned.add((u, x, t))
            for s in list(C[x][u]):
                tick()
                offer(Q, inQ, s, t)
            if check:
                av = avail_set(Q, inQ)
                assert av <= prev_avail and (u, x, t) not in av
                prev_avail = av
        for s in range(n):  # Run
            tick()
            if not H[s].empty():
                if check:
                    t = H[s].top_vertex()
                    # Lemma 8: the top is the minimal unsettled key
                    cand = [(delta(s, v), v) for v in range(n)
                            if not settled[s][v] and delta(s, v) is not None]
                    assert H[s].top() == min(cand)
                settle(s, H[s].top_vertex())
            elif check:
                assert all(settled[s][v] or delta(s, v) is None
                           for v in range(n))
        if check:
            check_C()
            av = avail_set([], [False] * n)
            assert av <= prev_avail
            prev_avail = av

    if check:
        for s in range(n):
            for v in range(n):
                assert D[s][v] == ref[s][0][v], (s, v, D[s][v], ref[s][0][v])
                assert settled[s][v] == (ref[s][0][v] is not None)
                if v != s and D[s][v] is not None:
                    assert P[s][v] == ref[s][1][v]
                    assert S[s][v] == ref[s][2][v]
    budget = 40 * n * (n + m) + 10
    assert cost["ops"] <= budget, (cost["ops"], budget)
    return D, P, cost["ops"]


def random_graph(rng, n, m, wmax):
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    rng.shuffle(pairs)
    return [(a, b, rng.randint(0, wmax)) for (a, b) in pairs[:m]]


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = random.Random(20261208)
    worst = 0.0
    for i in range(trials):
        n = rng.randint(1, 9)
        m = rng.randint(0, n * (n - 1))
        wmax = rng.choice([0, 1, 2, 5, 100])  # small range => many ties
        edges = random_graph(rng, n, m, wmax)
        _, _, ops = prr(n, edges)
        worst = max(worst, ops / (n * (n + m)))
    print(f"{trials} random graphs OK; max ops/(n(n+m)) = {worst:.2f}")


if __name__ == "__main__":
    main()
