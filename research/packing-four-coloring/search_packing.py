from collections import deque
from itertools import combinations, product
import json
import sys


def masks(n, edges):
    nbr = [set() for _ in range(n)]
    for a, b in edges:
        nbr[a].add(b)
        nbr[b].add(a)
    assert max(map(len, nbr)) <= 3
    assert all(len(nbr[b]) != 3 for a in range(n) for b in nbr[a] if len(nbr[a]) == 3)
    for a in range(n):
        if len(nbr[a]) != 3:
            continue
        assert any(v in nbr[u] or (nbr[u] & nbr[v]) - {a}
                   for u, v in combinations(nbr[a], 2))
    radii = []
    for v in range(n):
        this = []
        seen = near = {v}
        for _ in range(4):
            near = set().union(*(nbr[u] for u in near)) - seen
            seen = seen | near
            this.append(sum(1 << u for u in seen if u != v))
        radii.append(this)
    return radii


def solve(n, edges):
    radius = masks(n, edges)
    initial = (1 << n) - 1
    colors = [-1] * n
    nodes = 0

    def visit(free, blocked):
        nonlocal nodes
        nodes += 1
        if not free:
            return True
        best_count = 5
        v = -1
        best_options = []
        bits = free
        while bits:
            bit = bits & -bits
            bits -= bit
            options = [c for c in range(4) if not blocked[c] & bit]
            if not options:
                return False
            count = len(options)
            if count < best_count:
                best_count = count
                v = bit.bit_length() - 1
                best_options = options
                if count == 1:
                    break
        for c in best_options:
            future = list(blocked)
            future[c] |= radius[v][c]
            colors[v] = c + 1
            if visit(free ^ (1 << v), future):
                return True
        return False

    if visit(initial, [0, 0, 0, 0]):
        for v, color in enumerate(colors):
            assert not any(colors[u] == color and radius[v][color-1] >> u & 1
                           for u in range(n) if u != v)
        return colors, nodes
    return None, nodes


def path_graph(length, marks, ends):
    edges = [(i, i + 1) for i in range(length - 1)]
    n = length
    for m in marks:
        edges.extend([(n, m - 1), (n, m + 1)])
        n += 1
    for endpoint, size in zip((0, length - 1), ends):
        if size:
            ring = [endpoint] + list(range(n, n + size - 1))
            edges.extend(zip(ring, ring[1:] + ring[:1]))
            n += size - 1
    return n, edges


def cycle_graph(length, marks):
    edges = [(i, (i + 1) % length) for i in range(length)]
    n = length
    for m in marks:
        edges.extend([(n, (m - 1) % length), (n, (m + 1) % length)])
        n += 1
    return n, edges


def spaced(first, stop, active=()):
    yield active
    for i in range(first, stop):
        yield from spaced(i + 4, stop, active + (i,))


def census(max_spine):
    cases = 0
    for length in range(3, max_spine + 1):
        batch = 0
        for left, right in product((0, 3, 4), repeat=2):
            for marks in spaced(3 if left else 1, length - (3 if right else 1)):
                n, edges = path_graph(length, marks, (left, right))
                solution, nodes = solve(n, edges)
                cases += 1
                batch += 1
                if solution is None:
                    return {"graph": "path", "spine": length, "marks": marks, "ends": (left, right),
                            "n": n, "edges": edges, "nodes": nodes, "cases": cases}
        for marks in ([()] if length == 3 else [(), *spaced(4, length - 3, (0,))]):
            n, edges = cycle_graph(length, marks)
            solution, nodes = solve(n, edges)
            cases += 1
            batch += 1
            if solution is None:
                return {"graph": "cycle", "spine": length, "marks": marks,
                        "n": n, "edges": edges, "nodes": nodes, "cases": cases}
        print(f"spine={length} cases={batch} cumulative={cases}", flush=True)
    return {"verified": cases, "spine_through": max_spine}


if __name__ == "__main__":
    result = census(int(sys.argv[1]))
    print(json.dumps(result, indent=2))
    if "edges" in result:
        with open("counterexample.json", "w") as output:
            json.dump(result, output, indent=2)
