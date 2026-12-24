from collections import deque
from itertools import product
import json

STATE = (2, 1, 3, 1)
COLORS = (1, 2, 3, 4)


def path_valid(colors):
    return all(colors[i] != colors[j] or j - i > colors[i]
               for i in range(len(colors)) for j in range(i + 1, len(colors)))


def motif(vertices, left, right):
    edges = [(i, i + 1) for i in range(vertices - 1)]
    count = vertices
    for at, size in [(0, left), (vertices - 1, right)]:
        if size:
            cycle = [at] + list(range(count, count + size - 1))
            edges.extend(zip(cycle, cycle[1:] + cycle[:1]))
            count += size - 1
    return count, edges


def distances(n, edges):
    nbr = [[] for _ in range(n)]
    for u, v in edges:
        nbr[u].append(v)
        nbr[v].append(u)
    results = []
    for i in range(n):
        d = [n + 1] * n
        d[i] = 0
        todo = deque([i])
        while todo:
            u = todo.popleft()
            for v in nbr[u]:
                if d[v] > d[u] + 1:
                    d[v] = d[u] + 1
                    todo.append(v)
        results.append(d)
    return results


def color_template(spine, left, right, known):
    n, edges = motif(spine, left, right)
    d = distances(n, edges)
    colors = [known.get(i, 0) for i in range(n)]
    assert all(colors[i] == 0 or colors[i] != colors[j] or d[i][j] > colors[i]
               for i in range(n) for j in range(i + 1, n))

    def backtrack():
        uncolored = [i for i in range(n) if not colors[i]]
        if not uncolored:
            return True
        def available(i):
            return [c for c in COLORS if all(colors[j] != c or d[i][j] > c for j in range(n))]
        v, options = min(((i, available(i)) for i in uncolored), key=lambda entry: len(entry[1]))
        for c in options:
            colors[v] = c
            if backtrack():
                return True
        colors[v] = 0
        return False

    assert backtrack(), (spine, left, right, known)
    assert all(colors[i] != colors[j] or d[i][j] > colors[i]
               for i in range(n) for j in range(i + 1, n))
    return ''.join(map(str, colors))


def loops():
    return {d: ''.join(map(str, next(w for w in product(COLORS, repeat=d)
                                    if w[-4:] == STATE and path_valid(STATE + w))))
            for d in range(4, 8)}


def endpoints():
    left = {}
    right = {}
    for s, d in product((3, 4), range(3, 7)):
        left[s, d] = color_template(d + 1, s, 0, dict(enumerate(STATE, d - 3)))
        right[s, d] = color_template(d + 4, 0, s, dict(enumerate(STATE)))
    return left, right


def short_paths():
    results = {}
    for d, a, b in product(range(1, 6), (0, 3, 4), (0, 3, 4)):
        if d == 1 and a and b:
            continue
        if a > b:
            continue
        results[d, a, b] = color_template(d + 1, a, b, {})
    return results


def serialize(rows):
    return [{'parameters': list(k) if isinstance(k, tuple) else [k], 'word': v}
            for k, v in sorted(rows.items())]


if __name__ == '__main__':
    left, right = endpoints()
    results = {'loops': serialize(loops()), 'left': serialize(left),
               'right': serialize(right), 'short': serialize(short_paths())}
    print(json.dumps(results, indent=2))
