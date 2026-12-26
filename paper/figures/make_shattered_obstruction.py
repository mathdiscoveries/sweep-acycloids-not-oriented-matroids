#!/usr/bin/env python3
"""Figure 2: Exact shattered-set phase transition and matroid-augmentation
obstruction at n = 6.

Left panel: exact Cayley component-size decomposition of the 2-component
spanning forests of K_6 by |C_F(6)| = c (1 <= c <= 5), showing all 1,080
shattered by W(6, 2) vs the 455 with c <= 4 shattered by W(6, 3).
Right panel: explicit star A (size 3, |C_A(6)| = 4) and disjoint tree B
(size 4) violating the matroid augmentation axiom (I3) for W(6, 3).

Drawn at 1:1 print scale (7.0 in x 2.85 in, 300 DPI); every label >= 8 pt.

Run: python3 make_shattered_obstruction.py > shattered_obstruction.out
"""

# Standard Library
from itertools import combinations, permutations
from math import comb
from pathlib import Path

# Third Party
from matplotlib.patches import Circle, FancyBboxPatch
import matplotlib.pyplot as plt

# First Party
from style import AMBER_BG, CRIMSON, DARK_NAVY, GOLD, INK, NAVY, RULE, TINT

HERE = Path(__file__).resolve().parent
WIDTH, HEIGHT = 7.0, 2.85


def cayley_forest_counts(n):
    """Exact number of 2-component forests on [n] whose component containing
    vertex n has size c (1 <= c <= n - 1): C(n-1, c-1) * c^(c-2) * (n-c)^(n-c-2)."""
    counts = []
    for c in range(1, n):
        t1 = 1 if c == 1 else c ** (c - 2)
        t2 = 1 if (n - c) == 1 else (n - c) ** (n - c - 2)
        counts.append(comb(n - 1, c - 1) * t1 * t2)
    return counts


def verify_shattered_n6(counts):
    """Cross-check analytic counts against direct enumeration of W(6,2) and W(6,3)."""
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    for m, expected in ((2, sum(counts)), (3, sum(counts[:4]))):
        words = [p for p in permutations(range(6)) if m - 1 <= p.index(5) <= 6 - m]
        vecs = set()
        for p in words:
            pos = {v: t for t, v in enumerate(p)}
            vecs.add(sum(1 << k for k, (i, j) in enumerate(pairs) if pos[i] < pos[j]))
        got = 0
        for sub in combinations(range(len(pairs)), 4):
            mask = sum(1 << s for s in sub)
            if len({v & mask for v in vecs}) == 16:
                got += 1
        assert got == expected, f'm={m}: got {got}, expected {expected}'


def draw_graph(ax, pos, edges, color, highlight_v6=False):
    for u, v in edges:
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        ax.plot([x1, x2], [y1, y2], color=color, linewidth=1.8, zorder=2)
    for v, (x, y) in pos.items():
        fc = GOLD if (v == 6 and highlight_v6) else ('white' if v < 6 else AMBER_BG)
        ec = DARK_NAVY if v == 6 else NAVY
        ax.add_patch(Circle((x, y), 0.135, facecolor=fc, edgecolor=ec,
                            linewidth=1.1, zorder=3))
        ax.text(x, y, str(v), fontsize=8, ha='center', va='center',
                color=INK, fontweight='bold' if v == 6 else 'normal', zorder=4)


def main():
    counts = cayley_forest_counts(6)
    verify_shattered_n6(counts)

    fig = plt.figure(figsize=(WIDTH, HEIGHT))

    # Left panel: Cayley bar chart
    ax1 = fig.add_axes([0.085, 0.20, 0.425, 0.67])
    cs = [1, 2, 3, 4, 5]
    colors = [NAVY, NAVY, NAVY, NAVY, GOLD]
    bars = ax1.bar(cs, counts, width=0.60, color=colors, edgecolor=DARK_NAVY,
                   linewidth=0.8, zorder=3)
    ax1.grid(axis='y', linestyle=':', color=RULE, linewidth=0.7, zorder=0)
    ax1.set_axisbelow(True)
    ax1.set_xticks(cs)
    ax1.set_xticklabels([f'c = {c}' for c in cs], fontsize=8, color=INK)
    ax1.set_yticks([0, 200, 400, 600])
    ax1.set_yticklabels(['0', '200', '400', '600'], fontsize=8, color=INK)
    ax1.set_ylim(0, 760)
    ax1.set_xlabel(r'Component size $c = |C_F(6)|$', fontsize=8.5, color=INK,
                   labelpad=4)
    ax1.set_ylabel('Shattered 4-sets', fontsize=8.5, color=INK, labelpad=3)
    ax1.set_title('(a) Shattered 4-sets at n = 6', fontsize=9,
                  fontweight='bold', color=DARK_NAVY, loc='left', pad=6)
    for b, val in zip(bars, counts):
        ax1.text(b.get_x() + b.get_width() / 2, val + 18, str(val),
                 ha='center', va='bottom', fontsize=8, fontweight='bold',
                 color=INK)
    ax1.axvline(4.5, color=CRIMSON, linestyle='--', linewidth=1.2, zorder=4)
    ax1.text(2.35, 635, f'W(6, 3): {sum(counts[:4])} sets\n' + r'($c \leq 4$)',
             fontsize=8, ha='center', va='center', color=DARK_NAVY,
             bbox=dict(boxstyle='round,pad=0.25', facecolor=TINT,
                       edgecolor=NAVY, linewidth=0.7))
    ax1.text(4.36, 455, 'cut at\nm = 3', fontsize=8, ha='right', va='center',
             color=CRIMSON, fontweight='bold')
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Right panel: explicit (A, B) matroid augmentation witness
    ax2 = fig.add_axes([0.555, 0.03, 0.435, 0.92])
    ax2.set_xlim(0, 3.2)
    ax2.set_ylim(0, 2.70)
    ax2.axis('off')
    ax2.text(0.02, 2.57, '(b) Matroid (I3) failure in W(6, 3)',
             fontsize=9, fontweight='bold', color=DARK_NAVY, va='center')

    # Top box: Star A
    ax2.add_patch(FancyBboxPatch((0.02, 1.46), 3.14, 0.96,
                                 boxstyle='round,pad=0,rounding_size=0.06',
                                 facecolor=TINT, edgecolor=NAVY, linewidth=0.8))
    ax2.text(0.12, 2.28, r'Star $A$ ($|A|=3,\ |C_A(6)|=4$): shattered',
             fontsize=8, fontweight='bold', color=DARK_NAVY, va='center')
    pos_a = {1: (0.45, 1.64), 2: (1.05, 1.64), 3: (1.65, 1.64),
             4: (2.25, 1.64), 5: (2.82, 1.64), 6: (1.05, 1.98)}
    draw_graph(ax2, pos_a, [(1, 6), (2, 6), (3, 6)], NAVY, highlight_v6=True)

    # Bottom box: Tree B (non-crossing, non-collinear layout)
    ax2.add_patch(FancyBboxPatch((0.02, 0.42), 3.14, 0.96,
                                 boxstyle='round,pad=0,rounding_size=0.06',
                                 facecolor=AMBER_BG, edgecolor=GOLD, linewidth=0.8))
    ax2.text(0.12, 1.24, r'Tree $B$ ($|B|=4,\ |C_B(6)|=1$): shattered',
             fontsize=8, fontweight='bold', color=DARK_NAVY, va='center')
    pos_b = {1: (0.48, 0.79), 4: (1.18, 1.00), 5: (1.95, 0.94),
             2: (1.18, 0.58), 3: (1.95, 0.58), 6: (2.78, 0.79)}
    draw_graph(ax2, pos_b, [(1, 2), (2, 3), (1, 4), (1, 5)], GOLD,
               highlight_v6=False)

    # Bottom explanation strip
    ax2.text(1.59, 0.26, 'Add (1,2) or (2,3) to A: triangle with 6 (cycle).',
             fontsize=8, ha='center', va='center', color=CRIMSON)
    ax2.text(1.59, 0.08, 'Add (1,4) or (1,5) to A: |C(6)| = 5 > 4.',
             fontsize=8, ha='center', va='center', color=CRIMSON)

    out = HERE / 'shattered_obstruction.png'
    fig.savefig(out, dpi=300)
    print(f'shattered_obstruction.png: {WIDTH} in x {HEIGHT} in at 300 DPI')
    print(f'n=6 Cayley counts c=1..5: {counts}; W(6,2)={sum(counts)}; W(6,3)={sum(counts[:4])}')


if __name__ == '__main__':
    main()
