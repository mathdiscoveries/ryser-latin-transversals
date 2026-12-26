"""Generate publication-quality 300-DPI figures for the manuscript."""

from __future__ import annotations

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as patches
import matplotlib.pyplot as plt
import numpy as np

NAVY = '#143258'
TEAL = '#1E7F74'
AMBER = '#C86D1A'
CRIMSON = '#A82A2A'
SLATE = '#4B5563'
LIGHT_BG = '#F7F9FC'
BORDER = '#CBD5E1'

matplotlib.rcParams.update({
    'font.family': 'sans-serif',
    'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
    'mathtext.fontset': 'dejavusans',
    'axes.edgecolor': SLATE,
    'axes.linewidth': 0.8,
})


def make_hero_graphic(out_dir: Path) -> None:
    """Wide Page-1 graphical overview (6.51in x 1.60in at 300 DPI)."""
    fig, axes = plt.subplots(
        1, 3, figsize=(6.51, 1.60), dpi=300,
        gridspec_kw={'width_ratios': [1.05, 1.15, 0.95], 'wspace': 0.34},
    )
    fig.patch.set_facecolor('white')

    # Panel A: Mod-4 Z2 defect zigzag
    ax = axes[0]
    ns = np.array([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21])
    dmin = np.array([(n + 1) // 2 if n % 4 == 1 else n for n in ns])
    n1 = ns[ns % 4 == 1]
    d1 = dmin[ns % 4 == 1]
    n3 = ns[ns % 4 == 3]
    d3 = dmin[ns % 4 == 3]

    ax.axhline(0, color=CRIMSON, lw=1.0, ls='--', alpha=0.8)
    ax.plot(ns, dmin, color=SLATE, lw=0.9, alpha=0.5, zorder=1)
    ax.plot(n1, d1, 'o-', color=TEAL, ms=4.2, lw=1.3, label=r'$n \equiv 1\ (4)$')
    ax.plot(n3, d3, 's-', color=NAVY, ms=4.0, lw=1.3, label=r'$n \equiv 3\ (4)$')
    ax.set_title('(a) $\\mathbb{Z}_2$ Defect Floor (Odd $n$)', fontsize=8.0, fontweight='bold', color=NAVY, pad=4)
    ax.set_xlabel('Order $n$', fontsize=7.5, labelpad=2)
    ax.set_ylabel(r'$D_{\min}^{\mathbb{Z}_2}(n)$', fontsize=7.5, labelpad=2)
    ax.set_xticks([1, 5, 9, 13, 17, 21])
    ax.set_ylim(-1.5, 22)
    ax.tick_params(labelsize=6.8)
    ax.legend(fontsize=6.4, loc='upper left', frameon=False, handlelength=1.4)
    ax.grid(axis='y', ls=':', lw=0.5, alpha=0.5)
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)

    # Panel B: Order-7 147 main classes split & total sign-nullity
    ax = axes[1]
    cats = ['Odd $T$', 'Even $T$\n(non-null)', 'Single-\nzero', 'Total\nnull ($4|T$)']
    vals = [90, 53, 2, 2]
    colors = [NAVY, TEAL, AMBER, CRIMSON]
    bars = ax.bar(range(len(cats)), vals, color=colors, width=0.58, edgecolor='white', lw=0.6)
    for bar, v in zip(bars, vals):
        ax.text(
            bar.get_x() + bar.get_width() * 0.5, v + 2.5, f'{v}',
            ha='center', va='bottom', fontsize=7.2, fontweight='bold', color='#111827',
        )
    ax.set_title('(b) Order-7 Classes ($147$ total; $T=0$: $0$)', fontsize=8.0, fontweight='bold', color=NAVY, pad=4)
    ax.set_xticks(range(len(cats)))
    ax.set_xticklabels(cats, fontsize=6.5)
    ax.set_ylim(0, 108)
    ax.tick_params(axis='y', labelsize=6.8)
    ax.grid(axis='y', ls=':', lw=0.5, alpha=0.5)
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)

    # Panel C: Z_4 polyhedral hierarchy
    ax = axes[2]
    y_pos = np.array([0, 1, 2, 3])
    labels = [r'$\nu(\mathbb{Z}_4)$', r'$\mathrm{CG}_1(P_{\mathrm{line}})$', '5-clq $\\mathrm{CG}_1$', r'$\nu^*_{\mathrm{clique}}$']
    bounds = [3.0, 24 / 7, 32 / 9, 4.0]
    exact_lbls = ['3', '24/7', '32/9', '4']
    bar_cols = [TEAL, NAVY, AMBER, CRIMSON]
    ax.barh(y_pos, bounds, height=0.55, color=bar_cols, alpha=0.9)
    for yp, b, lbl in zip(y_pos, bounds, exact_lbls):
        ax.text(b + 0.08, yp, lbl, va='center', ha='left', fontsize=7.2, fontweight='bold', color='#111827')
    ax.set_title('(c) $\\mathbb{Z}_4$ LP & $\\mathrm{CG}_1$ Bounds', fontsize=8.0, fontweight='bold', color=NAVY, pad=4)
    ax.set_yticks(y_pos)
    ax.set_yticklabels(labels, fontsize=6.6)
    ax.set_xlim(2.5, 4.65)
    ax.set_xticks([3.0, 3.5, 4.0])
    ax.tick_params(axis='x', labelsize=6.8)
    ax.grid(axis='x', ls=':', lw=0.5, alpha=0.5)
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)

    fig.subplots_adjust(left=0.065, right=0.985, top=0.84, bottom=0.22, wspace=0.38)
    fig.savefig(out_dir / 'hero_graphic.png', dpi=300)
    plt.close(fig)


def make_discovery_architecture(out_dir: Path) -> None:
    """Section 1 proof and verification architecture diagram."""
    fig, ax = plt.subplots(figsize=(7.2, 2.85), dpi=300)
    fig.patch.set_facecolor('white')
    ax.set_facecolor('white')
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 4.4)
    ax.axis('off')

    def box(
        x: float,
        y: float,
        w: float,
        h: float,
        title: str,
        body: str,
        col: str,
        bg: str = LIGHT_BG,
        title_fs: float = 7.2,
        body_fs: float = 6.1,
    ) -> None:
        rect = patches.FancyBboxPatch(
            (x, y), w, h,
            boxstyle='round,pad=0.04,rounding_size=0.08',
            linewidth=1.1, edgecolor=col, facecolor=bg,
        )
        ax.add_patch(rect)
        title_y = y + h - 0.11
        ax.text(x + w * 0.5, title_y, title, ha='center', va='top', fontsize=title_fs, fontweight='bold', color=col)
        ax.plot([x + 0.12, x + w - 0.12], [title_y - 0.23, title_y - 0.23], color=col, lw=0.5, alpha=0.35)
        body_y = y + (h - 0.34) * 0.48
        ax.text(x + w * 0.5, body_y, body, ha='center', va='center', fontsize=body_fs, color='#1F2937', linespacing=1.24)

    # Top banner
    box(
        1.55, 3.55, 6.9, 0.75,
        r'Ryser Odd-Order Transversal Problem (Open for Odd $n \geq 11$)',
        'Conjecture: every odd-order Latin square satisfies $T(L) \\geq 1$ (even orders fail: $T(\\mathbb{Z}_{2k}) = 0$ for $k \\geq 1$).\nWhich algebraic, trade, parity, and polyhedral walls block standard proof routes?',
        NAVY, bg='#EEF3F9', title_fs=7.5, body_fs=6.3,
    )

    # Three middle prongs
    box(
        0.15, 1.38, 3.05, 1.85,
        'Prong 1: Algebraic & Trade Locks',
        'Even $\\mathbb{Z}_{2k}$ ($\\nu(\\mathbb{Z}_8)=7$), odd $\\Delta$ no-go\n& mod-4 $\\mathbb{Z}_2$ defect floor ($n \\leq 21$).\nOdd group mates ($F_{21}$) & $n=15$ lift\n($T \\geq 405$). Intercalate law, Vandermonde,\n$\\mathbb{Z}_5/\\mathbb{Z}_7$ radii, all $d=9$ $\\mathbb{Z}_7$ trades ($T=19$).',
        TEAL,
    )
    box(
        3.47, 1.38, 3.06, 1.85,
        'Prong 2: Exact Census & Extremes',
        'Orbit-stabilizer census for $n = 1\\dots 7$\n(147 main, 564 isotopy at $n=7$;\n6/12 $T=0$ at $n=6$; 0/147 at $n=7$).\nOrder-9 LS9fewtrans ($T=68$, Lean 4);\nMITM DP audits: LS11 (778),\nBean order-13 (11,744).',
        NAVY,
    )
    box(
        6.80, 1.38, 3.05, 1.85,
        'Prong 3: Parity & LP Walls',
        'Walsh–Hadamard $\\Rightarrow 4 \\mid T$ under total\nsign-nullity; 2/147 $n=7$ classes null\n($T=24, 16$). Non-line cliques $\\leq 4 \\Rightarrow$\n$\\nu^* = n$ ($n\\geq 4$); on $\\mathbb{Z}_4$, $\\mathrm{CG}_1(P_{\\mathrm{line}}) \\leq 24/7$\n$< 32/9 < 4$ & $S_9$ exact CG rank 2 ($27/13$).',
        AMBER,
    )

    # Bottom dual-tier verification bar
    box(
        0.15, 0.12, 5.45, 0.96,
        'Pure-Kernel Lean 4 (70/70 Compared Theorems, 0 sorry)',
        'Standard axioms only (0 custom axioms); 247/247 declarations checked in\nVerify.lean; 50/50 nonvacuity witnesses in receipt (70/73 claims, 96%).',
        TEAL, bg='#EFFAF7', title_fs=7.0, body_fs=6.1,
    )
    box(
        5.88, 0.12, 3.97, 0.96,
        'Audited Zero-Float Python (3/73 Claims)',
        'Integer & Fraction arithmetic only:\n$n\\leq 7$ orbit census, $n=7$ 147-class sweep,\nand $n=11, 13$ MITM DP checks.',
        CRIMSON, bg='#FDF2F2', title_fs=7.0, body_fs=6.1,
    )

    arrow_kw = dict(arrowstyle='->', lw=1.0, color=SLATE, shrinkA=2, shrinkB=2)
    ax.annotate('', xy=(1.68, 3.26), xytext=(3.6, 3.53), arrowprops=arrow_kw)
    ax.annotate('', xy=(5.00, 3.26), xytext=(5.0, 3.53), arrowprops=arrow_kw)
    ax.annotate('', xy=(8.32, 3.26), xytext=(6.4, 3.53), arrowprops=arrow_kw)
    ax.annotate('', xy=(2.10, 1.11), xytext=(1.68, 1.36), arrowprops=arrow_kw)
    ax.annotate('', xy=(3.90, 1.11), xytext=(5.00, 1.36), arrowprops=arrow_kw)
    ax.annotate('', xy=(4.95, 1.11), xytext=(8.32, 1.36), arrowprops=arrow_kw)
    ax.annotate('', xy=(7.40, 1.11), xytext=(5.30, 1.36), arrowprops=arrow_kw)
    ax.annotate('', xy=(8.32, 1.11), xytext=(8.32, 1.36), arrowprops=arrow_kw)

    fig.subplots_adjust(left=0.01, right=0.99, top=0.99, bottom=0.01)
    fig.savefig(out_dir / 'discovery_architecture.png', dpi=300)
    plt.close(fig)


def make_fig1_defect_and_radii(out_dir: Path) -> None:
    """Technical Figure 1: Z_2 defect dichotomy and Z_5/Z_7 perturbation radii."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.8, 2.20), dpi=300)
    fig.patch.set_facecolor('white')

    # Left: Exact Mod-4 Z_2 defect dichotomy n=1..21
    ns = np.array([1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21])
    dmin = np.array([(n + 1) // 2 if n % 4 == 1 else n for n in ns])
    n1 = ns[ns % 4 == 1]
    d1 = dmin[ns % 4 == 1]
    n3 = ns[ns % 4 == 3]
    d3 = dmin[ns % 4 == 3]

    ax1.axhline(0, color=CRIMSON, lw=1.0, ls='--', label='Zero-defect odd wall (impossible)')
    ax1.plot(ns, ns, color=NAVY, lw=0.9, ls=':', alpha=0.5)
    ax1.plot(ns, (ns + 1) / 2, color=TEAL, lw=0.9, ls=':', alpha=0.5)
    ax1.plot(ns, dmin, color=SLATE, lw=0.8, alpha=0.45)
    ax1.plot(n1, d1, 'o', color=TEAL, ms=5.0, label=r'$n \equiv 1\ (4):\ (n+1)/2$')
    ax1.plot(n3, d3, 's', color=NAVY, ms=4.8, label=r'$n \equiv 3\ (4):\ n$')

    wit_notes = [
        (5, 3, 'T=3', (4, -9)),
        (7, 7, 'T=133', (-18, 5)),
        (9, 5, 'T=158', (3, -9)),
        (11, 11, 'T=37,851', (-14, 6)),
        (13, 7, 'T=52,865', (4, -9)),
    ]
    for xn, yd, txt, off in wit_notes:
        ax1.annotate(
            txt, xy=(xn, yd), xytext=off, textcoords='offset points',
            fontsize=6.2, color='#1F2937',
        )

    ax1.set_title('(a) Mod-4 $\\mathbb{Z}_2$ Minimum Defect Law', fontsize=8.4, fontweight='bold', color=NAVY)
    ax1.set_xlabel('Odd order $n$', fontsize=7.8)
    ax1.set_ylabel(r'$D_{\min}^{\mathbb{Z}_2}(n)$', fontsize=7.8)
    ax1.set_xticks(ns)
    ax1.set_ylim(-2.2, 24.5)
    ax1.tick_params(labelsize=7.0)
    ax1.legend(fontsize=5.8, loc='upper left', frameon=True, facecolor='white', framealpha=0.94, handlelength=1.3, borderpad=0.3)
    ax1.grid(True, ls=':', lw=0.5, alpha=0.5)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Right: Z_5 & Z_7 perturbation & cofactor radii
    labels = [
        r'$\mathbb{Z}_5$' + '\nmin trade',
        r'$\mathbb{Z}_5$' + '\noff-trade\n' + r'$5 \mid S_{cs}^{(0,0)}$',
        r'$\mathbb{Z}_7$' + '\nmin trade\n(66 sq.)',
        r'$\mathbb{Z}_7$' + '\nunred.\n' + r'$7 \mid S_{cs}^{(0,0)}$',
        r'$\mathbb{Z}_7$' + '\nred.\n' + r'$7 \mid S_{cs}^{(0,0)}$',
    ]
    radii = [8, 8, 9, 9, 10]
    cols = [TEAL, TEAL, NAVY, AMBER, CRIMSON]
    xs = np.arange(len(labels))
    bars = ax2.bar(xs, radii, width=0.56, color=cols, edgecolor='white')
    for b, r in zip(bars, radii):
        ax2.text(b.get_x() + b.get_width() * 0.5, r + 0.25, f'd = {r}', ha='center', va='bottom', fontsize=7.2, fontweight='bold')
    ax2.annotate(
        'All 66 $d=9$ reduced trades:\n$T = 19$ & internal zero mod 7',
        xy=(1.72, 7.6), xytext=(1.25, 12.1),
        fontsize=6.5, color=NAVY, ha='center',
        arrowprops=dict(arrowstyle='->', lw=0.8, color=NAVY),
        bbox=dict(boxstyle='round,pad=0.22', fc='#EEF3F9', ec=NAVY, lw=0.7),
    )
    ax2.set_title('(b) Minimal Trade & $p \\mid S_{cs}^{(0,0)}$ Radii', fontsize=8.4, fontweight='bold', color=NAVY)
    ax2.set_xticks(xs)
    ax2.set_xticklabels(labels, fontsize=6.6)
    ax2.set_ylabel('Hamming distance from $\\mathbb{Z}_p$', fontsize=7.8)
    ax2.set_ylim(0, 14.8)
    ax2.tick_params(axis='y', labelsize=7.0)
    ax2.grid(axis='y', ls=':', lw=0.5, alpha=0.5)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.subplots_adjust(left=0.075, right=0.985, top=0.86, bottom=0.24, wspace=0.28)
    fig.savefig(out_dir / 'fig1_defect_and_radii.png', dpi=300)
    plt.close(fig)


def make_fig2_census_nullspace_z4(out_dir: Path) -> None:
    """Technical Figure 2: Order-7 signed-sum nullspace & Z_4 S_9 cutting geometry."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.8, 2.30), dpi=300, gridspec_kw={'width_ratios': [1.28, 0.92]})
    fig.patch.set_facecolor('white')

    # Left: Realized T distribution across the 147 order-7 main classes
    n7_spectrum = [3, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
                   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 41, 43, 45, 47, 55, 63, 133]
    y_odd = [t for t in n7_spectrum if t % 2 == 1]
    y_even = [t for t in n7_spectrum if t % 2 == 0]
    ax1.scatter(y_odd, [1.0] * len(y_odd), s=20, color=NAVY, zorder=3, label='Realized odd $T$ (23 distinct, 90 classes)')
    ax1.scatter(y_even, [0.55] * len(y_even), s=22, marker='s', color=TEAL, zorder=3, label='Realized even $T$ (13 distinct, 57 classes)')
    ax1.scatter([0], [0.55], s=42, marker='x', color=CRIMSON, lw=1.6, zorder=4, label='Empty $T=0$ (0/147 classes)')
    ax1.scatter([16, 24], [0.55, 0.55], s=58, facecolors='none', edgecolors=CRIMSON, lw=1.4, zorder=5)

    ax1.annotate('LS7mu (T=3)', xy=(3, 1.03), xytext=(6, 1.28), fontsize=6.7, color=NAVY,
                 arrowprops=dict(arrowstyle='->', lw=0.7, color=NAVY))
    ax1.annotate('Cayley Z_7 (T=133)', xy=(133, 0.96), xytext=(88, 0.72), fontsize=6.7, color=NAVY,
                 arrowprops=dict(arrowstyle='->', lw=0.7, color=NAVY))
    ax1.annotate('Total sign-null:\nT=16 (3 bach.), T=24', xy=(20, 0.52), xytext=(36, 0.16),
                 fontsize=6.7, color=CRIMSON,
                 arrowprops=dict(arrowstyle='->', lw=0.8, color=CRIMSON))

    ax1.set_title('(a) Realized $T(L)$ Values Across $147$ Order-7 Classes', fontsize=8.3, fontweight='bold', color=NAVY)
    ax1.set_xlabel('Transversal count $T(L)$', fontsize=8.0)
    ax1.set_yticks([0.55, 1.0])
    ax1.set_yticklabels(['Even $T$', 'Odd $T$'], fontsize=7.4)
    ax1.set_xlim(-6, 142)
    ax1.set_ylim(0.05, 1.85)
    ax1.tick_params(axis='x', labelsize=7.2)
    ax1.legend(fontsize=6.3, loc='upper right', frameon=True, facecolor='white')
    ax1.grid(axis='x', ls=':', lw=0.5, alpha=0.5)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Right: Z_4 grid showing S_9, Q_4 (tri1), Q_5 (tri3)
    ax2.set_xlim(0, 4)
    ax2.set_ylim(4, 0)
    ax2.set_aspect('equal')
    s9 = {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (2, 0), (3, 0), (3, 3)}
    q4 = {(0, 1), (1, 0), (1, 1)}
    q5 = {(0, 3), (3, 0), (3, 3)}
    for r in range(4):
        for c in range(4):
            val = (r + c) % 4
            if (r, c) in q4:
                fc = '#CBEAE4'
                ec = TEAL
                lw = 1.3
            elif (r, c) in q5:
                fc = '#FDE4C8'
                ec = AMBER
                lw = 1.3
            elif (r, c) in s9:
                fc = '#DCE7F5'
                ec = NAVY
                lw = 1.1
            else:
                fc = '#FFFFFF'
                ec = BORDER
                lw = 0.7
            rect = patches.Rectangle((c + 0.04, r + 0.04), 0.92, 0.92, facecolor=fc, edgecolor=ec, lw=lw)
            ax2.add_patch(rect)
            txt_col = NAVY if (r, c) in s9 else SLATE
            ax2.text(c + 0.5, r + 0.44, f'{val}', ha='center', va='center', fontsize=9.5, fontweight='bold', color=txt_col)
            if (r, c) in q4:
                ax2.text(c + 0.5, r + 0.78, 'Q4', ha='center', va='center', fontsize=6.0, color=TEAL, fontweight='bold')
            elif (r, c) in q5:
                ax2.text(c + 0.5, r + 0.78, 'Q5', ha='center', va='center', fontsize=6.0, color=AMBER, fontweight='bold')
            elif (r, c) in s9:
                ax2.text(c + 0.5, r + 0.78, 'S9', ha='center', va='center', fontsize=6.0, color=NAVY)
    ax2.set_xticks([0.5, 1.5, 2.5, 3.5])
    ax2.set_xticklabels(['c=0', 'c=1', 'c=2', 'c=3'], fontsize=7.0)
    ax2.set_yticks([0.5, 1.5, 2.5, 3.5])
    ax2.set_yticklabels(['r=0', 'r=1', 'r=2', 'r=3'], fontsize=7.0)
    ax2.set_title('(b) $\\mathbb{Z}_4$ Support $S_9$ ($|S_9|=9$, $\\nu=2$)', fontsize=8.3, fontweight='bold', color=NAVY)
    for sp in ax2.spines.values():
        sp.set_visible(False)

    fig.tight_layout(pad=0.8)
    fig.savefig(out_dir / 'fig2_census_nullspace_z4.png', dpi=300)
    plt.close(fig)


def main() -> None:
    """Render all manuscript figures to the local directory."""
    out_dir = Path(__file__).resolve().parent
    make_hero_graphic(out_dir)
    make_discovery_architecture(out_dir)
    make_fig1_defect_and_radii(out_dir)
    make_fig2_census_nullspace_z4(out_dir)
    print('Rendered 4 figures in', out_dir)


if __name__ == '__main__':
    main()
