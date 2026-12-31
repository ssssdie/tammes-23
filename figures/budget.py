"""Draw the separation tradeoff from the certified endpoints and stress.

This script is for illustration. It recomputes arcs at ordinary precision;
the interval proof is in certificate/budget.py.
"""
import csv
from math import log, exp, log10
from pathlib import Path

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
TABLES = HERE.parent / "tables"
ink, teal, red, grey = "#192e3d", "#086b78", "#b74022", "#7e9199"
mpl.rcParams.update({"pdf.fonttype": 42, "font.family": "DejaVu Sans",
                     "font.size": 8.5, "text.color": ink, "axes.labelcolor": ink,
                     "axes.linewidth": .6, "mathtext.fontset": "stix"})


def read(name):
    with (TABLES / (name+".csv")).open(encoding="ascii") as f:
        return list(csv.DictReader(f))


def edge(i, j):
    return "%d-%d" % tuple(sorted((i, j)))


def chart(B):
    return log10(1+10000*B)


def data():
    rows = read("tradeoff")
    weights = {edge(int(r["i"]), int(r["j"])): float(r["w"]) for r in read("stress")}
    c = .7228469848683996669
    z = dict.fromkeys(weights, 0.)
    for hub, rim, sign in ((2, (6,1,10,3,12), 1), (0, (6,4,7,5,12), -1)):
        for i, j in zip(rim, rim[1:]):
            z[edge(i,j)] = -sign*(1+c)/(2*c)
        for j in rim[1:4]:
            z[edge(hub,j)] = sign
        for j in (6,12):
            z[edge(hub,j)] = -sign*(3*c+1)*(1+c)/(2*(c*c-2*c-1))
    x, y, opened = [], [], []
    for a, b in zip(rows, rows[1:]):
        opened.extend(a["opened"].split())
        for k in range(33):
            f = k/32
            v = (1-f)*log(float(a["u"]))+f*log(float(b["u"]))
            lo, hi = sorted(float(r["stress_shift"]) for r in (a,b))
            for _ in range(44):
                s = (lo+hi)/2
                total = sum(z[i]*(v-log(weights[i]+s*z[i])) for i in opened)
                if total > 0:
                    lo = s
                else:
                    hi = s
            y0 = {i:v-log(weights[i]+s*z[i]) for i in opened}
            B = sum(weights[i]*d for i, d in y0.items())
            cost = 2*exp(B)*(43-len(opened)+sum(exp(-d) for d in y0.values()))
            if k in (0,32):
                record = a if not k else b
                assert abs(B-float(record["B"])) < 1e-11
                assert abs(cost-float(record["ordered_coefficient"])) < 1e-10
            x.append(chart(B))
            y.append(cost)
    return x+[chart(1)], y+[y[-1]], [chart(float(r["B"])) for r in rows], \
        [int(r["tight_after"]) for r in rows]


def draw():
    x, y, changes, counts = data()
    fig, (a,b) = plt.subplots(2, 1, figsize=(6, 3.24), sharex=True,
                              gridspec_kw={"height_ratios":[1.55,1]})
    fig.subplots_adjust(left=.108, right=.969, top=.964, bottom=.16, hspace=.20)
    ticks = [0, .0001, .001, .01, .1, 1]
    for ax in (a,b):
        for side in ("right","top"):
            ax.spines[side].set_visible(False)
        for side in ("left","bottom"):
            ax.spines[side].set_color(grey)
        ax.grid(axis="y", color="#dbe3e5", lw=.5)
        ax.tick_params(axis="both", colors=ink, length=2.5, pad=3, width=.6)
        ax.set_xlim(0, chart(1))
        for k in (1,-1):
            ax.axvline(changes[k], color=grey, lw=.8, ls=(0,(2.4,2.4)))
    a.set_ylim(56.5,88.8)
    a.set_yticks([60,70,80,86])
    a.set_ylabel("Coefficient  "+r"$K(B)$", labelpad=6)
    a.plot(x, y, color=teal, lw=1.8, solid_capstyle="round")
    a.plot([changes[1],changes[-1]], [84.9229309997651,y[-1]], "o",
           ms=4.2, mec="white", mew=.65, color=teal)
    a.text(changes[1]+.07, 86.35, r"$B_1$", fontsize=10)
    a.text(changes[-1]-.04, 85.3, r"$B_*$", ha="right", fontsize=10)
    a.text(3.69, 61.6, "58.5533", color=teal, ha="right")
    b.set_ylim(-2.5, 46)
    b.set_yticks([0,20,42])
    b.set_ylabel("Tight pairs", labelpad=6)
    b.step(changes+[chart(1)], counts+[0], where="post", color=red, lw=1.45)
    b.set_xticks([chart(v) for v in ticks],
                 ["0", r"$10^{-4}$", r"$10^{-3}$", r"$10^{-2}$", r"$10^{-1}$", "1"])
    b.set_xlabel(r"Cosine budget  $B=(\mathrm{cap}-c)/(\alpha t)$", labelpad=2)
    b.text(changes[1]+.06, 30, "42 to 40", color=red)
    fig.savefig(HERE/"budget.pdf",bbox_inches="tight",pad_inches=.035,
                metadata={"CreationDate":None,"ModDate":None})
    plt.close(fig)


if __name__ == "__main__":
    draw()
