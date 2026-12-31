"""Draw the assignments and the two arcs in the unequal-radius manuscript.

The secant deviations in the second diagram are too small for double
precision. Reconstruct the points from the original equations in Arb.
These figures are illustrations; no output of this file is a proof input.
"""
import csv
from pathlib import Path
import sys

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"certificate"))
from algebra_check import run
from radii import System, F, G, CAP, OPEN, arb, ctx, sine, radius, clear
from geometry import E

teal,ink,red,grey = "#026b73","#192e3d","#b74022","#82919a"
mpl.rcParams.update({"font.family":"DejaVu Sans","font.size":8,"pdf.fonttype":42,
    "text.color":ink,"axes.labelcolor":ink,"axes.linewidth":.6,"mathtext.fontset":"stix"})


def save(fig,name):
    fig.savefig(HERE/(name+".pdf"),bbox_inches="tight",pad_inches=.036,
                metadata={"CreationDate":None,"ModDate":None})
    plt.close(fig)


def slots():
    with (HERE.parent/"tables/prices.csv").open(encoding="ascii") as f:
        rows = list(csv.DictReader(f))
    order = [int(r["slot"]) for r in rows]
    points=np.array([
        [-1.02,1.35],[.38,.00],[-1.02,.04],[-2.12,-.45],[.43,1.57],
        [-3.28,2.29],[-.03,.78],[1.35,2.83],[-2.9,-2.42],[2.73,-2.69],
        [-.65,-.72],[2.19,.96],[-2.02,.79],[-.79,-1.78],[1.33,.68],
        [1.14,-.26],[3.83,.35],[.87,-1.25],[-3.89,.01],[-2.09,-1.35],
        [2.4,-.69],[1.87,-1.55],[-3.77,2.98]])
    fig=plt.figure(figsize=(6.5,3.32))
    a=fig.add_axes([0,.09,.602,.85])
    b=fig.add_axes([.69,.08,.296,.89])
    a.set_aspect("equal")
    a.axis("off")
    for e in E:
        a.plot(*points[list(e)].T,color=red if e in (F,G) else "#667780",
               lw=1.7 if e in (F,G) else .8,ls=(0,(2.2,1.5)) if e in (F,G) else "-")
    for i,x in enumerate(points):
        large=i in order[:10]
        a.add_patch(Circle(x,.245,fc=teal if large else "white",ec=teal if large else ink,
                           lw=.95,zorder=3))
        a.text(*x,str(i),ha="center",va="center",color="white" if large else ink,
               fontsize=7.3,zorder=4)
    a.text(-3.36,2.98,"free",va="center",color=teal,fontsize=8)
    a.set(xlim=(-4.24,4.19),ylim=(-3.02,3.36))
    b.axhspan(-.5,9.5,facecolor="#ebf5f4")
    b.axhline(9.5,color="#8aafaf",lw=.6)
    for j,r in enumerate(rows):
        left,right=[float(r[t]) for t in ("omit_2_10","omit_0_4")]
        b.plot([0,max(left,right)],[j,j],color=grey,lw=.55)
        b.plot(left,j,"o",ms=3.6,mec=red,mfc="white",mew=.8)
        b.plot(right,j,"o",ms=2.3,mec="none",mfc=teal)
    b.set(ylim=(22.6,-.5),xlim=(-.003,.092))
    b.set_yticks(list(range(23)),[str(i) for i in order],fontsize=7)
    b.set_xticks([0,.04,.08],["0","0.04","0.08"],fontsize=7.5)
    for s in ("top","right","left"):
        b.spines[s].set_visible(False)
    b.spines["bottom"].set_color(grey)
    b.tick_params(axis="y",length=0,pad=3)
    b.tick_params(axis="x",length=2,pad=3)
    b.text(.046,.7,r"$P^f$",color=red,fontsize=10)
    b.text(.068,.7,r"$P^g$",color=teal,fontsize=10)
    b.plot(.042,.7,"o",ms=3.6,mec=red,mfc="white",mew=.8)
    b.plot(.064,.7,"o",ms=2.5,mec="none",mfc=teal)
    save(fig,"slots")


def arcs():
    ctx.prec=480
    c,X=run()
    t=CAP-c
    l=((1-CAP)/2)
    l=arb(l).sqrt()
    M=System(X,[F],"pivot")
    _,turn = M.solve(lambda Z,u,edges:[Z[i].dot(Z[j])-CAP+
                                        (u if 15 in (i,j) else 0) for i,j in edges])
    pieces=[]
    for kind in ("room","sum"):
        A=System(X,OPEN if kind=="room" else [F],kind)
        path=[]
        for n in range(41):
            # A point parameter for drawing, not a claim of exact equality at the kink.
            x=turn.mid()*n/40
            def residual(Z,u,edges):
                return [Z[i].dot(Z[j])-c-t+(x if 15 in (i,j) else 0)
                        +(u if 19 in (i,j) else 0) for i,j in edges]
            Z,u=A.solve(residual)
            h,*_=clear(Z)
            R=radius((1-h)/(2*l))
            total=R**3+radius(l+x/(2*l))**3+radius(l+u/(2*l))**3+20*radius(l)**3
            path.append((R**3,total))
        pieces.append(path)
    assert all(abs(x-y)<arb("1e-35") for x,y in zip(pieces[0][-1],pieces[1][-1]))
    return pieces


def frontier():
    pieces = arcs()
    fig,(a,b)=plt.subplots(1,2,figsize=(6.26,2.35),gridspec_kw={"width_ratios":[1.36,1]})
    fig.subplots_adjust(left=.10,right=.987,bottom=.23,top=.9,wspace=.43)
    x0,y0=pieces[1][0][0],pieces[0][0][1]
    for ax in (a,b):
        for s in ("top","right"):
            ax.spines[s].set_visible(False)
        for s in ("bottom","left"):
            ax.spines[s].set_color(grey)
        ax.grid(axis="y",lw=.55,color="#dce3e6")
        ax.tick_params(colors=ink,pad=3,length=2.8,width=.6)
    for j,(pts,color) in enumerate(zip(pieces,(red,teal))):
        x=[float((s-x0)*10**9) for s,t in pts]
        y=[float((t-y0)*10**9) for s,t in pts]
        a.plot(x,y,lw=1.7,color=color)
        for k in [0,-1]:
            a.plot(x[k],y[k],"o",color=ink,mec="white",mew=.6,ms=4.4)
        left,right=sorted([pts[0],pts[-1]],key=lambda q:float(q[0]))
        lam=[(s-left[0])/(right[0]-left[0]) for s,t in pts]
        gaps=[float(10**15*(left[1]+q*(right[1]-left[1])-pt[1]))
              for q,pt in zip(lam,pts)]
        assert all(v>0 for v in gaps[1:-1])
        if not j:
            gaps=[100*u for u in gaps]
        b.plot(list(map(float,lam)),gaps,lw=1.6,color=color)
        b.text(.5,max(gaps)+(-.065 if j==1 else .072)*max(gaps),("100 × I","II")[j],
               color=color,ha="center",va="top" if j else "bottom",fontweight="bold")
    a.set(xlabel=r"$10^{9}(R^3-R_{\rm V}^3)$",ylabel=r"$10^{9}(T_3-T_{3,{\rm U}})$")
    a.text(.48,y[0]-.29,"V",va="top",color=ink)
    a.text(x[-1]-1.5,y[-1]-.25,"C",ha="right",va="top",color=ink)
    a.text(34.,.06,"U",ha="right",color=ink)
    a.text(15.8,4.66,"II",ha="center",color=teal,fontweight="bold")
    a.text(31.1,2.46,"I",ha="center",color=red,fontweight="bold")
    a.set(xlim=(-.95,36.3),ylim=(-.26,6.62))
    b.set(xlabel="Fraction along each interval",ylabel=r"$10^{15}$ × secant gap")
    b.set_xticks([0,.5,1],["0","0.5","1"])
    b.set_xlim(-.015,1.015)
    b.set_ylim(bottom=-.04)
    save(fig,"frontier")


if __name__=="__main__":
    slots()
    frontier()
