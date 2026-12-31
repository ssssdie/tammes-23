"""Reproduce the vector figures from the tables exported by verify.py.

Run from any directory with Python, NumPy and Matplotlib.
"""
from pathlib import Path
import csv
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Polygon

HERE = Path(__file__).resolve().parent
TABLES = HERE.parent / "tables"
mpl.rcParams.update({"pdf.fonttype": 42, "font.family":"DejaVu Sans", "font.size": 9,
                     "axes.linewidth":0.65, "text.color":"#172c3a", "mathtext.fontset":"stix"})
ink, blue, red, grey = "#192e3d", "#086b78", "#b74022", "#80939c"
pale, light = "#dfefef", "#edf2f4"

def save(fig, name):
    fig.savefig(HERE/(name+".pdf"), bbox_inches="tight", pad_inches=0.035,
                metadata={"CreationDate":None, "ModDate":None})
    if name == "chamber":
        # The same plot as Figure 2, for the two repository landing pages.
        fig.savefig(HERE/"chamber.png", dpi=240, facecolor="white",
                    bbox_inches="tight", pad_inches=.10)
    plt.close(fig)

def graph():
    fig, ax = plt.subplots(figsize=(5.75, 3.68))
    fig.subplots_adjust(0,0,1,1)
    ax.set_aspect("equal"); ax.axis("off")
    xy = np.array([
        [-1.02,1.35], [.38,.00], [-1.02,.04], [-2.12,-.45], [.43,1.57],
        [-3.28,2.29], [-.03,.78], [.87,2.83], [-2.9,-2.42], [2.73,-2.69],
        [-.65,-.72], [2.19,.96], [-2.02,.79], [-.79,-1.78], [1.33,.68],
        [1.14,-.26], [3.83,.35], [-.07,-1.25], [-3.89,.01], [-2.03,-1.35],
        [2.41,-.64], [1.22,-1.55]])
    fan=set()
    for hub,rim in [(0,[6,4,7,5,12]), (2,[6,1,10,3,12])]:
        for u,v in zip(rim,rim[1:]):
            ax.add_patch(Polygon(xy[[hub,u,v]],fc=pale,ec="none"))
            fan.update(tuple(sorted(e)) for e in [(u,v),(hub,u),(hub,v)])
    with (TABLES/"stress.csv").open() as f:
        E=[(int(row["i"]),int(row["j"])) for row in csv.DictReader(f)]
    for e in E:
        a,b=xy[list(e)]
        ax.plot(*np.array([a,b]).T,color=blue if e in fan else ink,
                lw=1.9 if e in fan else 1.05,solid_capstyle="round",zorder=2)
    a,b=xy[[8,19]]
    ax.plot(*np.array([a,b]).T,color="white",lw=3.1,zorder=2)
    ax.plot(*np.array([a,b]).T,color=red,ls=(0,(3,1.4)),lw=1.8,zorder=2)
    for i,p in enumerate(xy):
        feature=any(i in e for e in fan)
        color=blue if feature else ink
        fill=i in (0,2)
        ax.add_patch(Circle(p,.204,fc=color if fill else "white",ec=color,lw=1.1,zorder=3))
        ax.text(*p,str(i),ha="center",va="center",size=8.8,color="white" if fill else color,
                fontweight="bold" if fill else "normal",zorder=4)
    ax.set(xlim=(-4.22,4.17),ylim=(-2.93,3.1))
    save(fig,"contacts")

def chamber():
    X=np.loadtxt(TABLES/"points.csv",delimiter=",",skiprows=1)[:,1:]
    a,b,d=np.loadtxt(TABLES/"corners.csv",delimiter=",",skiprows=1)[:,2:]
    c=X[0]@X[6]
    p=X[22];u=b-a;u-=p*(p@u);u/=np.linalg.norm(u)
    v=np.cross(p,u)
    if d@v<0: v=-v
    frame=np.array([u,v,p]).T
    fig=plt.figure(figsize=(6.18,2.54))
    ax=fig.add_axes([.0,.025,.382,.95])
    ax.axis("off"); ax.set_aspect("equal");ax.set(xlim=(-1.05,1.05),ylim=(-1.05,1.05))
    ax.add_patch(Circle((0,0),1,fc="#f7f9fa",ec=grey,lw=.85))
    with (TABLES/"stress.csv").open() as f:
        E=[(int(row["i"]),int(row["j"])) for row in csv.DictReader(f)]
    # Front surface only. The six boundary contacts are marked in dark ink.
    outer = [5,7,16,9,8,18,5]
    face={tuple(sorted(e)) for e in zip(outer,outer[1:])}
    for i,j in E:
        t=np.linspace(0,1,256)[:,None]
        y=((1-t)*X[i]+t*X[j])@frame
        y=y/np.linalg.norm(y,axis=1)[:,None]
        y[y[:,2]<0]=np.nan
        ax.plot(*y[:,:2].T,c=ink if (i,j) in face else "#b3c2c8",
                lw=1.05 if (i,j) in face else .7)
    for i,point in enumerate(X[:22]@frame):
        x,y,z=point
        if z<0: continue
        if i in outer:
            accent=i in [5,9,16]
            ax.add_patch(Circle((x,y),.094,fc=blue if accent else "white",
                                ec=blue if accent else ink,lw=.95,zorder=4))
            ax.text(x,y,str(i),size=8.3,ha="center",va="center",zorder=5,
                    color="white" if accent else ink)
        else:
            ax.plot(x,y,'.',ms=3.4,c=grey,zorder=3)
    ax.add_patch(Circle((0,0),np.sqrt(1-(p@X[5])**2),ec=blue,fc="none",ls=(0,(2,2)),
                        lw=.8,zorder=3))
    ax.scatter(0,0,c=red,s=23,zorder=6)
    ax.text(.055,.05,"22",color=red,size=9,ha="left",weight="bold")
    # Local orthographic coordinates in arcseconds. The apparent straight
    # sides are sampled on the corresponding small circles, not chords.
    ax=fig.add_axes([.418,.02,.578,.96])
    ax.set_aspect("equal");ax.axis("off")
    scale=180*3600/np.pi
    def proj(y):
        return (y@frame)[...,:2]*scale
    def arc(a,b,i):
        center=c*X[i];r=np.sqrt(1-c*c)
        j=(a-center)/r;k=np.cross(X[i],j)
        phi=np.arctan2((b-center)@k,(b-center)@j)
        t=np.linspace(0,phi,100)[:,None]
        return proj(center+r*(np.cos(t)*j+np.sin(t)*k))
    arcs=[arc(a,b,5),arc(b,d,16),arc(d,a,9)]
    ax.add_patch(Polygon(np.vstack(arcs),fc=pale,ec=blue,lw=1.35,joinstyle="round"))
    for q,label,offset,ha in [(a,"5, 9",(-.2,-3.45),"center"),
                               (b,"5, 16",(.4,-3.45),"center"),
                               (d,"9, 16",(-.2,3.45),"center")]:
        Q=proj(q)
        ax.scatter(*Q,color=blue,s=14,zorder=6)
        ax.text(*(Q+offset),f"({label})",ha=ha,va="center",size=8.3)
    ax.add_patch(Circle((0,0),np.sin(np.arccos(p@X[5])-np.arccos(c))*scale,
                        ec=red,lw=.8,fc="none",ls=(0,(2,2))))
    ax.scatter(0,0,s=22,c=red,zorder=6)
    ax.text(-1.6,-.05,r"$p$",ha="right",va="center",size=12,color=red)
    ax.plot([-44,-34],[10,10],lw=1.1,c=ink)
    for x in [-44,-34]:ax.plot([x,x],[9.45,10.55],lw=.85,c=ink)
    ax.text(-39,11.45,"10″",ha="center",va="bottom",size=8)
    ax.set(xlim=(-50,19),ylim=(-18.4,18.4))
    save(fig,"chamber")

def cover():
    X=np.loadtxt(TABLES/"points.csv",delimiter=",",skiprows=1)[:,1:]
    with (HERE.parent/"certificate/data/cover.txt").open() as f:
        _=next(f)
        n,count=map(int,next(f).split())
        V=np.array([list(map(int,next(f).split())) for _ in range(n)])/2**28
        poly=[list(map(int,next(f).split()))[1:] for _ in range(count)]
    a,b=X[0],X[4]
    c=a@b; sigma=np.sqrt(1-c*c)
    upper=.7228469849
    d=upper/np.sqrt(1-upper*upper)
    R=np.sqrt((1+upper)/(1-upper))
    e1=(b-c*a)/sigma
    e2=np.cross(a,e1)
    pts=np.delete(np.arange(23),[0,4])
    xy=X[pts]@np.array([e1,e2]).T/(1-X[pts]@a)[:,None]
    t0=np.arccos(d/R)
    def arc(t1,t2,r=R):
        t=np.linspace(t1,t2,401)
        return np.stack([r*np.cos(t),r*np.sin(t)],axis=1)
    side=arc(t0,2*np.pi-t0)
    y=side[0,1]
    fig,axs=plt.subplots(1,2,figsize=(6.08,2.98))
    fig.subplots_adjust(0,0,1,1,wspace=.12)
    for ax in axs:
        ax.set_aspect("equal"); ax.axis("off")
        ax.set(xlim=(-3.24,1.97),ylim=(-2.98,2.98))
    a,b=axs
    a.add_patch(Polygon(side,fc="#edf5f4",ec=grey,lw=.9))
    a.plot([-R,R*.7],[0,0],ls=(0,(3,3)),lw=.68,color=grey)
    a.plot([0,0],[-R,R],ls=(0,(3,3)),lw=.68,color=grey)
    a.scatter(0,0,s=8,color=ink,zorder=4)
    a.text(-.13,-.13,"0",ha="right",va="top",size=8.7)
    a.text(-1.20,.24,r"$\Omega$",ha="center",va="center",size=17,color=blue)
    a.plot(*arc(t0,2*np.pi/3).T,color=blue,lw=2.7,solid_capstyle="round")
    a.plot(*arc(-t0,-np.arccos(-.85)).T,color=blue,lw=2.7,solid_capstyle="round")
    a.plot([d,d],[-y,y],lw=2.25,color=red,solid_capstyle="round")
    for k,t in [(1,2*np.pi/3),(-1,-np.arccos(-.85))]:
        pt=R*np.array([np.cos(t),np.sin(t)])
        a.scatter(*pt,s=13,color=blue,zorder=4)
        a.text(*((1+.16)*pt),r"$-R/2$" if k==1 else r"$-17R/20$",
               va="center",ha="right",color=blue,size=10.5)
    a.text(.22,2.70,r"$\Gamma_+$",ha="center",va="bottom",color=blue,size=11.5)
    a.text(-.36,-2.66,r"$\Gamma_-$",ha="center",va="top",color=blue,size=11.5)
    a.text(d+.23,.4,r"$W_0$",ha="left",va="center",color=red,size=11.5)
    a.text(d+.1,-.15,r"$s_1=d$",ha="left",va="top",color=red,size=10.5)
    line=arc(t0,2*np.pi-t0)
    for cell in poly:
        b.add_patch(Polygon(V[cell],fc="#f3f6f7",ec="#7a8e98",lw=.63,joinstyle="round"))
    b.plot(*np.vstack([line,line[0]]).T,color=blue,lw=1.1,zorder=3)
    for i,p in zip(pts,xy):
        b.scatter(*p,s=24 if i==22 else 15,color=red if i==22 else ink,zorder=5)
        if i==22:
            b.text(*(p+[-.14,.08]),"22",color=red,ha="right",va="bottom",size=9,weight="bold")
    save(fig,"cover")

def trimming():
    # Illustrate the trimming lemma and its outward rounding, not search data.
    fig,axs=plt.subplots(1,2,figsize=(6.05,2.10))
    fig.subplots_adjust(0,0,1,1,wspace=.17)
    for ax in axs:
        ax.set_aspect("equal"); ax.axis("off")
    a,b=axs
    V=np.array([[-1.7,-.1],[-1.19,-1.12],[.34,-1.19],[1.63,-.58],
                [1.74,.68],[.68,1.23],[-.61,1.15],[-1.56,.84]])
    values=np.array([-.95,.59,.45,-.83,.88,-.7,-1.21,-.55])
    a.add_patch(Polygon(V,fc="#fae9e3",ec=ink,lw=.8))
    keep=[]; zeros=[]
    for i,f in enumerate(values):
        j=(i+1)%len(values)
        if f<=0: keep.append(V[i])
        if (f>0)!=(values[j]>0):
            p=(f*V[j]-values[j]*V[i])/(f-values[j])
            keep.append(p); zeros.append(p)
    a.add_patch(Polygon(np.asarray(keep),fc=pale,ec=blue,lw=1.2,zorder=2))
    for x,v in zip(V,values):
        k=red if v>0 else blue
        a.scatter(*x,s=14,c=k,zorder=3)
        a.text(*(x*1.14),r"$+$" if v>0 else r"$-$",ha="center",va="center",size=12,color=k)
    a.scatter(*np.array(zeros).T,s=12,facecolor="white",edgecolor=ink,lw=.9,zorder=4)
    a.text(-.10,.05,r"$V_{\rm kept}$",color=blue,size=12,ha="center",va="center")
    a.set(xlim=(-2.16,2.16),ylim=(-1.56,1.56))
    for j in range(8): b.plot([j,j],[0,4],color="#d6e1e5",lw=.58)
    for j in range(5): b.plot([0,7],[j,j],color="#d6e1e5",lw=.58)
    b.add_patch(Polygon([[0,0],[4,2],[4,3]],fc=pale,ec=blue,lw=1.05,zorder=2))
    b.plot([0,7],[0,4],color=ink,lw=1.0,zorder=3)
    b.scatter(0,0,s=17,c=blue,zorder=4)
    b.scatter(7,4,s=17,c=red,zorder=4)
    b.text(-.1,-.12,r"$a$",size=12,color=blue,ha="right",va="top")
    b.text(7.1,4.04,r"$b$",size=12,color=red,ha="left",va="bottom")
    b.scatter([4,4],[2,3],c=blue,s=16,zorder=5)
    b.scatter(3.25,3.25*4/7,s=18,facecolor="white",edgecolor=ink,lw=1,zorder=6)
    b.annotate("zero",xy=(3.25,3.25*4/7+.13),xytext=(1.75,3.1),size=8.5,
               ha="center",arrowprops=dict(arrowstyle="-",color=ink,lw=.65))
    b.text(4.33,1.70,r"$(4,2)$",color=blue,size=10.5,ha="left",va="top")
    b.text(4.10,3.15,r"$(4,3)$",color=blue,size=10.5,ha="left",va="bottom")
    b.set(xlim=(-.67,7.72),ylim=(-.72,4.82))
    save(fig,"trimming")

def join_cycles():
    """Minimal elements of the final order; no diagonals within either cycle."""
    fig,ax=plt.subplots(figsize=(6.12,1.82))
    fig.subplots_adjust(0,0,1,1)
    ax.axis("off"); ax.set_aspect("equal")
    ax.set(xlim=(-3.06,3.06),ylim=(-.91,.91))
    def cycle(cx,r,labels,align,selected):
        n=len(labels)
        theta=np.pi/2-np.arange(n)*2*np.pi/n
        V=np.stack([cx+r*np.cos(theta),r*np.sin(theta)],axis=1)
        for j in range(n):
            a,b=V[j],V[(j+1)%n]
            ax.plot(*np.stack((a,b)).T,c=red if j==selected else blue,
                    lw=2.6 if j==selected else 1.3,solid_capstyle="round")
        for j,(v,label,(dx,dy,ha,va)) in enumerate(zip(V,labels,align)):
            active=j in (selected,(selected+1)%n)
            ax.scatter(*v,s=29,c=red if active else blue,zorder=4,
                       edgecolor="white",lw=.55)
            ax.text(*(v+[dx,dy]),"$"+label+"$",ha=ha,va=va,
                    size=13,color=ink)
    top=(0,.073,"center","bottom")
    bottom=(0,-.073,"center","top")
    left=(-.093,0,"right","center")
    right=(.093,0,"left","center")
    cycle(-1.59,.606,["e_{4,11}","e_{8,13}","u+e_{4,7}","E_{19}"],
          [top,right,bottom,left],0)
    ax.text(-.10,.006,r"$\ast$",ha="center",va="center",size=21,color=ink)
    cycle(1.39,.635,["u+e_{1,2}","u+e_{2,3}","u+e_{2,6}","u+e_{2,10}","E_{12}"],
          [top,right,(.045,-.082,"left","top"),(-.045,-.082,"right","top"),left],1)
    save(fig,"join")

if __name__=="__main__":
    graph()
    chamber()
    cover()
    trimming()
    join_cycles()
