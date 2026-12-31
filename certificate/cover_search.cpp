// Exhaustive stereographic search for 23 points on S^2.
// Build: c++ -std=c++20 -O3 cover_search.cpp -o cover_search
// Usage: ./cover_search data/cover.txt [residue modulus [proof-file]]
// First use verify.py to certify the geometric input. The optional worker
// visits roots with zero-based serial number equal to residue mod modulus.
// Only the complete set of residue classes constitutes a proof.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cmath>
#include <compare>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>

namespace {
using std::max;
using std::min;
using I=std::int64_t;
using Wide=__int128_t;
constexpr I M=I(1)<<28, M2=M*M, S=I(1)<<46;
constexpr int N=21, D=2*N, Cells=28, MaxRows=4*N+N*(N-1)/2;
constexpr int Cap=18, MaxDepth=400, Templates=92;
constexpr int Total=1184040;  // binomial(28,21)
I K, R2, Wall, Upper, Lower;  // downward-rounded constants
struct Point {
    I x,y;
    auto operator<=>(const Point&) const = default;
};
[[noreturn]] void fail(const char *why) {
    std::cerr<<"INCOMPLETE: "<<why<<"\n"; std::exit(1);
}
// The optional proof stream contains no coordinates of contracted domains.
// A separate, integer-only checker reconstructs those from the original mesh.
std::ofstream trace;
void emit(I value,int bytes=1) {
    for (int k=0;k<bytes;k++) trace.put(char((value>>(8*k))&255));
}
I sq(I x) { return x*x; }
I norm(Point p) { return sq(p.x)+sq(p.y); }
I dist2(Point a,Point b) { return sq(a.x-b.x)+sq(a.y-b.y); }
I orient(Point a,Point b,Point c) {
    return (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);
}
struct Box {
    I x,u,y,v;
    I width()const {return max(u-x,v-y);}
    I diam2()const {return sq(u-x)+sq(v-y);}
    Point corner(int j)const {return {(j&1)?u:x,(j&2)?v:y};}
    I high()const {return M2+max(sq(x),sq(u))+max(sq(y),sq(v));}
    I far(Point p)const {
        return max(sq(x-p.x),sq(u-p.x))+max(sq(y-p.y),sq(v-p.y));
    }
};
// Scores use 1/M^2 as unit. Signed right shift rounds down in C++20.
I wall_score(Point a) { return I(((Wide(a.x)*S-Wide(Wall+1)*M)*M)>>46); }
I contact_wall(Point a) { return I(((Wide(Wall)*M-Wide(a.x)*S)*M)>>46); }
I tangent(Point a,Point v) { return 2*(a.x*v.x+a.y*v.y)-norm(v)-(R2+1); }
I contact_disk(Point a,Box b) {
    return R2-(b.x+b.u)*a.x+b.x*b.u-(b.y+b.v)*a.y+b.y*b.v;
}
I first(I len) { return I((Wide(K)*len)>>46); }
I product(I a,I b) { return I((Wide(a)*b)>>56); }
// Convexity correction for a vertex outside the exact disk, rounded UP.
I penalty(I left,I d2) {
    if (left<M2) return 0;
    return I((Wide(left+1-M2)*d2+4*M2-1)>>58);
}
bool skip_pair(Box a,Box b) {
    I dx=max(I(0),max(a.x-b.u,b.x-a.u)),dy=max(I(0),max(a.y-b.v,b.y-a.v));
    return sq(dx)+sq(dy)>product(first(a.high()),b.high())+20;
}

// Intersect an edge with the zero of its interpolated lower bounds.
// Walk from the good endpoint a toward b. On the longer axis round
// the crossing toward b, then straddle the other coordinate. The
// crossing belongs to the convex hull of a and the two returned points.
void crossing(Point a,Point b,I lo,I hi,Point *out,int axis) {
    bool swap=axis<0 ? std::abs(b.y-a.y)>std::abs(b.x-a.x) : axis==1;
    if (swap) { std::swap(a.x,a.y); std::swap(b.x,b.y); }
    I w=std::abs(b.x-a.x);
    if (!w || lo>0 || hi<=0) fail("invalid crossing");
    I step=w-I(Wide(w)*hi/(hi-lo));
    I x=a.x+(a.x<b.x ? step : -step);
    I y=(b.y-a.y)*step;
    I j=a.y+y/w;
    I l=j+(y%w>0)-(y%w<0);
    out[0]=swap?Point{j,x}:Point{x,j};
    out[1]=swap?Point{l,x}:Point{x,l};
}

// Andrew's monotone chain, including the one-point and segment cases.
int hull(Point *p,int n,Point *out) {
    std::sort(p,p+n);
    n=int(std::unique(p,p+n)-p);
    if (n<3) { std::copy(p,p+n,out);return n; }
    int z=0;
    for (int i=0;i<n;i++) {
        while (z>=2 && orient(out[z-2],out[z-1],p[i])<=0) --z;
        out[z++]=p[i];
    }
    int lower=z;
    for (int i=n-2;i>=0;i--) {
        while (z>lower && orient(out[z-2],out[z-1],p[i])<=0) --z;
        out[z++]=p[i];
    }
    return z-1;
}

struct Poly {
    int n; Point v[Cap]; I len[Cap]; Box box; I high;
    void update() {
        if (n<1 || n>Cap) fail("bad vertex count");
        high=0;box={v[0].x,v[0].x,v[0].y,v[0].y};
        for (int i=0;i<n;i++) {
            Point p=v[i]; high=max(high,len[i]=M2+norm(p));
            box.x=min(box.x,p.x); box.u=max(box.u,p.x);
            box.y=min(box.y,p.y); box.v=max(box.v,p.y);
        }
    }
    // Discard each consecutive run of positive vertices. By concavity,
    // the removed polygon has strictly positive score off the new chord.
    // If the hull is too large we may always retain the original polygon.
    int trim(const I *f,int axis=-1) {
        int good=0;
        for (int i=0;i<n;i++) good+=f[i]<=0;
        if (!good) return -1;
        if (good==n) return 0;
        Point pts[3*Cap],out[6*Cap]; int z=0;
        for (int i=0,j=n-1;i<n;j=i++) {
            if (f[i]<=0) pts[z++]=v[i];
            if ((f[i]>0)!=(f[j]>0)) {
                int a=f[i]>0?j:i,b=f[i]>0?i:j;
                crossing(v[a],v[b],f[a],f[b],pts+z,axis); z+=2;
            }
        }
        int count=hull(pts,z,out);
        if (count>Cap) {
            if (axis>=0) fail("split capacity");
            return 0;
        }
        Box old=box; n=count; std::copy(out,out+n,v); update();
        I gain=max(max(box.x-old.x,old.u-box.u),max(box.y-old.y,old.v-box.v));
        return 100*gain>old.width();
    }
    void split(bool axis,I mid,I sign) {
        // The axis cut at an integral coordinate adds at most four points.
        if (n>Cap-4) {
            n=4; v[0]=box.corner(0); v[1]=box.corner(1);
            v[2]=box.corner(3); v[3]=box.corner(2); update();
        }
        I f[Cap];
        for (int i=0;i<n;i++) f[i]=sign*((axis?v[i].y:v[i].x)-mid);
        if (trim(f,int(axis))<0) fail("empty half");
        if (sign>0 ? (axis?box.v:box.u)>mid : (axis?box.y:box.x)<mid)
            fail("split not effective");
    }
};
using State=std::array<Poly,N>;
State levels[MaxDepth+1]; Poly cells[Cells];
I visited=0,placed=0,cuts=0,nearby=0,entered=0;
int greatest=0;

// Three necessary incidences: one contact on each of two arcs of the
// outer circle and one on the straight boundary. A polygon is a possible
// carrier until ruled out by a necessary condition. The straight-boundary
// contact may coincide with either circular one.
struct Marks {
    unsigned upper=0,lower=0,wall=0;
    unsigned ring()const {
        return (std::has_single_bit(upper)?upper:0u) |
               (std::has_single_bit(lower)?lower:0u);
    }
    unsigned flat()const {return std::has_single_bit(wall)?wall:0u;}
    bool find(const State &s) {
        upper=lower=wall=0;
        for (int i=0;i<N;i++) {
            const Poly &p=s[i];Box b=p.box;
            if (b.u>=(Wall>>18)) wall|=1u<<i;
            if (p.high<M2+R2) continue;
            if (b.v>=0 && b.u>=-Upper-1) upper|=1u<<i;
            if (b.y<=0 && b.u>=-Lower-1) lower|=1u<<i;
        }
        return upper && lower && wall;
    }
};

template<class F> int trim(Poly &a,F score) {
    I f[Cap];for (int i=0;i<a.n;i++) f[i]=score(a.v[i]);
    return a.trim(f);
}
int caps(Poly &a,bool ring,bool flat) {
    int changed=0;
    if (a.box.u>(Wall>>18)) {
        int r=trim(a,wall_score);if (r<0) return -1;
        changed|=r;
    }
    if (a.high>M2+R2+1) {
        int j=0;for (int i=1;i<a.n;i++) if (a.len[i]>a.len[j]) j=i;
        Point z=a.v[j];
        int r=trim(a,[&](Point p){return tangent(p,z);}); if (r<0) return -1;
        changed|=r;
    }
    if (flat) {
        int r=trim(a,contact_wall); if (r<0) return -1;
        changed|=r;
    }
    if (ring) {
        Box b=a.box;
        int r=trim(a,[&](Point p){return contact_disk(p,b);}); if (r<0) return -1;
        changed|=r;
    }
    return changed;
}

int couple(Poly &a,Poly &b) {
    if (skip_pair(a.box,b.box)) return 0;
    I f[Cap],g[Cap];
    std::fill(g,g+b.n,INT64_MAX);
    I d=a.box.diam2(),e=b.box.diam2();
    for (int i=0;i<a.n;i++) {
        I r=first(a.len[i]),best=INT64_MAX;
        for (int j=0;j<b.n;j++) {
            I z=product(r,b.len[j])-dist2(a.v[i],b.v[j]);
            best=min(best,z); g[j]=min(g[j],z);
        }
        f[i]=best-penalty(r,e);
    }
    if (b.high>M2+R2)
        for (int j=0;j<b.n;j++) g[j]-=penalty(first(b.len[j]),d);
    int x=a.trim(f); if (x<0) return -1;
    int y=b.trim(g); return y<0?-1:x+2*y;
}

// Skipping a constraint or stopping propagation early only weakens it.
bool propagate(State &s,unsigned active,Marks &marks) {
    if (!marks.find(s)) return false;
    for (int round=0;round<12 && active;round++) {
        unsigned next=0,ring=marks.ring(),flat=marks.flat();
        if (!round) active|=ring|flat;
        while (active) {
            int i=std::countr_zero(active); active&=active-1;
            int r=caps(s[i],(ring>>i)&1,(flat>>i)&1);
            if (r<0) return false;
            if (r) next|=1u<<i;
            for (int j=0;j<N;j++) if (i!=j && !(active>>j&1)) {
                int z=couple(s[i],s[j]); if (z<0) return false;
                if (z&1) next|=1u<<i;
                if (z&2) next|=1u<<j;
            }
        }
        if (!marks.find(s)) return false;
        active=next|(marks.ring()&~ring)|(marks.flat()&~flat);
    }
    return true;
}

// Necessary affine inequalities on the normalized unit cube. For any
// proposed slopes, the intercept is checked at each corner. The corrected
// scores imply a valid inequality on the feasible part of the box.
struct Row {
    int ix[4],size,tag;
    I a[4],b;
    void make(int i,int j,const I *score) {
        size=j<0?2:4;
        ix[0]=2*i; ix[1]=2*i+1; ix[2]=2*j; ix[3]=2*j+1;
        int n=1<<size;
        I f[16];
        for (int t=0;t<n;t++) f[t]=score[t]>>12;
        for (int k=0;k<size;k++) {
            I v=0;
            for (int t=0;t<n;t++) v+=(t>>k&1) ? f[t] : -f[t];
            a[k]=v/(n/2);
        }
        b=-f[0];
        for (int t=1;t<n;t++) {
            I v=-f[t];
            for (int k=0;k<size;k++) if (t>>k&1) v+=a[k];
            b=max(b,v);
        }
    }
};

// A floating-point simplex suggests nonnegative integer weights. Its only
// trusted output is a strict Farkas inequality checked against the integer
// rows. Degeneracy, iteration limits or inaccurate suggestions are harmless.
struct Relaxation {
    Row rows[MaxRows]; int count;
    double tab[MaxRows+D+1][D+2],scale[MaxRows];
    int col[D+1],basic[MaxRows+D];
    void add(int i,int j,const I *f,int kind=0) {
        if (*std::max_element(f,f+(j<0?4:16))<=0) return;
        Row &r=rows[count]; r.make(i,j,f);
        r.tag=25*i+(j<0?N+kind:j);
        I mag=std::abs(r.b);
        for (int k=0;k<r.size;k++) mag=max(mag,std::abs(r.a[k]));
        if (mag==0) return;
        double *p=tab[count]; std::fill(p,p+D,0.);
        double g=scale[count]=1.0/double(mag);
        for (int k=0;k<r.size;k++) p[r.ix[k]]=g*double(r.a[k]);
        p[D]=1; p[D+1]=1+g*double(r.b); count++;
    }
    bool contradiction(const double *cost)const {
        double weights[D+1]={},peak=0;
        for (int k=0;k<=D;k++) {
            int j=col[k]-D-1;
            if (0<=j && j<count && cost[k]>0) {
                weights[k]=cost[k]*scale[j]; peak=max(peak,weights[k]);
            }
        }
        if (!std::isfinite(peak) || peak<=0) return false;
        Wide a[D]={},b=0;
        for (int k=0;k<=D;k++) if (weights[k]>0) {
            double u=weights[k]/peak;
            if (!(0<=u && u<=1)) return false;
            I w=I(u*double(I(1)<<40));
            const Row &r=rows[col[k]-D-1];
            b+=Wide(w)*r.b;
            for (int j=0;j<r.size;j++) a[r.ix[j]]+=Wide(w)*r.a[j];
        }
        // min_{0 <= x <= 1} a.x = sum of the negative coefficients.
        Wide lower=0;
        for (Wide z:a) if (z<0) lower+=z;
        if (lower<=b) return false;
        if (trace.is_open()) {
            emit(44);
            int n=0;
            for (double z:weights) n+=z>0;
            emit(n);
            for (int k=0;k<=D;k++) if (weights[k]>0) {
                const Row &r=rows[col[k]-D-1];
                emit(r.tag,2); emit(I((weights[k]/peak)*double(I(1)<<40)),6);
            }
        }
        return true;
    }
    bool rejects() {
        int m=count+D;
        for (int j=0;j<D;j++) {
            double *r=tab[count+j]; std::fill(r,r+D+1,0.);
            r[j]=r[D+1]=1;
        }
        for (int i=0;i<m;i++) basic[i]=D+1+i;
        for (int k=0;k<=D;k++) col[k]=k;
        double *cost=tab[m]; std::fill(cost,cost+D+2,0.); cost[D]=-1;
        for (int it=0;it<150;it++) {
            int j=-1; double least=-1e-8;
            for (int k=0;k<=D;k++) if (cost[k]<least) { j=k;least=cost[k]; }
            if (j<0) return cost[D+1]<1-1e-9 && contradiction(cost);
            int u=-1; double ratio=1e50;
            for (int i=0;i<m;i++) if (tab[i][j]>1e-9) {
                double z=tab[i][D+1]/tab[i][j];
                if (z<ratio) { u=i;ratio=z; }
            }
            if (u<0 || cost[D+1]-least*ratio>1-1e-10) return false;
            std::swap(col[j],basic[u]);
            double *p=tab[u],inv=1./p[j];
            for (int t=0;t<D+2;t++) p[t]*=inv;
            p[j]=inv;
            for (int i=0;i<=m;i++) if (i!=u) {
                double *r=tab[i],v=r[j];
                if (std::abs(v)>1e-15) {
                    for (int t=0;t<D+2;t++) r[t]-=v*p[t];
                    r[j]=-v*inv;
                }
            }
        }
        return false;
    }
    bool excludes(const State &s,const Marks &marks) {
        count=0;
        for (int i=0;i<N;i++) {
            Box a=s[i].box;
            auto add_one=[&](int kind,auto score) {
                I f[4];
                for (int r=0;r<4;r++) f[r]=score(a.corner(r));
                add(i,-1,f,kind);
            };
            if (a.u>(Wall>>18)) add_one(0,wall_score);
            if (a.high()>=M2+R2) {
                Point z{(a.x+a.u)/2,(a.y+a.v)/2};
                add_one(1,[&](Point p){return tangent(p,z);});
            }
            if (marks.flat()>>i&1) add_one(2,contact_wall);
            if (marks.ring()>>i&1) add_one(3,[&](Point p){return contact_disk(p,a);});
            for (int j=0;j<i;j++) {
                Box b=s[j].box;
                if (skip_pair(a,b)) continue;
                I f[16],len[4];
                for (int r=0;r<4;r++) len[r]=M2+norm(b.corner(r));
                for (int r=0;r<4;r++) {
                    Point p=a.corner(r); I h=first(M2+norm(p));
                    I e=penalty(h,b.diam2());
                    for (int t=0;t<4;t++)
                        f[r+4*t]=product(h,len[t])-dist2(p,b.corner(t))-e;
                }
                add(i,j,f);
            }
        }
        return rejects();
    }
} lp;

// A local leaf is accepted only after an injective match of all missing
// CORE points. Inclusion in a particular mesh cell is just a way to propose
// that match. It is never used as evidence for nearness or for exclusion.
struct Model {
    Point at[Cells]; unsigned used;
};
Model models[2*Templates];
struct Match {
    Point at[N]; int free;
};
Match matches[2*Templates]; int nmatch;
void select_models(unsigned mask) {
    nmatch=0;
    for (const Model &m:models) if ((m.used&mask)==m.used) {
        Match &q=matches[nmatch++]; q.free=-1;
        int z=0;
        for (unsigned w=mask;w;w&=w-1) {
            int i=std::countr_zero(w);
            if (m.used>>i&1) q.at[z]=m.at[i];
            else q.free=z;
            z++;
        }
        if (z!=N || std::popcount(m.used)+(q.free>=0)!=N) fail("model size");
    }
}
bool local(const State &s,int &skip) {
    skip=-1;
    for (int t=0;t<nmatch;t++) {
        const Match &m=matches[t];
        I worst=0;
        for (int i=0;i<N && worst<=M2/100;i++) if (i!=m.free)
            worst=max(worst,s[i].box.far(m.at[i]));
        if (worst<=sq(3600)) return true;
        if (worst<=M2/100) skip=m.free;  // affects split order only
    }
    // Outward rounding and the occasional replacement of a polygon by
    // its box can cross an initial mesh edge. So try a fresh matching,
    // without using the original cell indices, before giving up a node.
    int wide=0;
    for (const Poly &p:s) if (p.box.width()>7200 && ++wide>1) return false;
    for (const Model &m:models) {
        unsigned used=0;
        for (unsigned w=m.used;w;w&=w-1) {
            Point p=m.at[std::countr_zero(w)];
            int i=0;
            while (i<N && ((used>>i&1) || s[i].box.far(p)>sq(3600))) i++;
            if (i==N) break;
            used|=1u<<i;
        }
        if (std::popcount(used)==std::popcount(m.used)) return true;
    }
    return false;
}

int residue=0,modulus=1,serial=0;
int selected[N];
void visit(int depth,const Marks &marks) {
    State &s=levels[depth];
    ++visited; greatest=max(greatest,depth);
    if (depth>=14 && (depth>45 || depth%4==0) && lp.excludes(s,marks)) {
        ++cuts; return;
    }
    int skip;
    if (local(s,skip)) { if (trace.is_open()) emit(43); ++nearby; return; }
    if (depth==MaxDepth) fail("depth limit");
    int j=-1;
    for (int i=0;i<N;i++) if (i!=skip && s[i].box.width()>1) {
        Box a=s[i].box;
        if (j<0 || Wide(a.width())*s[j].box.high()>Wide(s[j].box.width())*a.high()) j=i;
    }
    if (j<0) fail("grid exhausted");
    Box b=s[j].box; bool axis=b.v-b.y>=b.u-b.x;
    I mid=axis ? b.y+(b.v-b.y)/2 : b.x+(b.u-b.x)/2;
    if (trace.is_open()) emit(1+2*j+int(axis));
    for (I sign:{1,-1}) {
        State &h=levels[depth+1]; h=s;
        h[j].split(axis,mid,sign);
        Marks m;
        if (propagate(h,1u<<j,m)) visit(depth+1,m);
        else if (trace.is_open()) emit(0);
    }
}

void place(int n,int start,unsigned mask) {
    if (n==N) {
        if (serial++%modulus!=residue) return;
        ++placed;
        if (trace.is_open()) emit(serial-1,4);
        State &s=levels[0];
        for (int j=0;j<N;j++) s[j]=cells[selected[j]];
        Marks m;
        if (propagate(s,(1u<<N)-1,m)) {
            ++entered; select_models(mask); visit(0,m);
        } else if (trace.is_open()) emit(0);
        return;
    }
    for (int i=start;i<=Cells-(N-n);i++) {
        selected[n]=i; place(n+1,i+1,mask|(1u<<i));
    }
}
int locate(Point p) {
    for (int i=0;i<Cells;i++) {
        const Poly &a=cells[i];bool inside=true;
        for (int j=0;j<a.n;j++) if (orient(a.v[j],a.v[(j+1)%a.n],p)<0)
            inside=false;
        if (inside) return i;
    }
    fail("target outside mesh");
}
void read(const char *path) {
    std::ifstream f(path);
    auto number=[&](I bound) {
        I x;
        if (!(f>>x) || x < -bound || x>bound) fail("bad input");
        return x;
    };
    K=number(S); R2=number(7*M2); Wall=number(2*S);
    Upper=number(3*M); Lower=number(3*M);
    if (!(S/8<K && K<S/7 && R2>6*M2 && Wall>S && Upper>0 && Lower>0))
        fail("bad constants");
    if (number(76)!=76 || number(Cells)!=Cells) fail("mesh size");
    Point points[76];
    for (Point &p:points) p={number(252*M/100),number(252*M/100)};
    for (Poly &p:cells) {
        p.n=int(number(12));
        if (p.n<3) fail("polygon size");
        for (int i=0;i<p.n;i++) {
            int j=int(number(75)); if (j<0) fail("vertex index");
            p.v[i]=points[j];
        }
        p.update();
    }
    for (int t=0;t<Templates;t++) {
        int n=int(number(N));
        if (n!=(t<86?N-1:N)) fail("target count");
        for (int j=0;j<n;j++) {
            I x=number(5*M/2),y=number(5*M/2);
            for (int b=0;b<2;b++) {
                Model &m=models[2*t+b];
                Point p{x,b?-y:y};
                int i=locate(p);
                if (m.used>>i&1) fail("target collision");
                m.used|=1u<<i; m.at[i]=p;
            }
        }
    }
    std::string rest;
    if (f>>rest) fail("trailing data");
}
int argument(const char *p) {
    int n=-1;auto end=p+std::char_traits<char>::length(p);
    auto r=std::from_chars(p,end,n);
    if (r.ec!=std::errc{} || r.ptr!=end || n<0 || n>Total) fail("bad worker index");
    return n;
}
} // namespace

int main(int argc,char **argv) {
    if (argc!=2 && argc!=4 && argc!=5) fail("expected cover.txt [residue modulus [proof-file]]");
    if (argc>=4) {
        residue=argument(argv[2]); modulus=argument(argv[3]);
        if (residue>=modulus) fail("invalid residue");
    }
    read(argv[1]);
    if (argc==5) {
        if (std::ifstream(argv[4]).good()) fail("proof file already exists");
        trace.open(argv[4],std::ios::out|std::ios::binary);
        if (!trace) fail("proof file not writable");
    }
    place(0,0,0);
    if (trace.is_open()) {
        trace.close();
        if (!trace) fail("writing proof file");
    }
    if (serial!=Total || placed!=1+(Total-1-residue)/modulus) fail("root count");
    std::cout<<"COVER "<<residue<<" "<<modulus<<" "<<placed<<" "<<entered<<" "
             <<visited<<" "<<cuts<<" "<<nearby<<" "<<greatest<<"\n";
    if (modulus==1) std::cout<<"PASS: all placements resolved.\n";
    else std::cout<<"Worker complete. All residue classes are required.\n";
}
