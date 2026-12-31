//! Stand-alone checker for the 23-point position trees. No crates, floating
//! point, optimizer, C/C++ code, random choices or unsafe blocks are used.
//! Compile: rustc --edition=2021 -O -C overflow-checks=yes replay.rs
//! Usage: replay cover.txt residue modulus proof-file
//! First certify cover.txt using verify.py or rational.py.
#![forbid(unsafe_code)]

use std::array;
use std::env;
use std::fs;
use std::io::{BufReader, Read};
use std::cmp::{min, max};

const N: usize = 21;
const CAP: usize = 18;
const M: i64 = 1 << 28;
const Q: i64 = M*M;
const S: i64 = 1 << 46;
type Pt = [i64; 2];
type Scores = [i64; CAP];
type State = [Poly; N];

fn narrow(x: i128) -> i64 { i64::try_from(x).unwrap() }
fn sq(x: i64) -> i64 { x*x }
fn l(p: Pt) -> i64 { Q + sq(p[0]) + sq(p[1]) }
fn d2(a: Pt, b: Pt) -> i64 { sq(a[0]-b[0]) + sq(a[1]-b[1]) }
fn side(a: Pt, b: Pt, p: Pt) -> i64 {
    (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])
}
fn mul_div(a: i64, b: i64, d: i64) -> i64 {
    narrow((i128::from(a)*i128::from(b)).div_euclid(i128::from(d)))
}
fn excess(h: i64, diameter: i64) -> i64 {
    // h/Q <= (K/S) L < (h+1)/Q; round the variance correction UP.
    -mul_div(-max(0, h+1-Q), diameter, 4*Q)
}

#[derive(Copy,Clone,Default)]
struct Bounds { low: Pt, top: Pt }
impl Bounds {
    fn span(self, j: usize) -> i64 { self.top[j]-self.low[j] }
    fn size(self) -> i64 { max(self.span(0), self.span(1)) }
    fn corner(self, id: usize) -> Pt {
        array::from_fn(|j| if id & (1<<j) == 0 { self.low[j] } else { self.top[j] })
    }
    fn diameter(self) -> i64 { d2(self.low, self.top) }
    fn height(self) -> i64 {
        Q + max(sq(self.low[0]),sq(self.top[0])) + max(sq(self.low[1]),sq(self.top[1]))
    }
    fn mid(self) -> Pt { array::from_fn(|k| (self.low[k]+self.top[k])/2) }
}

#[derive(Copy,Clone,Default)]
struct Poly {
    v: [Pt; CAP], n: usize, b: Bounds, length: Scores, high: i64,
}
impl Poly {
    fn refresh(&mut self) {
        assert!((1..=CAP).contains(&self.n));
        // These checks are enough to supply the transverse neighbors in
        // Tree.Valid. The normals of a closed cycle telescope to zero.
        // For a segment use both line orientations and the bounds in any
        // coordinate of positive span. A singleton uses the four box rows.
        if self.n == 2 {
            assert_ne!(self.v[0], self.v[1], "collapsed segment");
        } else if self.n >= 3 {
            let mut a = self.v[self.n-2];
            let mut b = self.v[self.n-1];
            for &c in &self.v[..self.n] {
                assert!(side(a,b,c)>0, "nonpositive consecutive turn");
                (a,b) = (b,c);
            }
        }
        self.b = Bounds{ low:self.v[0], top:self.v[0] };
        self.high = 0;
        for j in 0..self.n {
            let p = self.v[j];
            self.length[j] = l(p);
            self.high = max(self.high,self.length[j]);
            for (k,x) in p.into_iter().enumerate() {
                self.b.low[k] = min(self.b.low[k],x);
                self.b.top[k] = max(self.b.top[k],x);
            }
        }
    }
    fn make(v: &[Pt]) -> Poly {
        let mut p = Poly{n:v.len(), ..Poly::default()};
        p.v[..v.len()].copy_from_slice(v);
        p.refresh();
        p
    }
    // Gift wrapping, rather than the producer's sorted monotone chains.
    fn wrap(points: &[Pt]) -> Option<Poly> {
        let first = *points.iter().min().unwrap();
        let mut p = Poly::default();
        let mut a = first;
        loop {
            if p.n == CAP { return None; }
            p.v[p.n] = a;
            p.n += 1;
            let mut end = a;
            for &x in points {
                let turn = side(a,end,x);
                if turn < 0 || (turn == 0 && d2(a,end) < d2(a,x)) { end = x; }
            }
            if end == first { break; }
            a = end;
        }
        p.refresh();
        Some(p)
    }
    // Additional check: each supporting half-plane of the proposed output
    // must contain all retained input vertices AND the exact rational zeros.
    // No rounded edge-crossing computation appears in this check.
    fn retained(&self, f: &Scores, new: &Poly) {
        let check = |eval: &dyn Fn(Pt)->i64| {
            let mut last = self.n-1;
            let mut t = eval(self.v[last]);
            for i in 0..self.n {
                let u = eval(self.v[i]);
                if f[i] <= 0 { assert!(u >= 0); }
                if (f[i] > 0) != (f[last] > 0) {
                    assert!(i128::from(f[i].abs())*i128::from(t)
                          + i128::from(f[last].abs())*i128::from(u) >= 0);
                }
                t = u;
                last = i;
            }
        };
        if new.n <= 2 {
            for k in 0..2 {
                check(&|x| x[k]-new.b.low[k]);
                check(&|x| new.b.top[k]-x[k]);
            }
        }
        if new.n > 1 {
            for i in 0..new.n {
                let (a,b) = (new.v[i],new.v[(i+1)%new.n]);
                check(&|x| side(a,b,x));
            }
        }
    }
    // None means proved infeasible; the boolean only schedules more work.
    fn trim(&mut self, f: &Scores, split: Option<usize>) -> Option<bool> {
        let good = f[..self.n].iter().filter(|&&t| t<=0).count();
        if good == 0 { return None; }
        if good == self.n { return Some(false); }
        let mut options = [[0;2]; 3*CAP];
        let mut n = 0;
        for i in 0..self.n {
            let j = (i+1)%self.n;
            if f[i] <= 0 { options[n]=self.v[i]; n+=1; }
            if (f[i] <= 0) == (f[j] <= 0) { continue; }
            let (u,v) = if f[i] <= 0 { (i,j) } else { (j,i) };
            let (a,b) = (self.v[u],self.v[v]);
            let delta = [b[0]-a[0], b[1]-a[1]];
            let k = split.unwrap_or(usize::from(delta[1].abs() > delta[0].abs()));
            let w = delta[k].abs();
            assert!(w > 0);
            let step = -mul_div(w,f[u],f[v]-f[u]);
            let mut x = a;
            x[k] += step*delta[k].signum();
            let dz = delta[1-k]*step;
            x[1-k] = a[1-k]+dz.div_euclid(w);
            options[n]=x;
            x[1-k] = a[1-k]-(-dz).div_euclid(w);
            options[n+1]=x;
            n+=2;
        }
        let Some(p) = Poly::wrap(&options[..n]) else {
            assert!(split.is_none());
            return Some(false);
        };
        self.retained(f,&p);
        let trigger = (0..2).any(|j| {
            100*max(p.b.low[j]-self.b.low[j],self.b.top[j]-p.b.top[j]) > self.b.size()
        });
        *self = p;
        Some(trigger)
    }
    fn cut(&mut self, k: usize, m: i64, lower: bool) {
        if self.n > CAP-4 {
            *self = Poly::make(&[self.b.low,self.b.corner(1),self.b.top,self.b.corner(2)]);
        }
        let mut f = [0;CAP];
        for i in 0..self.n { f[i] = if lower { self.v[i][k]-m } else { m-self.v[i][k] }; }
        self.trim(&f, Some(k)).unwrap();
        assert!(if lower { self.b.top[k] <= m } else { self.b.low[k] >= m });
    }
}

struct Input {
    k: i64, r2: i64, wall: i64, upper: i64, lower: i64,
    cells: [Poly;28], models: Vec<Vec<Pt>>
}

fn load(path: &str) -> Input {
    let file = fs::read_to_string(path).unwrap();
    let mut seq = file.split_ascii_whitespace().map(|s| s.parse::<i64>().unwrap());
    let mut val = || seq.next().unwrap();
    let (k,r2,wall,upper,lower) = (val(),val(),val(),val(),val());
    assert_eq!((val(),val()), (76,28));
    let vertices: [Pt;76] = array::from_fn(|_| [val(),val()]);
    let cells = array::from_fn(|_| {
        let n = usize::try_from(val()).unwrap();
        assert!((3..=12).contains(&n));
        let vs: Vec<Pt> = (0..n).map(|_| vertices[usize::try_from(val()).unwrap()]).collect();
        // Tree.Enters: the supporting rows must contain all input vertices.
        for i in 0..n {
            assert!(vs.iter().all(|&p| side(vs[i],vs[(i+1)%n],p)>=0));
        }
        Poly::make(&vs)
    });
    let models = (0..92).map(|i| {
        let n = val();
        assert_eq!(n,if i<86 {20} else {21});
        (0..n).map(|_| [val(),val()]).collect()
    }).collect();
    assert!(seq.next().is_none());
    Input{k,r2,wall,upper,lower,cells,models}
}

#[derive(Clone,Copy)]
struct Marks { circle: u32, wall: u32 }
fn single(mask: u32) -> u32 { if mask.count_ones()==1 { mask } else { 0 } }
fn bit(i: usize) -> u32 { 1<<i }

impl Input {
    fn marks(&self, state: &State) -> Option<Marks> {
        let (mut a,mut b,mut w)=(0,0,0);
        for (i,p) in state.iter().enumerate() {
            if p.b.top[0] >= self.wall/(S/M) { w |= bit(i); }
            if p.high-Q >= self.r2 {
                if p.b.top[1] >= 0 && p.b.top[0]+self.upper+1 >= 0 { a |= bit(i); }
                if p.b.low[1] <= 0 && p.b.top[0]+self.lower+1 >= 0 { b |= bit(i); }
            }
        }
        if a==0 || b==0 || w==0 { return None; }
        Some(Marks{circle:single(a)|single(b), wall:single(w)})
    }
    fn unary(&self, code: usize, x: Pt, b: Bounds, z: Pt) -> i64 {
        // Four half-planes: the wall, a disk tangent, and the two
        // reverse constraints for unique carriers.  Units are 1/M^2.
        match code {
            21 => M*x[0] - ((self.wall+1)*(Q/S)),
            22 => l(x)-Q-d2(x,z)-(self.r2+1),
            23 => self.wall*(Q/S) - M*x[0],
            24 => self.r2-(0..2).map(|j|
                (b.low[j]+b.top[j])*x[j]-b.low[j]*b.top[j]).sum::<i64>(),
            _ => panic!("unknown unary form")
        }
    }
    fn clip_one(&self, p: &mut Poly, i: usize, m: Marks) -> Option<bool> {
        let mut changed = false;
        for code in 21..=24 {
            let mut z = [0,0];
            match code {
                21 if p.b.top[0] <= self.wall/(S/M) => continue,
                22 if p.high-Q <= self.r2+1 => continue,
                22 => z = p.v[p.length[..p.n].iter().position(|&h| h==p.high).unwrap()],
                23 if m.wall & bit(i) == 0 => continue,
                24 if m.circle & bit(i) == 0 => continue,
                _ => {}
            }
            let mut scores = [0;CAP];
            for j in 0..p.n { scores[j] = self.unary(code, p.v[j],p.b,z); }
            changed |= p.trim(&scores,None)?;
        }
        Some(changed)
    }
    fn term(&self, length: i64) -> i64 { mul_div(length,self.k,S) }
    fn clip_pair(&self, state: &mut State, i: usize, j: usize) -> Option<u32> {
        let (a,b) = (&state[i],&state[j]);
        let mut dist = 0;
        for k in 0..2 {
            dist += sq(max(0,max(a.b.low[k],b.b.low[k])-min(a.b.top[k],b.b.top[k])));
        }
        if dist > mul_div(self.term(a.b.height()),b.b.height(),Q)+20 { return Some(0); }
        let mut fa = [i64::MAX;CAP];
        let mut fb = [i64::MAX;CAP];
        for u in 0..a.n {
            let h = self.term(a.length[u]);
            for v in 0..b.n {
                let f = mul_div(h,b.length[v],Q)-d2(a.v[u],b.v[v]);
                fa[u] = min(fa[u],f);
                fb[v] = min(fb[v],f);
            }
            fa[u] -= excess(h,b.b.diameter());
        }
        for v in 0..b.n { fb[v] -= excess(self.term(b.length[v]),a.b.diameter()); }
        let mut change = 0;
        if state[i].trim(&fa,None)? { change |= bit(i); }
        if state[j].trim(&fb,None)? { change |= bit(j); }
        Some(change)
    }
    fn reduce(&self, state: &mut State, mut pending: u32) -> Option<Marks> {
        let mut marks = self.marks(state)?;
        for round in 0..12 {
            if pending == 0 { break; }
            let forced = marks.circle | marks.wall;
            if round == 0 { pending |= forced; }
            let mut next = 0;
            for i in 0..N {
                if pending & bit(i) == 0 { continue; }
                pending ^= bit(i);
                if self.clip_one(&mut state[i],i,marks)? { next |= bit(i); }
                for j in 0..N {
                    if j!=i && pending & bit(j)==0 { next |= self.clip_pair(state,i,j)?; }
                }
            }
            let updated = self.marks(state)?;
            pending = next | (updated.circle & !marks.circle) | (updated.wall & !marks.wall);
            marks = updated;
        }
        Some(marks)
    }
    // Injective matching directly by distance, without the producer's cell lookup.
    fn near(&self, state: &State) -> bool {
        self.models.iter().any(|frame| [1,-1].into_iter().any(|sign| {
            let mut used = 0u32;
            frame.iter().all(|&[x,y]| {
                let target = [x,sign*y];
                if let Some(j) = (0..N).find(|&i| used & bit(i)==0 &&
                    (0..4).all(|k| d2(target,state[i].b.corner(k)) <= sq(3600))) {
                    used |= bit(j);
                    true
                } else { false }
            })
        }))
    }
}

type Proof = BufReader<fs::File>;
fn read(r: &mut Proof, n: usize) -> u64 {
    let mut bytes = [0;8];
    r.read_exact(&mut bytes[..n]).expect("incomplete proof");
    u64::from_le_bytes(bytes)
}
fn id(r: &mut Proof, n: usize) -> usize { usize::try_from(read(r,n)).unwrap() }

impl Input {
    // A tag says which constraint to use, not what its coefficients are.
    // Build each requested row anew; verify the sum in signed 128 bits.
    fn dual(&self, state: &State, marks: Marks, proof: &mut Proof) {
        let count = id(proof,1);
        assert!((1..=43).contains(&count));
        let mut lhs = [0i128;2*N];
        let mut rhs = 0i128;
        for _ in 0..count {
            let tag = id(proof,2);
            let (i,j) = (tag/25,tag%25);
            let wt = i128::from(read(proof,6));
            assert!(i<N && wt <= (1i128<<40));
            let mut lo = [0i64;16];
            let b = state[i].b;
            let dim = if j < N {
                assert!(i!=j);
                let t = state[j].b;
                for idx in 0..16 {
                    let (x,y) = (b.corner(idx%4),t.corner(idx/4));
                    let h = self.term(l(x));
                    lo[idx] = mul_div(h,l(y),Q)-d2(x,y)-excess(h,t.diameter());
                }
                4
            } else {
                if j==23 { assert_ne!(marks.wall & bit(i),0); }
                if j==24 { assert_ne!(marks.circle & bit(i),0); }
                for idx in 0..4 { lo[idx] = self.unary(j,b.corner(idx),b,b.mid()); }
                2
            };
            let n: usize = 1<<dim;
            for v in &mut lo[..n] { *v = v.div_euclid(4096); }
            let mut slope = [0i64;4];
            for k in 0..dim {
                let s: i64 = (0..n).filter(|&v| v&(1<<k)==0)
                    .map(|v| lo[v+(1<<k)]-lo[v]).sum();
                slope[k] = s / i64::try_from(n/2).unwrap();
                let coordinate = 2*(if k<2 { i } else { j }) + k%2;
                lhs[coordinate] += wt*i128::from(slope[k]);
            }
            let offset = (0..n).map(|v| {
                (0..dim).filter(|&k| (1<<k)&v!=0).map(|k|slope[k]).sum::<i64>()-lo[v]
            }).max().unwrap();
            rhs += wt*i128::from(offset);
        }
        assert!(lhs.into_iter().filter(|&x| x<0).sum::<i128>() > rhs, "invalid dual");
    }
}

fn binom(n: usize, k: usize) -> usize {
    if k>n { return 0; }
    (1..=min(k,n-k)).fold(1,|a,r| a*(n+1-r)/r)
}
// Unrank the placements directly, instead of recursing over occupied cells.
fn placement(data: &Input, mut rank: usize) -> State {
    let mut next = 0;
    let s = array::from_fn(|j| loop {
        assert!(next < 28);
        let i = next;
        next += 1;
        let block = binom(28-next,N-j-1);
        if rank < block { break data.cells[i]; }
        rank -= block;
    });
    assert_eq!(rank,0);
    s
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(args.len(),5,"expected cover.txt residue modulus proof-file");
    let data = load(&args[1]);
    let residue = args[2].parse::<usize>().unwrap();
    let modulus = args[3].parse::<usize>().unwrap();
    let total = binom(28,N);
    assert_eq!(total,1184040);
    assert!(residue < modulus && modulus <= total);
    let mut proof = BufReader::new(fs::File::open(&args[4]).unwrap());
    let [mut placed,mut entered,mut nodes,mut dual,mut near,mut depth] = [0usize;6];
    let mut stack = Vec::with_capacity(402);
    for rank in (residue..total).step_by(modulus) {
        assert_eq!(rank,id(&mut proof,4),"wrong placement number");
        placed += 1;
        stack.push((placement(&data,rank),bit(N)-1,0usize));
        while let Some((mut state,pending,h)) = stack.pop() {
            let action = id(&mut proof,1);
            let marks = data.reduce(&mut state,pending);
            if action==0 {
                assert!(marks.is_none(),"unjustified exclusion at placement {rank}");
                continue;
            }
            let marks = marks.expect("spurious continuation");
            if h==0 { entered += 1; }
            nodes += 1;
            depth = max(depth,h);
            match action {
                1..=42 => {
                    assert!(h<400);
                    let (j,k) = ((action-1)/2,(action-1)%2);
                    let b = state[j].b;
                    assert!(b.span(k)>1);
                    let m = b.low[k] + b.span(k)/2;
                    // Stack: upper half first, so lower half is checked first.
                    let mut other = state;
                    other[j].cut(k,m,false);
                    stack.push((other,bit(j),h+1));
                    state[j].cut(k,m,true);
                    stack.push((state,bit(j),h+1));
                }
                43 => { assert!(data.near(&state),"unmatched local leaf"); near+=1; }
                44 => { data.dual(&state,marks,&mut proof); dual+=1; }
                _ => panic!("unknown tree instruction")
            }
        }
    }
    assert_eq!(placed,1+(total-1-residue)/modulus);
    assert_eq!(proof.read(&mut [0]).unwrap(),0,"trailing data");
    println!("REPLAY {residue} {modulus} {placed} {entered} {nodes} {dual} {near} {depth}");
}
