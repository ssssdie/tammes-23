"""Exact stereographic-domain and mesh checks for the 23-point problem."""
from flint import arb, fmpq
from geometry import E
from mesh import M, S, read_cover, verify_mesh


def unit(x):
    return x/x.dot(x).sqrt()


def floor(z):
    n = int(z.floor().unique_fmpz())
    assert n < z < n+1
    return n


def nearest(z):
    n = int((z+arb(1)/2).floor().unique_fmpz())
    assert abs(z-n) < fmpq(1,2)
    return n


def constants(c):
    k = (1-c)/2
    d = c/(1-c*c).sqrt()
    R2 = (1+c)/(1-c)
    R = R2.sqrt()
    assert 0 < c < fmpq(723,1000) and d < fmpq(105,100) and R < fmpq(5,2)
    assert (1-c*c).sqrt() > fmpq(69,100)
    assert c/(1+c) < fmpq(42,100)
    assert (1+c/(1+c))/2 < fmpq(17,20)**2
    assert 4*21*fmpq(3601,M)**2 + (2*fmpq(317,10**13))**2 < fmpq(123,10**6)**2
    return [floor(S*k),floor(M*M*R2),floor(S*d),floor(M*R/2),floor(M*R*17/20)]


def frames(c, X, corners):
    """Each row describes core points only, in increasing original label order."""
    marked = [(i,X[j],j) for a,b in E for i,j in [(a,b),(b,a)]]
    marked += [(i,corners[p],-1) for p in sorted(corners) for i in p]
    for i, v, j in marked:
        ez = X[i]
        ex = unit(v-ez*c)
        ey = ez.cross(ex)
        targets = []
        for l,x in enumerate(X):
            if l not in (i,j):
                divisor = 1-ez.dot(x)
                assert divisor > fmpq(27,100)
                targets += [nearest(M*x.dot(u)/divisor) for u in (ex,ey)]
        yield [len(targets)//2] + targets


def certify_search_input(c,X,corners,path=None):
    rows = read_cover(path)
    # The search domain uses a rational upper threshold. The targets always
    # use the exact reference core, and hence its own (smaller) cosine.
    threshold = arb(fmpq(7228469849,10**10))
    assert 0 < threshold-c < fmpq(317,10**13)
    assert rows[0] == constants(threshold)
    verify_mesh(rows[1:106], rows[0])
    assert len(rows[106:]) == 92
    assert rows[106:] == list(frames(c, X, corners))
    print('Search at c+ = 0.7228469849: five floors and all 92 templates certified.')
