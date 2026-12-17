"""Global five-site, five-probe margins in a unit square grid.

Run python3 FiveOpt.py next to verify_mesh.py and ProbeMargins.py, no packages.
Integer decisions, decimal output. Site order A=0, B=n-1, C=n(n-1),
D=n^2-1, Z=fifth pad. Probe order AB AC AD AZ BC BD BZ CD CZ DZ.
All the sites, probe sets and obstruction pairs below are *proposals*,
not trusted inputs. Discovered by worst-pair constraint generation.
"""

from itertools import combinations
from ProbeMargins import scan
from verify_mesh import mesh, edge_order

# (n,interval): proposed Z, five indices, short obstruction list;
# interval=0 means open, interval=1 means half loss through open.
# Label 2n(n-1) denotes the healthy state in these lists.
data={
(7, 0): (24, [0, 2, 4, 6, 7], [(19, 22), (27, 28), (67, 74), (60, 67), (53, 60), (20, 21), (59, 66), (15, 16), (25, 26), (65, 72), (21, 22), (13, 14), (51, 58), (19, 20), (58, 65), (44, 51), (46, 53), (26, 27), (12, 17), (24, 29), (46, 81), (41, 83), (46, 79), (36, 77), (44, 81), (17, 24), (12, 29), (5, 48), (0, 42), (45, 80), (66, 73), (12, 13), (14, 15), (18, 19), (52, 59), (18, 23), (24, 25), (28, 29)]),
(7, 1): (24, [0, 2, 6, 7, 8], [(59, 73), (20, 22), (41, 83), (36, 77), (22, 23), (73, 80), (18, 19), (5, 48), (20, 21), (13, 14), (15, 16), (27, 28), (51, 58), (53, 60), (65, 72), (19, 21), (59, 66)]),
(8, 0): (27, [0, 3, 4, 5, 7], [(23, 24), (24, 25), (31, 32), (60, 108), (84, 92), (82, 85), (76, 84), (17, 38), (21, 28), (76, 92), (83, 91), (27, 107), (21, 27), (30, 31), (84, 91), (28, 107), (21, 112), (75, 83), (25, 31), (59, 60), (27, 60), (28, 34), (39, 40), (30, 32), (23, 25), (69, 77), (55, 111), (0, 56), (34, 108), (59, 112), (16, 93), (59, 107), (93, 101), (32, 33), (68, 76), (21, 58), (37, 97), (36, 37), (34, 112), (108, 112), (39, 74), (90, 98), (18, 19), (35, 36), (77, 85), (68, 93), (75, 91), (85, 93), (107, 108), (22, 26)]),
(8, 1): (27, [0, 1, 2, 4, 5], [(26, 27), (33, 34), (59, 67), (60, 68), (99, 107), (100, 108), (28, 29), (84, 92), (82, 85), (0, 56), (24, 25), (31, 32), (32, 33), (17, 38), (21, 22), (76, 84), (83, 91), (30, 31), (91, 99), (68, 76), (92, 100), (23, 24), (25, 26), (22, 23), (75, 83), (67, 75), (29, 30)]),
(10, 0): (44, [0, 1, 4, 5, 9], [(45, 53), (48, 49), (49, 50), (135, 145), (40, 41), (125, 135), (174, 175), (62, 176), (134, 144), (44, 53), (39, 40), (125, 145), (94, 95), (95, 175), (36, 44), (124, 134), (94, 174), (59, 60), (136, 146), (50, 51), (39, 41), (116, 126), (89, 179), (43, 51), (0, 90), (126, 136), (115, 125), (56, 57), (60, 113), (48, 50), (41, 42), (146, 156), (55, 56), (35, 96), (105, 115), (58, 59), (37, 38), (115, 155), (38, 42), (114, 154), (57, 58), (45, 46), (36, 37)]),
(10, 1): (23, [0, 2, 4, 8, 9], [(52, 53), (95, 105), (89, 179), (165, 175), (81, 170), (43, 44), (45, 46), (0, 90), (135, 145), (40, 41), (125, 135), (164, 174), (133, 136), (36, 37), (49, 50), (115, 125), (38, 39), (144, 154), (39, 40), (124, 134), (105, 115), (134, 144), (37, 38), (114, 124), (41, 42), (104, 114), (46, 47), (42, 43), (94, 104), (48, 49), (145, 155), (95, 175), (36, 44), (94, 174), (50, 51)]),
(16, 0): (86, [2, 3, 6, 7, 8], [(247, 471), (248, 472), (471, 472), (119, 134), (134, 149), (472, 473), (360, 376), (248, 249), (127, 128), (247, 248), (105, 119), (179, 475), (120, 134), (135, 149), (249, 473), (149, 246), (143, 144), (239, 479), (0, 240), (263, 455), (264, 456), (295, 423), (108, 116), (150, 469), (138, 139), (297, 313), (123, 124), (281, 297), (108, 109), (296, 424), (106, 118)]),
(16, 1): (119, [0, 2, 4, 7, 9], [(106, 107), (439, 455), (239, 479), (14, 255), (225, 464), (117, 118), (132, 133), (440, 456), (0, 240), (121, 122), (248, 472), (264, 280), (105, 119), (247, 471), (296, 312), (115, 116), (407, 423), (108, 109), (120, 134), (107, 108), (131, 132), (248, 264), (116, 117), (280, 296), (295, 311), (263, 279), (408, 424), (105, 106), (247, 263), (130, 131), (279, 295), (249, 265)]),
(32, 0): (397, [3, 5, 6, 7, 8], [(465, 495), (1007, 1967), (496, 527), (1968, 1969), (1966, 1967), (526, 557), (495, 526), (1967, 1968), (1009, 1010), (1007, 1008), (557, 588), (1009, 1969), (1008, 1968), (496, 526), (527, 557), (991, 1983), (0, 992), (1072, 1904), (1103, 1871), (1040, 1936), (1071, 1903), (1039, 1935), (1104, 1872)]),
(32, 1): (463, [0, 2, 4, 8, 9], [(524, 525), (1039, 1071), (1903, 1935), (1904, 1936), (961, 1952), (30, 1023), (991, 1983), (493, 494), (0, 992), (497, 498), (466, 467), (1040, 1072), (1008, 1968), (1007, 1967), (465, 495), (528, 529), (1041, 1073), (555, 556), (1905, 1937), (1071, 1103), (1104, 1136), (1103, 1135), (467, 468), (1072, 1104), (496, 526)]),
}
pairs=list(combinations(range(5),2))
choices=list(combinations(range(10),5))
need=[sum(1<<h for h,m in enumerate(choices) if i in m) for i in range(10)]
full=(1<<len(choices))-1


def remove(todo,x,y,u,v,l,m,d,interval):
    # Remove every choice whose margin is bounded above by d by this
    # particular pair of labels. Singleton and two-coordinate inequalities
    # are the exact threshold theorem in Sparse, with interval endpoints
    # 1/l,1/u and 1/m,1/v, respectively.
    p,q=d.numerator,d.denominator
    bad=0
    for i in range(10):
        if not (todo & need[i]):
            continue
        if q*(x[i]*v-y[i]*l)>p*l*v or q*(y[i]*u-x[i]*m)>p*m*u:
            bad |= need[i]
    if interval:
        rem=todo & ~bad
        for i,j in combinations(range(10),2):
            both=need[i] & need[j]
            if rem & both:
                t=q*abs(x[i]*y[j]-x[j]*y[i])
                if t>p*l*(y[i]+y[j]) or t>p*m*(x[i]+x[j]):
                    rem &= ~both
                    bad |= both
    return todo & bad


def check(n,interval,W,U,L):
    # Every positive-margin design uses all four corners (the two incident
    # opens at an unmeasured corner are indistinguishable). Complete unused
    # pads and pairs arbitrarily, and reduce by the eight square isometries.
    z,probes,cert=data[n,interval]
    sites=[y*n+x for x in range((n+1)//2) for y in range(x+1) if x+y]
    assert z in sites and tuple(probes) in choices
    corners=[0,n-1,n*(n-1),n*n-1]
    E=len(W)
    assert E==2*n*(n-1)
    edges=edge_order(n)
    twins=[tuple(i for i,t in enumerate(edges) if c in t) for c in corners]
    assert all(0<=i<j<=E for i,j in twins+cert)
    def row(w,s):
        p=corners+[s]
        return [(w[p[i]]-w[p[j]])**2 for i,j in pairs]
    values=[[a[i] for i in probes] for a in (row(w,z) for w in W)]
    d,i,j=scan(values,U,L)
    assert d>0
    W=W+[[0]*(n*n)]
    U=U+[1]
    L=L+[1]
    for s in sites:
        todo=full
        for e,f in twins+cert:
            todo=remove(todo,row(W[e],s),row(W[f],s),U[e],U[f],L[e],L[f],d,interval)
            if not todo:
                break
        assert not todo,(n,interval,s,[h for k,h in enumerate(choices) if todo>>k&1])
    labels="ABCDZ"
    fixture=' '.join(labels[pairs[k][0]]+labels[pairs[k][1]] for k in probes)
    print(n,'half' if interval else 'open',f'{float(d):.12g}',
          f'Z=({z%n},{z//n})',fixture,'critical',i,j,
          'checked',len(sites)*len(choices),flush=True)


if __name__=='__main__':
    for n in (7,8,10,16,32):
        W,U,L=mesh(n)
        check(n,0,W,U,U)
        check(n,1,W,U,L)
