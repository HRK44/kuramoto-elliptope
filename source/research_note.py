"""Euclidean geometry and coin-toss constructions for the threshold."""

from math import comb, sqrt

from reportlab.lib.colors import HexColor as colour
from reportlab.lib.utils import simpleSplit
from reportlab.pdfbase import pdfmetrics as fm

from publication import make_pdf

c = make_pdf("notes/Two_Circles_and_Twenty_Tosses.pdf")
c.setTitle('Two circles and twenty tosses | Exact results for 0.692907706369586…')
c.setAuthor('OpenAI')
ink, mid, soft, blue, teal, red, paper = ('#172E42', '#42576A', '#BECED3', '#225D9F', '#066D65', '#AE4720', '#F2F6F6')


def text(x, t, msg, f='sans', size=11, color=ink, align='left'):
    c.setFillColor(colour(color))
    runs = []
    for ch in msg:
        face = f if ord(ch) in fm.getFont(f).face.charToGlyph else 'sym'
        assert ord(ch) in fm.getFont(face).face.charToGlyph, (ch, f)
        if runs and runs[-1][0] == face:
            runs[-1][1] += ch
        else:
            runs.append([face, ch])
    length = sum((fm.stringWidth(segment, face, size) for face, segment in runs))
    x -= length * dict(left=0, right=1, center=0.5)[align]
    for face, segment in runs:
        c.setFont(face, size)
        c.drawString(x, 792 - t, segment)
        x += fm.stringWidth(segment, face, size)


def line(x, t, y, s, co=soft, w=0.7, dash=None):
    c.saveState()
    c.setLineWidth(w)
    c.setStrokeColor(colour(co))
    if dash:
        c.setDash(*dash)
    c.line(x, 792 - t, y, 792 - s)
    c.restoreState()


def box(x, t, w, h, co):
    c.setFillColor(colour(co))
    c.rect(x, 792 - t - h, w, h, fill=1, stroke=0)


def para(x, t, msg, width=522, font='sans', size=11.4, dy=15.8, co=ink):
    lines = simpleSplit(msg, font, size, width)
    for l in lines:
        text(x, t, l, font, size, co)
        t += dy
    return t


def dot(x, t, r=2.6, col=ink):
    c.setFillColor(colour(col))
    c.circle(x, 792 - t, r, fill=1, stroke=0)


def head(n, topic, title):
    text(43, 34, 'MATHEMATICAL NOTE     /     ' + topic, 'bold', 9.3, teal)
    text(568, 34, '17 DECEMBER 2026      •      0' + str(n) + ' / 02', 'bold', 9.1, mid, 'right')
    line(43, 45, 569, 45)
    text(42, 82, title, 'title', 30)


def ref(what, link):
    line(43, 742, 569, 742)
    text(43, 759, what, 'sans', 9.0, mid)
    text(568, 759, 'Source ↗'.replace('↗', '›'), 'bold', 9.7, teal, 'right')
    c.linkURL(link, (42, 24, 570, 48), relative=0, thickness=0)


def sub(t, a):
    text(43, t, a, 'bold', 13, teal)


def formula(t, txt, size=11.5):
    text(306, t, txt, 'sym', size, ink, 'center')

u = 0.7882967645021522
v = sqrt(2 - (u - 1) ** 2)
mu = (4 - u) / (7 - 3 * u)
head(1, 'EUCLIDEAN GEOMETRY', 'Where a diagonal just clears a disk')
para(43, 106, 'This construction works backward from the polynomial for the target value μ ≈ 0.692907706369586.')
formula(133, 'P(q) = 9q⁸ + 72q⁷ + 288q⁶ + 448q⁵ + 470q⁴ + 88q³ − 208q² − 128q − 15', 11.8)
sub(160, 'The construction')
para(43, 180, 'Draw circles of radius √2 centered at O = (0, 0) and D = (1, 0). Pick C = (u, −v) on the lower half of the second circle, with 0 ≤ u ≤ 1. Complete the rectangle with corners C, A = (u, 2), (2, 2) and B = (2, −v).')


def point(P, d, lab, col=ink):
    x, y = P
    dot(x, y, 2.6, col)
    text(x + d[0], y + d[1], lab, 'italic', 12, col)


def diagram():
    text(162, 229, '1    Slide C until AB touches the first circle', 'bold', 10.7, mid, 'center')
    text(433, 229, '2    Read the horizontal position of X', 'bold', 10.7, mid, 'center')
    L = lambda x, y: (145 + 47 * x, 351 - 47 * y)
    M = lambda x, y: (375 + 59 * x, 371 - 59 * y)

    def seg(k, P, Q, *args):
        line(*k(*P), *k(*Q), *args)
    for j, col in [(0, blue), (1, teal)]:
        x, t = L(j, 0)
        c.setStrokeColor(colour(col))
        c.setLineWidth(1.35)
        c.circle(x, 792 - t, 47 * sqrt(2), fill=0, stroke=1)
    A = (u, 2)
    B = (2, -v)
    C = (u, -v)
    corner = (2, 2)
    foot = (2 * (2 + v) / (4 + u * v), 2 * (2 - u) / (4 + u * v))
    for P, Q in [(A, C), (C, B), (A, corner), (corner, B)]:
        seg(L, P, Q, mid, 1.1)
    seg(L, (0, 0), foot, blue, 0.85, (2, 2))
    seg(L, (0, 0), (1, 0), soft, 0.8)
    seg(L, A, B, red, 1.85)
    for P, d, l, col in [(A, (-10, -6), 'A', ink), (C, (-14, 11), 'C', teal), (B, (7, 7), 'B', ink), ((0, 0), (-14, 9), 'O', blue), ((1, 0), (5, 10), 'D', teal)]:
        point(L(*P), d, l, col)
    dot(*L(*foot), 3.1, red)
    line(298, 244, 298, 460)
    T, V, S, E, X = ((0, 2), (1, -1), (2, 1), (u, 0), (mu, 2 - 3 * mu))
    seg(M, (-0.35, 0), (2.25, 0), soft, 0.9)
    seg(M, (0, -1.3), (0, 2.1), soft, 0.9)
    for P, Q in [(A, C), (C, B), (A, corner), (corner, B)]:
        seg(M, P, Q, soft, 0.85, (3, 2))
    seg(M, T, V, blue, 1.7)
    seg(M, (0.49, (0.49 - u) / (2 - u)), S, teal, 1.7)
    for P, d, l, col in [(V, (6, 5), 'V', blue), (S, (6, -4), 'S', teal), (T, (-13, 2), 'T', blue), (E, (4, 14), 'E', teal), (C, (-13, 4), 'C', mid)]:
        point(M(*P), d, l, col)
    dot(*M(*X), 3.1, red)
    line(*M(*X), 386, 392, red, 0.75)
    text(375, 397, 'X', 'italic', 13, red)
    text(162, 473, 'O and D are one unit apart.', 'sans', 10.1, mid, 'center')
    text(433, 473, 'X lies just beyond E on the line SE.', 'sans', 10.1, mid, 'center')

diagram()
para(43, 501, 'Let E = (u, 0), T = (0, 2), V = (1, −1) and S = (2, 1). The lines TV and ES meet at X. What is the least possible x-coordinate of X if the segment AB stays outside the open disk centered at O?')
sub(550, 'The answer is exactly μ')
para(43, 570, 'The perpendicular from O meets the interior of AB. At tangency, the circle constraint and the squared distance from O to the line AB give the two equations')
formula(611, '(u − 1)² + v² = 2          (4 + uv)² = 2[(2 − u)² + (2 + v)²]', 11.5)
para(43, 636, 'Subtract the right side of the second equation from its left. It changes from −10 to 4 as u goes from 0 to 1. Eliminating v gives 4P(q)/(1 + q)⁸, where q = u/(2 − u) and P is the original octic. P has one sign change, so it has only one positive root. Hence there is exactly one contact, at u ≈ 0.7882967645.')
para(43, 692, 'Solving the two line equations gives x(X) = (4 − u)/(7 − 3u), increasing with u. Its minimum is therefore')
formula(719, 'x(X) = (4 + 2q)/(7 + q) = 0.69290770636958636365…', 12.6)
ref('Source of P only     K. P. O’Keeffe, arXiv:2612.25900, equations (3)–(4).', 'https://arxiv.org/pdf/2612.25900#page=2')
c.showPage()
head(2, 'PROBABILITY', 'An exact tie takes twenty tosses')
para(43, 108, 'Toss a coin with heads probability μ independently n times. Choose two nonempty sets of outcomes. Every sequence in A must have an even number of heads, and every sequence in B an odd number. What is the smallest n for which A and B can have equal probability?')
sub(173, 'A tie in 20 tosses')
para(43, 193, 'For each head count k, choose the indicated number of distinct sequences in any order. Each column fits within the available number of sequences. Leave all other sequences out of both events.')
cols = [13636, -42416, 45292, -23488, 24645, -49612, 64242, -40684, 8961]
box(43, 236, 526, 24, ink)
for i, (label, arr, col) in enumerate([('Heads', list(range(6, 15)), paper), ('Available', [comb(20, k) for k in range(6, 15)], mid), ('A  /  even', [a if a > 0 else '–' for a in cols], blue), ('B  /  odd', [-a if a < 0 else '–' for a in cols], teal)]):
    t = 252 + 25 * i
    if i in [2, 3]:
        box(43, t - 16, 526, 24, '#ECF3F9' if i == 2 else '#EAF5F0')
    text(50, t, label, 'bold', 9.7, col)
    for j, val in enumerate(arr):
        text(137 + 50.4 * j, t, f'{val:,}' if type(val) is int else val, 'sans' if i == 1 else 'bold', 9.5, col, 'center')
line(43, 337, 569, 337)
para(43, 359, 'A contains 156,776 sequences and B contains 156,200. At μ, each event has probability close to 0.112924200840277. The equality follows from a polynomial identity.')
sub(409, 'Why the counts work')
para(43, 429, 'Let p be the heads probability and z = p/(1 − p) its odds. Subtract row B from row A to get the coefficients of H(z), starting with the constant term. Each sequence with k heads has probability (1 − p)ⁿ zᵏ.')
formula(471, 'Pr(A) − Pr(B) = (1 − p)²⁰ z⁶ H(z)', 12.2)
para(43, 495, 'Substituting q = (3z − 4)/(z + 2) gives H(z) = (z + 2)⁸ P(q)/64. Hence the difference vanishes at p = μ. The other interior tie is at p ≈ 0.538222473887. The larger of the two is the number on page 1.')
sub(545, 'Why 19 tosses cannot work')
para(43, 566, 'The primitive polynomial H factors into degrees 1 and 7 modulo 7, and 4 and 4 modulo 11. Its leading term survives both reductions. No proper factor degree fits both lists, so H is irreducible over the rationals.')
para(43, 606, 'A tie in n tosses requires a nonzero integer polynomial D(z) whose coefficient of zᵏ is the difference of the two counts for k heads. Its magnitude is at most the binomial coefficient C(n, k). At the specified odds D must be divisible by H over the integers. Its first and last nonzero coefficients therefore have magnitudes at least 13,636 and 8,961 respectively.')
para(43, 677, 'For n ≤ 19 the first exponent must be at least 6 and the last at most 14. Since H has degree 8, only a nonzero integer multiple of z⁶ H can work. Its coefficient at exponent 13 needs 40,684 sequences or more, but only 27,132 exist. So the minimum is 20.')
ref('Background on partition polynomials     Dougherty, Mauldin & Yingst (2006), Definition 4.', 'https://www.math.unt.edu/~mauldin/papers/no137.pdf')
c.showPage()
c.save()
