"""Vector threshold illustration and its 1800 × 1476 PNG export."""

from math import cos, pi, sin

import pymupdf
from reportlab.lib.colors import HexColor as col

from layout import Layout, span
from publication import ROOT

path = ROOT / "figures" / "Threshold_Tweet.pdf"
W, H = 900, 738
doc = Layout(
    path,
    "One threshold for synchronization and correlation rounding",
    "OpenAI",
    pages=1,
    size=(W, H),
)
C = doc.canvas
line, rect, txt, dot, math = doc.line, doc.rect, doc.txt, doc.dot, doc.math
navy = '#102C3D'
surface = '#0B2332'
mint = '#83E8C6'
cream = '#FBF9F2'
quiet = '#C4D8DE'
rule = '#3B5C6B'
peach = '#FFB493'
L = 40
R = 860


def put(x, yt, s, f, sz, color, align=0, maxwid=820):
    w = span(s, f, sz)
    if w > maxwid:
        print('WIDE', s, w)
    txt(x, yt, s, f, sz, color, align)


def mid(x, yt, s, sz=21, co=cream, face='sans'):
    put(x, yt, s, face, sz, co, 0.5, 398)


def hand(x, v):
    C.setStrokeColor(col('#78C2B4'))
    C.setLineWidth(1.95)
    C.setFillColor(col('#12394B'))
    C.circle(x, H - v, 27, stroke=1, fill=1)
    for j in range(12):
        angle = pi * j / 6
        line(x + cos(angle) * 22, v + sin(angle) * 22, x + cos(angle) * 24, v + sin(angle) * 24, '#6AB4A9', 1.1)
    C.setLineCap(1)
    line(x, v, x + 12.73, v - 12.73, mint, 3.4)
    dot(x, v, 3.6, mint)
    dot(x + 12.73, v - 12.73, 3.5, mint)
    C.setLineCap(0)

rect(0, 0, W, H, navy)
put(40, 37, 'PROPOSED THEOREM', 'bold', 15.8, mint)
put(860, 37, '17 DECEMBER 2026', 'bold', 15.6, quiet, 1)
line(L, 54, R, 54, rule, 1)
put(450, 106, 'From oscillators to correlation matrices', 'title', 45.5, cream, 0.5)
doc.y = 125
math('\\mu_c = 0.692907706369586\\ldots', 55, color=mint)
put(450, 213, 'Both guarantees hold when every vertex connects to at least this fraction', 'sans', 21, cream, 0.5)
put(450, 240, 'of the others. No smaller fraction works for every graph.', 'sans', 21, cream, 0.5)
line(L, 263, R, 263, rule, 1)
line(450, 284, 450, 539, rule, 1)
left, right = (237, 662)
mid(left, 304, 'Kuramoto oscillators', 26, mint, 'bold')
mid(right, 304, 'Correlation rounding', 26, mint, 'bold')
nodes = [(left - 65, 351), (left + 65, 351), (left - 65, 426), (left + 65, 426)]
for i, (x1, y1) in enumerate(nodes):
    for x2, y2 in nodes[i + 1:]:
        line(x1, y1, x2, y2, '#547C8A', 1.75)
for j, (x1, y1) in enumerate(nodes):
    hand(x1, y1)
    mid(x1 + (-46 if j % 2 == 0 else 46), y1 + 6, 'ABCD'[j], 17.2, quiet, 'bold')
xc = right + 9
for i, lbl in enumerate('ABCD'):
    mid(xc + (i - 1.5) * 52, 331, lbl, 15.7, quiet, 'bold')
    mid(xc - 122, 357 + i * 30, lbl, 15.7, quiet, 'bold')
    for j in range(4):
        one = (i < 2) == (j < 2)
        x = xc + (j - 1.5) * 52
        t = 351 + 30 * i
        rect(x - 25, t - 14, 50, 28, '#194B50' if one else '#473D40')
        mid(x, t + 6.4, '+1' if one else '−1', 18.4, mint if one else peach, 'bold')
mid(left, 486, 'At every local energy minimum,', 20.8)
mid(left, 513, 'the oscillators all share', 20.8)
mid(left, 540, 'the same phase.', 20.8)
mid(right, 486, 'At every attracting fixed point,', 20.8)
mid(right, 513, 'correlations are +1 within groups', 20.8)
mid(right, 540, 'and −1 across groups.', 20.8)
rect(0, 562, 900, 125, surface)
put(40, 595, 'WHY THE THRESHOLDS MATCH', 'bold', 15.6, mint)
put(40, 628, 'Every attractor has a unique correlation', 'sans', 20.2, cream, 0, 406)
put(40, 656, 'matrix completion of rank at most two.', 'sans', 20.2, cream, 0, 406)
doc.y = 587
math('x_{ij}=s_i s_j\\cos\\left(\\frac{\\theta_i-\\theta_j}{2}\\right)', 32, after=5, x=660, color=cream)
mid(660, 661, 'Phase angles θᵢ and signs sᵢ = ±1', 17.9, quiet)
put(40, 719, 'K. P. O’Keeffe  ·  arXiv:2610.21271 and 2612.25900', 'sans', 15.4, quiet, 0, 452)
put(860, 719, 'Method  ·  Iterated linear optimization on graph elliptopes', 'sans', 15.2, quiet, 1, 395)
C.showPage()
C.save()

with pymupdf.open(path) as pdf:
    pdf[0].get_pixmap(matrix=pymupdf.Matrix(2, 2)).save(path.with_suffix(".png"))
