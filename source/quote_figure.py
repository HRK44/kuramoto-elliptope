"""Vector threshold illustration and its 1800 × 1600 PNG export."""

from math import cos, pi, sin

import pymupdf
from reportlab.lib.colors import HexColor as col

from layout import Layout, span
from publication import ROOT, REPOSITORY, THEOREM_NAME

path = ROOT / "figures" / "Threshold_Tweet.pdf"
W, H = 900, 800
doc = Layout(
    path,
    THEOREM_NAME,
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
        raise ValueError(f"Text too wide ({w:.1f} > {maxwid}): {s}")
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
# The verified classification and the numerical corollary have different inputs.
C.setLineCap(1)
line(41, 29, 46, 34, mint, 2.8)
line(46, 34, 56, 22, mint, 2.8)
C.setLineCap(0)
put(67, 34, 'CLASSIFICATION VERIFIED IN LEAN 4', 'bold', 15.8, mint)
repo_label = REPOSITORY.removeprefix('https://')
put(R, 34, repo_label, 'bold', 16.3, quiet, 1)
C.linkURL(REPOSITORY, (R - span(repo_label, 'bold', 16.3), H - 40, R, H - 18), thickness=0)
line(L, 51, R, 51, rule, 1)
put(450, 110, THEOREM_NAME, 'title', 52, cream, 0.5)
put(450, 151, 'For (δ + 1)/n ≥ 11/16, each strict local minimum of the Kuramoto energy', 'sans', 22, cream, .5)
put(450, 180, 'up to symmetry gives exactly 2ⁿ⁻¹ attractors. Every attractor arises this way.', 'sans', 22, cream, .5)

rect(0, 205, W, 114, surface)
line(450, 224, 450, 300, rule, 1)
doc.y = 221
math(r'x_{ij}=s_i s_j\cos\left(\frac{\theta_i-\theta_j}{2}\right)', 33, x=237, color=mint)
mid(237, 301, 'Phase angles θᵢ and signs sᵢ = ±1', 17.7, quiet)
mid(662, 243, 'Each attractor has a unique', 21.5)
mid(662, 270, 'correlation matrix completion', 21.5)
mid(662, 297, 'of rank at most two.', 21.5, mint, 'bold')

put(450, 355, 'SHARP DEGREE THRESHOLD   /   COROLLARY USING O’KEEFFE’S BOUNDS', 'bold', 16, quiet, .5)
doc.y = 368
math(r'\mu_* = 0.692907706369586\ldots', 52, color=mint)
put(450, 447, 'When every vertex connects to at least this fraction of the others, both guarantees hold.', 'sans', 20.2, cream, .5)
line(L, 468, R, 468, rule, 1)
line(450, 489, 450, 732, rule, 1)
left, right = (237, 662)
mid(left, 502, 'Kuramoto oscillators', 26, mint, 'bold')
mid(right, 502, 'Correlation rounding', 26, mint, 'bold')
nodes = [(left - 65, 549), (left + 65, 549), (left - 65, 624), (left + 65, 624)]
for i, (x1, y1) in enumerate(nodes):
    for x2, y2 in nodes[i + 1:]:
        line(x1, y1, x2, y2, '#547C8A', 1.75)
for j, (x1, y1) in enumerate(nodes):
    hand(x1, y1)
    mid(x1 + (-46 if j % 2 == 0 else 46), y1 + 6, 'ABCD'[j], 17.2, quiet, 'bold')
xc = right + 9
for i, lbl in enumerate('ABCD'):
    mid(xc + (i - 1.5) * 52, 529, lbl, 15.7, quiet, 'bold')
    mid(xc - 122, 555 + i * 30, lbl, 15.7, quiet, 'bold')
    for j in range(4):
        one = (i < 2) == (j < 2)
        x = xc + (j - 1.5) * 52
        t = 549 + 30 * i
        rect(x - 25, t - 14, 50, 28, '#194B50' if one else '#473D40')
        mid(x, t + 6.4, '+1' if one else '−1', 18.4, mint if one else peach, 'bold')
mid(left, 684, 'At every local energy minimum,', 20.8)
mid(left, 711, 'all oscillators share', 20.8)
mid(left, 738, 'the same phase.', 20.8)
mid(right, 684, 'At every attracting fixed point,', 20.8)
mid(right, 711, 'correlations are +1 within groups', 20.8)
mid(right, 738, 'and −1 across groups.', 20.8)
line(L, 753, R, 753, rule, 1)
put(L, 782, 'n vertices   ·   δ minimum degree', 'sans', 16.5, quiet)
citation = 'K. P. O’Keeffe   ·   arXiv:2610.21271 and 2612.25900'
put(R, 782, citation, 'sans', 16.5, quiet, 1)
for ref, rest in [('2610.21271', ' and 2612.25900'), ('2612.25900', '')]:
    end = R - span(rest, 'sans', 16.5)
    C.linkURL('https://arxiv.org/abs/' + ref, (end - span(ref, 'sans', 16.5), H - 787, end, H - 766), thickness=0)
C.showPage()
C.save()

with pymupdf.open(path) as pdf:
    pdf[0].get_pixmap(matrix=pymupdf.Matrix(2, 2)).save(path.with_suffix(".png"))
