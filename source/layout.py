"""Shared page layout and vector MathText for the graph notes and figure."""

import matplotlib as mpl
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from reportlab.lib.colors import HexColor as col
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont

from publication import make_pdf

ink, teal, slate = "#142D42", "#036B62", "#485D6D"
mist, rust, grey = "#EBF5F3", "#AB431F", "#C3D5D7"
L, R = 45, 567


def runs(s, face):
    """Switch to DejaVu for glyphs missing from the main face."""
    segments = []
    for char in s:
        font = face if ord(char) in fm.getFont(face).face.charToGlyph else "sym"
        if ord(char) not in fm.getFont(font).face.charToGlyph:
            raise ValueError(f"No glyph for {char!r} in {font}")
        if segments and segments[-1][0] == font:
            segments[-1][1] += char
        else:
            segments.append([font, char])
    return segments


def span(s, face, size):
    return sum(fm.stringWidth(text, font, size) for font, text in runs(s, face))


def wrap(s, width, face, size):
    line = ""
    for word in s.split():
        joined = (line + " " + word).strip()
        if line and span(joined, face, size) > width:
            yield line
            line = word
        else:
            line = joined
    yield line


class Layout:
    """Place text from the top left, with a vertical cursor in PDF points."""

    def __init__(self, path, title, author, pages, spacing=None, size=(612, 792)):
        self.width, self.height = size
        self.canvas = make_pdf(path, size)
        self.canvas.setTitle(title)
        self.canvas.setSubject("Graph elliptopes, iterative linear optimization and a rank bound for local maxima")
        self.canvas.setAuthor(author)
        self.pages = pages
        self.spacing = spacing or {}
        self.y = 0
        mpl.rcParams["mathtext.fontset"] = "stix"
        self.parser = MathTextParser("path")
        self.known = {}

    def txt(self, x, y, s, f="sans", n=11, co=ink, align=0):
        c = self.canvas
        c.setFillColor(col(co))
        x -= align * span(s, f, n)
        for font, text in runs(s, f):
            c.setFont(font, n)
            c.drawString(x, self.height - y, text)
            x += fm.stringWidth(text, font, n)

    def line(self, x, y, u, v, co=grey, w=.7):
        c = self.canvas
        c.setStrokeColor(col(co))
        c.setLineWidth(w)
        c.line(x, self.height - y, u, self.height - v)

    def rect(self, x, y, w, h, co=mist):
        self.canvas.setFillColor(col(co))
        self.canvas.rect(x, self.height - y - h, w, h, fill=1, stroke=0)

    def dot(self, x, y, r=3, co=ink):
        self.canvas.setFillColor(col(co))
        self.canvas.circle(x, self.height - y, r, stroke=0, fill=1)

    def paragraph(self, s, n=11.45, lead=15.5, after=7, x=L, width=R-L, co=ink, f="sans"):
        dn, dl, da = self.spacing.get(self.page, (0, 0, 0))
        n, lead, after = n + dn, lead + dl, after + da
        for text in wrap(s, width, f, n):
            self.txt(x, self.y + n * .83, text, f, n, co)
            self.y += lead
        self.y += after

    def sub(self, s, pre=4, after=7):
        self.y += pre
        self.txt(L, self.y + 11, s, "bold", 13.6, teal)
        self.y += 14 + after

    def gap(self, a):
        self.y += a

    def math(self, s, sz=14.5, after=9, before=1, num=None, x=None, color=ink):
        if x is None:
            x = self.width / 2
        z = self.parser.parse("$" + s + "$", dpi=72, prop=FontProperties(size=sz))
        self.y += before
        left = x - z.width / 2
        bottom = self.height - self.y - z.height + z.depth
        c = self.canvas
        c.setFillColor(col(color))
        for face, size, code, u, v in z.glyphs:
            if face.fname not in self.known:
                key = "math" + str(len(self.known))
                fm.registerFont(TTFont(key, face.fname))
                self.known[face.fname] = key
            key = self.known[face.fname]
            if code not in fm.getFont(key).face.charToGlyph:
                raise ValueError(f"Missing glyph {code} in {key} for {s}")
            c.setFont(key, size)
            c.drawString(left + u, bottom + v, chr(code))
        for u, v, w, h in z.rects:
            c.rect(left + u, bottom + v, w, h, stroke=0, fill=1)
        if num:
            self.txt(R, self.y + z.height * .5 + 3, f"({num})", "sans", 10.1, slate, 1)
        self.y += z.height + after

    def begin(self, number, category, title, sz=28):
        self.page = number
        bookmark = f"page{number}"
        self.canvas.bookmarkPage(bookmark)
        self.canvas.addOutlineEntry(title, bookmark)
        self.txt(L, 35, "RESEARCH NOTE     /     " + category, "bold", 9, teal)
        self.txt(R, 35, "17 DECEMBER 2026", "bold", 9, slate, 1)
        self.line(L, 46, R, 46)
        self.txt(L - 1, 82, title, "title", sz)
        self.y = 102

    def end(self):
        if self.y > 742:
            print(f"Check page {self.page} for overflow at {self.y:.1f} pt.")
        self.line(L, 746, R, 746)
        self.txt(L, 764, "Incomplete correlations and local maxima    /    Proof for finite, simple, unweighted graphs", "sans", 9.2, slate)
        self.txt(R, 764, f"{self.page}    /    {self.pages}", "bold", 9.5, teal, 1)
        self.canvas.showPage()

    def ref(self, n, s, url):
        self.txt(L, self.y + 8, f"[{n}]", "bold", 9.65, teal)
        self.txt(L + 23, self.y + 8, s, "sans", 9.65, ink)
        self.txt(R, self.y + 8, "›", "bold", 13, teal, 1)
        baseline = self.height - self.y
        self.canvas.linkURL(url, (L, baseline - 12, R, baseline + 2), relative=0, thickness=0)
        self.y += 16.7
