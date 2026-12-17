"""Shared output paths and typefaces for all four generators."""

from pathlib import Path
import os

from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parents[1]
THEOREM_NAME = "The Kuramoto–Elliptope Theorem"
REPOSITORY = "https://github.com/HRK44/kuramoto-elliptope"
FONTS = Path("/usr/share/fonts/truetype")
FACES = {
    "sans": ("artifacts/lato/Lato_400Regular", "lato/Lato-Regular"),
    "bold": ("artifacts/lato/Lato_700Bold", "lato/Lato-Bold"),
    "title": ("liberation/LiberationSerif-Regular", "liberation2/LiberationSerif-Regular"),
    "italic": ("liberation/LiberationSerif-Italic", "liberation2/LiberationSerif-Italic"),
    "sym": ("dejavu/DejaVuSans",),
    "fixed": ("dejavu/DejaVuSansMono",),
}


def register_fonts():
    for name, candidates in FACES.items():
        for candidate in candidates:
            path = FONTS / (candidate + ".ttf")
            if path.is_file():
                pdfmetrics.registerFont(TTFont(name, str(path)))
                break
        else:
            raise FileNotFoundError(f"Missing {candidates[-1]}.ttf under {FONTS}. See source/README.md.")


def make_pdf(path, size=(612, 792)):
    # Date on the documents, 2026-12-17 UTC. Keep PDF timestamps reproducible.
    os.environ.setdefault("SOURCE_DATE_EPOCH", "1797465600")
    register_fonts()
    target = ROOT / path
    target.parent.mkdir(parents=True, exist_ok=True)
    return canvas.Canvas(str(target), pagesize=size)
