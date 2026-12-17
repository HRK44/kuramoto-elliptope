# Rebuild the papers and figure

Run these commands from the repository root with Python 3.12. The first command installs the Debian or Ubuntu fonts. The Python package versions match the tested environment.

```sh
sudo apt-get install fonts-lato fonts-liberation2 fonts-dejavu-core
python -m pip install reportlab==4.4.10 matplotlib==3.10.8 PyMuPDF==1.26.6
python source/render.py
```

The renderer creates the output directories and overwrites the following files. Each generator also runs independently with `python source/<script>`.

| Script | Output |
| --- | --- |
| `theorem_maker.py` | `paper/Graph_Elliptope_Theorem.pdf` |
| `build_graph_note.py` | `notes/Correlation_Threshold.pdf` |
| `research_note.py` | `notes/Two_Circles_and_Twenty_Tosses.pdf` |
| `quote_figure.py` | `figures/Threshold_Tweet.pdf` and `figures/Threshold_Tweet.png` |

Matplotlib draws the formulas with its bundled STIX fonts. The scripts need no TeX installation or network access. Font versions can affect line breaks. The font paths in `publication.py` support both Liberation Serif packages and two common Lato filename conventions.
