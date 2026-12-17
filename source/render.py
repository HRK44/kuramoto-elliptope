"""Run each generator with a fresh ReportLab font registry."""

from pathlib import Path
import subprocess
import sys


def main():
    source = Path(__file__).resolve().parent
    for script in ("theorem_maker.py", "build_graph_note.py", "research_note.py", "quote_figure.py"):
        print(f"Rendering {script}", flush=True)
        subprocess.run([sys.executable, "-B", str(source / script)], check=True)


if __name__ == "__main__":
    main()
