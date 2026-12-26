from pathlib import Path
from io import BytesIO
from tempfile import TemporaryDirectory
from subprocess import run

import fitz
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parent
titles = [
    "Problem and results", "Integer recurrence", "Recovery and cost", "Obstructions",
    "Construction", "Projection argument", "Small omissions", "Certificates", "Verification",
    "Principal bounds", "Counting small failures", "Charging minimal conflicts",
    "Small-failure construction", "Forbidden labels", "Permutations", "Reserve labels",
    "Larger failures", "Eight omitted labels", "Certificates", "Uniform expression",
    "Reconstruction", "Fixed-length evaluation", "Binary weight and sources",
]


def compile_part(source, tmp):
    run(["tectonic", "--untrusted", "--keep-logs", "-o", str(tmp), source.name],
        cwd=source.parent, check=True)
    log = (tmp / source.with_suffix(".log").name).read_text(encoding="utf-8")
    assert "Overfull" not in log, [s for s in log.splitlines() if "Overfull" in s]
    return fitz.open(tmp / source.with_suffix(".pdf").name)


def add_footer(page, index, part):
    w, h = page.rect.width, page.rect.height
    stream = BytesIO()
    c = Canvas(stream, pagesize=(w, h))
    c.setLineWidth(.5)
    c.setStrokeColor(HexColor("#ADC5CB"))
    c.line(68, 50, w - 68, 50)
    c.setFillColor(HexColor("#426076"))
    c.setFont("Helvetica", 8.4)
    c.drawString(68, 34, "DISTINCT PATH SETS     /     PART " + part)
    c.drawRightString(w - 115, 34, titles[index - 1])
    c.setFillColor(HexColor("#006A68"))
    c.setFont("Helvetica-Bold", 9)
    c.drawRightString(w - 68, 34, f"{index} / {len(titles)}")
    c.save()
    with fitz.open(stream=stream.getvalue(), filetype="pdf") as footer:
        page.show_pdf_page(page.rect, footer, 0)


with TemporaryDirectory(dir=root) as work:
    with compile_part(root / "pathsets.tex", Path(work)) as doc, \
         compile_part(root / "transition" / "transition.tex", Path(work)) as second:
        assert len(doc) == 9 and len(second) == 14
        doc.insert_pdf(second)
        toc = []
        for i, page in enumerate(doc, 1):
            assert "??" not in page.get_text()
            assert max(t[3] for t in page.get_text("blocks")) < page.rect.height - 59
            if i == 1:
                toc.append([1, "Part I. Recurrence and constructions", i])
            if i == 10:
                toc.append([1, "Part II. Transitions and exact formula", i])
            toc.append([2, titles[i - 1], i])
            add_footer(page, i, "I" if i <= 9 else "II")
        doc.set_toc(toc)
        doc.set_metadata(dict(doc.metadata, author="BBmmo-code (human) and GPT (AI, via OpenAI Codex)"))
        doc.save(root / "PathSets.pdf", garbage=4, deflate=True)
print("Built PathSets.pdf with 23 pages.")
