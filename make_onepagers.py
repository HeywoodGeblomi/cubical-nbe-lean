#!/usr/bin/env python3
"""Render the cubical-nbe-lean v0.1.1 technical one-pager (ReportLab, US Letter), then the 300 DPI PNG.

    python3 make_onepagers.py

Writes, in the repository root:
    cubical-nbe-lean-one-pager-v0.1.1.pdf / .png

Every statement and number on the page comes from the committed README.md, test_output.txt
or axioms_output.txt. The PNG step needs pdftoppm (poppler-utils) and stamps 300 DPI.
A-tier release: technical one-pager only, no CDPS page.
"""
import shutil
import subprocess
from pathlib import Path

from reportlab.lib.pagesizes import letter
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors

pdfmetrics.registerFont(TTFont("DejaVu", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DejaVu-Bold", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))

ROOT = Path(__file__).resolve().parent
W, H = letter
LM, RM = 46, W - 46

INK = colors.HexColor("#111111")
MUT = colors.HexColor("#555555")
ACC = colors.HexColor("#0b3d91")
BAD = colors.HexColor("#d7263d")
GOOD = colors.HexColor("#1b7f3b")
HEADBG = colors.HexColor("#e8eef8")
LINE = colors.HexColor("#bbbbbb")


class Page:
    def __init__(self, out, title):
        self.c = canvas.Canvas(str(out), pagesize=letter)
        self.c.setTitle(title)
        self.c.setAuthor("Heywood Geblomi")
        self.y = H - 44

    def header(self, kicker, title, subtitle, byline):
        c = self.c
        y = self.y
        c.setFillColor(MUT); c.setFont("DejaVu-Bold", 8)
        c.drawString(LM, y, kicker)
        y -= 26
        c.setFillColor(INK); c.setFont("DejaVu-Bold", 22)
        c.drawString(LM, y, title)
        y -= 17
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11.5)
        c.drawString(LM, y, subtitle)
        y -= 14
        c.setFillColor(MUT); c.setFont("DejaVu", 9)
        c.drawString(LM, y, byline)
        y -= 10
        c.setStrokeColor(INK); c.setLineWidth(1); c.line(LM, y, RM, y)
        self.y = y

    def para(self, text, size=9, leading=11.6, font="DejaVu", color=INK, indent=0):
        c = self.c
        y = self.y
        c.setFont(font, size); c.setFillColor(color)
        line = ""
        for w in text.split():
            t = (line + " " + w).strip()
            if c.stringWidth(t, font, size) > RM - LM - indent:
                c.drawString(LM + indent, y, line); y -= leading; line = w
            else:
                line = t
        if line:
            c.drawString(LM + indent, y, line); y -= leading
        self.y = y
        return y

    def head(self, text):
        c = self.c
        y = self.y - 5
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11)
        c.drawString(LM, y, text)
        self.y = y - 13

    def bullets(self, items, size=8.6, leading=10.9):
        for label, text in items:
            self.bullet(label, text, size, leading)
            self.y -= 1.5

    def bullet(self, label, text, size, leading):
        c = self.c
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", size)
        c.drawString(LM + 2, self.y, "\u2022")
        indent = 12
        words = []
        if label:
            words.append(("b", label))
        for w in text.split():
            words.append(("n", w))
        avail = RM - LM - indent
        line = []
        def width(parts):
            tot = 0
            for i, (k, w) in enumerate(parts):
                f = "DejaVu-Bold" if k == "b" else "DejaVu"
                tot += c.stringWidth(w, f, size)
                if i:
                    tot += c.stringWidth(" ", "DejaVu", size)
            return tot
        def draw(parts, y):
            x = LM + indent
            for i, (k, w) in enumerate(parts):
                if i:
                    x += c.stringWidth(" ", "DejaVu", size)
                f = "DejaVu-Bold" if k == "b" else "DejaVu"
                c.setFont(f, size)
                c.setFillColor(INK)
                c.drawString(x, y, w)
                x += c.stringWidth(w, f, size)
        for wd in words:
            if line and width(line + [wd]) > avail:
                draw(line, self.y); self.y -= leading; line = [wd]
            else:
                line.append(wd)
        if line:
            draw(line, self.y); self.y -= leading

    def table(self, cols, hdr, rows, rh=15, size=8.3):
        c = self.c
        y = self.y
        top = y + 4
        c.setFillColor(HEADBG); c.rect(LM, y - 4, RM - LM, rh, stroke=0, fill=1)
        c.setFillColor(INK); c.setFont("DejaVu-Bold", size)
        for x, h in zip(cols, hdr):
            c.drawString(x + 3, y, h)
        y -= rh
        for r in rows:
            for i, (x, val) in enumerate(zip(cols, r)):
                c.setFillColor(INK)
                c.setFont("DejaVu-Bold" if i == 0 else "DejaVu", size)
                c.drawString(x + 3, y, val)
            c.setStrokeColor(LINE); c.setLineWidth(0.4); c.line(LM, y - 4, RM, y - 4)
            y -= rh
        c.setStrokeColor(LINE); c.line(LM, top, RM, top)
        self.y = y - 2

    def footer(self, left, right):
        c = self.c
        y = self.y - 5
        c.setStrokeColor(LINE); c.line(LM, y, RM, y)
        y -= 11
        c.setFillColor(MUT); c.setFont("DejaVu", 7.5)
        c.drawString(LM, y, left)
        c.drawRightString(RM, y, right)
        self.y = y

    def save(self):
        print(self.c._filename, "bottom y =", round(self.y, 1))
        self.c.showPage(); self.c.save()


def stat_cards(p, items, h=62):
    c = p.c
    y = p.y
    gap = 10
    w = (RM - LM - gap * (len(items) - 1)) / len(items)
    for k, (big, l1, l2, col) in enumerate(items):
        x = LM + k * (w + gap)
        c.setFillColor(colors.HexColor("#f3f6fb")); c.rect(x, y - h, w, h, stroke=0, fill=1)
        c.setFillColor(col); c.rect(x, y - h, 4, h, stroke=0, fill=1)
        c.setFont("DejaVu-Bold", 22); c.drawString(x + 14, y - 27, big)
        c.setFillColor(INK); c.setFont("DejaVu", 8.0)
        c.drawString(x + 14, y - 41, l1)
        c.drawString(x + 14, y - 52, l2)
    p.y = y - h - 12


def main_page():
    out = ROOT / "cubical-nbe-lean-one-pager-v0.1.1.pdf"
    p = Page(out, "cubical-nbe-lean v0.1.1: a CCHM cubical type theory kernel with normalization by evaluation in Lean 4")
    p.header(
        "CUBICAL  /  cubical-nbe-lean  /  v0.1.1  /  LEAN 4, ZERO DEPENDENCIES",
        "CUBICAL NBE: A CCHM KERNEL IN LEAN 4",
        "Normalization by evaluation and a bidirectional checker for CCHM cubical type theory.",
        "Heywood Geblomi  |  January 1, 2027  |  v0.1.1  |  Lean 4.35.0, no Mathlib, no Batteries",
    )
    p.y -= 14
    stat_cards(p, [
        ("170/170", "checks pass in the test suite", "\u00a72.4 matrix, Layers 4, 5a and 5b", GOOD),
        ("0", "dependencies", "Lean 4.35.0 core only", ACC),
        ("46", "functions declared partial", "executable prototype, not a verified kernel", BAD),
    ])
    p.para("cubical-nbe-lean is a CCHM cubical type theory kernel with normalization by evaluation (NbE) and a "
           "bidirectional checker, written in Lean 4.35.0 with zero dependencies. Layer 4 builds the "
           "\u201cSuperset\u2013Subset\u201d development on hProp (hProp \u2113 : U (\u2113+1), Subset, Emb, subtypePath, propExt) on top of "
           "the kernel. Two Layer 5 developments sit above that: Shulman's idempotents paper, and dictionary-witnessed "
           "sections (cheddar\u2013Panama).")

    p.head("What the test suite checks (test_output.txt)")
    p.table([LM, LM + 250, LM + 300], ["Section", "Passed", "Covers"], [
        ("Interval / face algebra sanity", "6", "De Morgan laws, faces, forallDim DNF vs CNF"),
        ("Layer 4 definitions type-check", "9", "idEquiv, ua, subtypePath, propExt ingredients, notEquiv, Emb"),
        ("Tests 1\u20136: \u00a72.4 verification matrix", "34", "stratification, transp constancy, neutral hcomp, propExt"),
        ("Structural transp / hcomp / Glue rules", "29", "\u03a0, \u03a3, PathP\u2192hcompU, Glue \u03b4-branch, hcomp Glue"),
        ("Layer 5a: Shulman (arXiv:1507.03634)", "48", "Hedberg, Thm 3.7 as a closed term, Example 4.1"),
        ("Layer 5b: dictionary-witnessed sections", "44", "cheddar\u2013Panama, HoTT Book Thm 3.2.2"),
        ("Total (34 of the 170 are negative tests)", "170", "0 failed"),
    ])

    p.head("Layer 5a: Shulman, \u201cIdempotents in intensional type theory\u201d")
    p.bullets([
        ("Thm 3.7", "as one closed term thm37_tm : (X : U0) \u2192 isSet X \u2192 (f : X \u2192 X) \u2192 (f (f x) = f x) \u2192 Splitting f, "
                    "splitting through A = \u03a3 x. f x = x. Instance: snap (w, b) = (w, tt) on Bool \u00d7 Bool, with "
                    "isSet (Bool \u00d7 Bool) proved in the kernel by Hedberg's argument."),
        ("Example 4.1", "f _ = Bool on U0 with I _ = ua not. The witness typechecks; ap_f (I x) normalizes to refl while "
                        "I (f x) = ua not; the coherence J is accepted for refl and rejected for ua not; f still splits "
                        "through the contractible \u03a3 b. Path Bool tt b. Thm 3.7 does not apply here: U0 is not a set."),
        ("Out of scope", "the kernel has no \u2115, no sums and no HITs, so Lemma 5.2 / Thm 5.3, Lemma 4.3, Thm 4.6 and "
                         "Cor 4.7 are not tested. A kernel rejection of J is not a proof that J is uninhabited."),
    ])

    p.head("Layer 5b: dictionary-witnessed sections (cheddar\u2013Panama)")
    p.bullets([
        ("Cheddar", "Fib cheddar \u2243 Bool; the switch is notEquiv transported along ua (Fib \u2243 Bool); a BothWays "
                    "certificate; cheddarPath = ua switch sends cheese \u21a6 village by NbE; the theorem cheddarPath \u2262 refl checks."),
        ("Panama", "a backed retraction onto country; the theorems \u00ac Linked \u03c3 for every \u03c3, \u00ac BothWays and "
                   "\u00ac isEquiv e check, and the negative controls are rejected."),
        ("Thm 3.2.2", "HoTT Book Thm 3.2.2, \u00ac ((A : U0) \u2192 \u00ac\u00acA \u2192 A), checks."),
    ])

    p.head("Trust boundary")
    p.para("This is an executable prototype, not a verified kernel. 46 functions are partial (13 in Readback.lean, "
           "30 in Eval.lean, 3 in Check.lean), which makes eval, act, conv, quote, check and infer opaque to Lean's kernel, so #print axioms certifies neither termination nor metatheoretic soundness; it only shows that no "
           "extra axioms are used. Of the 28 entry points in Axioms.lean, 27 depend on no axioms and Dim.eqv uses "
           "[propext]. There is no sorry, admit or native_decide anywhere. Termination (normalization), subject "
           "reduction and canonicity are not proved; trust rests on the test suite and on the rules following CCHM "
           "(arXiv:1611.02108) and the Glue/univalence formulation of arXiv:1802.01170.", size=8.5, leading=10.8)

    p.head("Known limits")
    p.bullets([
        ("hcompU", "is a type former only; transport along an hcompU line stays stuck (tested as a known limitation). "
                   "Sufficient for subtypePath and propExt, not for full Kan completeness of the universe."),
        ("Empty hcomp", "there is deliberately no rule hcomp A [] u \u21a6 u, because it breaks coherence with \u03a3 and Glue. "
                   "Universe levels are fixed (0, or 1 where needed), with no cumulativity."),
        ("Glue", "transport is tested on the cases in Tests.lean, not exhaustively. boolElim does not push through "
                 "stuck Bool hcomps. No regularity."),
    ], size=8.4, leading=10.4)


    p.footer("v0.1.1 packaging release: MIT license, one-pager (PDF + 300 DPI PNG), .zenodo.json; sources unchanged from v0.1.0", "MIT License")
    p.save()
    return out


def to_png(pdf):
    if not shutil.which("pdftoppm"):
        raise SystemExit("pdftoppm (poppler-utils) is required for the 300 DPI PNG")
    stem = pdf.parent / pdf.name[:-len(".pdf")]
    subprocess.run(["pdftoppm", "-png", "-r", "300", "-singlefile", str(pdf), str(stem)], check=True)
    png = pdf.parent / (stem.name + ".png")
    try:
        from PIL import Image
        im = Image.open(png)
        im.save(png, dpi=(300, 300))
    except ImportError:
        pass
    print("wrote", png)


if __name__ == "__main__":
    to_png(main_page())
