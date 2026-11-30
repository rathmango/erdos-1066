"""Zero-dependency pure-Python exact-coordinate vector PDF + SVG figure generator
for the Erdős Problem #1066 arXiv manuscript (`paper/main.tex`).

Generates 4 publication-grade figures under `paper/figures/`:
  - fig1.{pdf,svg}: Anchored k=5 boundary strip p_{-1}..p_8, q_0..q_7 & break pentagon (Lemma 3.2)
  - fig2.{pdf,svg}: Rigid h=3 closed-form Lemma 3.4 (D1) geometry (s_3, L*, r_4, unit circles)
  - fig3.{pdf,svg}: Rigid h=2 Q(sqrt3, sqrt11) grain boundary & Lemma 4.2 (D2) w*, x_1, L_{-2,3} collision
  - fig4.{pdf,svg}: Exact parity-graded Q(sqrt3, sqrt1940987) Pach-Toth B_16 glide-reflection strip + Pfender G_11

Every coordinate is computed directly from the audited exact algebraic formulas
(matching `docs/PROOF_5_19.md`, `Erdos1066/G11.lean`, and `Erdos1066/PachToth.lean`).
"""

from __future__ import annotations

import math
from pathlib import Path
from typing import List, Tuple

OUT_DIR = Path(__file__).resolve().parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


class VectorCanvas:
    """Minimal pure-Python dual vector SVG + PDF 1.4 canvas (zero external dependencies)."""

    def __init__(self, width_pt: float, height_pt: float, xlim: Tuple[float, float], ylim: Tuple[float, float], margin: float = 28.0):
        self.W = width_pt
        self.H = height_pt
        self.xmin, self.xmax = xlim
        self.ymin, self.ymax = ylim
        self.margin = margin
        sx = (width_pt - 2 * margin) / (self.xmax - self.xmin)
        sy = (height_pt - 2 * margin) / (self.ymax - self.ymin)
        self.scale = min(sx, sy)
        # Center content inside canvas
        used_w = (self.xmax - self.xmin) * self.scale
        used_h = (self.ymax - self.ymin) * self.scale
        self.ox = (width_pt - used_w) / 2.0
        self.oy = (height_pt - used_h) / 2.0
        self.svg_cmds: List[str] = []
        self.pdf_cmds: List[str] = []

    def pt_pdf(self, x: float, y: float) -> Tuple[float, float]:
        return self.ox + (x - self.xmin) * self.scale, self.oy + (y - self.ymin) * self.scale

    def pt_svg(self, x: float, y: float) -> Tuple[float, float]:
        px, py = self.pt_pdf(x, y)
        return px, self.H - py

    @staticmethod
    def _rgb(hex_color: str) -> Tuple[float, float, float]:
        h = hex_color.lstrip("#")
        return int(h[0:2], 16) / 255.0, int(h[2:4], 16) / 255.0, int(h[4:6], 16) / 255.0

    @staticmethod
    def _pdf_esc(text: str) -> str:
        return text.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")

    @staticmethod
    def _svg_esc(text: str) -> str:
        return text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")

    def polygon(self, pts: List[Tuple[float, float]], fill: str, alpha: float = 0.15, stroke: str | None = None, lw: float = 0.8) -> None:
        # Note: PDF 1.4 without ExtGState alpha blends with white visually via tinting
        r, g, b = self._rgb(fill)
        tr = 1.0 - alpha * (1.0 - r)
        tg = 1.0 - alpha * (1.0 - g)
        tb = 1.0 - alpha * (1.0 - b)
        ppts = [self.pt_pdf(x, y) for x, y in pts]
        spts = [self.pt_svg(x, y) for x, y in pts]
        pts_str = " ".join(f"{x:.2f},{y:.2f}" for x, y in spts)
        st_attr = f'stroke="{stroke}" stroke-width="{lw}"' if stroke else 'stroke="none"'
        self.svg_cmds.append(
            f'<polygon points="{pts_str}" fill="rgb({int(tr*255)},{int(tg*255)},{int(tb*255)})" {st_attr}/>'
        )
        cmd = [f"{tr:.3f} {tg:.3f} {tb:.3f} rg"]
        if stroke:
            sr, sg, sb = self._rgb(stroke)
            cmd.append(f"{sr:.3f} {sg:.3f} {sb:.3f} RG {lw:.2f} w")
        cmd.append(f"{ppts[0][0]:.2f} {ppts[0][1]:.2f} m")
        for x, y in ppts[1:]:
            cmd.append(f"{x:.2f} {y:.2f} l")
        cmd.append("h B" if stroke else "h f")
        self.pdf_cmds.append(" ".join(cmd))

    def line(self, p1: Tuple[float, float], p2: Tuple[float, float], color: str = "#334155", lw: float = 1.1, dash: Tuple[float, float] | None = None) -> None:
        x1, y1 = self.pt_pdf(*p1)
        x2, y2 = self.pt_pdf(*p2)
        sx1, sy1 = self.pt_svg(*p1)
        sx2, sy2 = self.pt_svg(*p2)
        d_svg = f' stroke-dasharray="{dash[0]},{dash[1]}"' if dash else ""
        self.svg_cmds.append(
            f'<line x1="{sx1:.2f}" y1="{sy1:.2f}" x2="{sx2:.2f}" y2="{sy2:.2f}" stroke="{color}" stroke-width="{lw}" stroke-linecap="round"{d_svg}/>'
        )
        r, g, b = self._rgb(color)
        d_pdf = f"[{dash[0]:.1f} {dash[1]:.1f}] 0 d " if dash else "[] 0 d "
        self.pdf_cmds.append(f"q 1 J {d_pdf}{r:.3f} {g:.3f} {b:.3f} RG {lw:.2f} w {x1:.2f} {y1:.2f} m {x2:.2f} {y2:.2f} l S Q")

    def circle(self, center: Tuple[float, float], radius_data: float, stroke: str = "#94a3b8", lw: float = 0.8, dash: Tuple[float, float] | None = (3.5, 2.5), fill: str | None = None) -> None:
        cx, cy = self.pt_pdf(*center)
        scx, scy = self.pt_svg(*center)
        rad = radius_data * self.scale
        d_svg = f' stroke-dasharray="{dash[0]},{dash[1]}"' if dash else ""
        f_svg = fill if fill else "none"
        self.svg_cmds.append(
            f'<circle cx="{scx:.2f}" cy="{scy:.2f}" r="{rad:.2f}" fill="{f_svg}" stroke="{stroke}" stroke-width="{lw}"{d_svg}/>'
        )
        # 4-segment cubic Bezier circle in PDF (kappa = 0.5522847498)
        k = 0.5522847498 * rad
        r, g, b = self._rgb(stroke)
        d_pdf = f"[{dash[0]:.1f} {dash[1]:.1f}] 0 d " if dash else "[] 0 d "
        parts = [f"q {d_pdf}{r:.3f} {g:.3f} {b:.3f} RG {lw:.2f} w"]
        if fill:
            fr, fg, fb = self._rgb(fill)
            parts.append(f"{fr:.3f} {fg:.3f} {fb:.3f} rg")
        parts.append(f"{cx+rad:.2f} {cy:.2f} m")
        parts.append(f"{cx+rad:.2f} {cy+k:.2f} {cx+k:.2f} {cy+rad:.2f} {cx:.2f} {cy+rad:.2f} c")
        parts.append(f"{cx-k:.2f} {cy+rad:.2f} {cx-rad:.2f} {cy+k:.2f} {cx-rad:.2f} {cy:.2f} c")
        parts.append(f"{cx-rad:.2f} {cy-k:.2f} {cx-k:.2f} {cy-rad:.2f} {cx:.2f} {cy-rad:.2f} c")
        parts.append(f"{cx+k:.2f} {cy-rad:.2f} {cx+rad:.2f} {cy-k:.2f} {cx+rad:.2f} {cy:.2f} c")
        parts.append("B Q" if fill else "S Q")
        self.pdf_cmds.append(" ".join(parts))

    def dot(self, p: Tuple[float, float], r_pt: float = 3.2, fill: str = "#1d4ed8", stroke: str = "#ffffff", lw: float = 0.9) -> None:
        cx, cy = self.pt_pdf(*p)
        scx, scy = self.pt_svg(*p)
        self.svg_cmds.append(
            f'<circle cx="{scx:.2f}" cy="{scy:.2f}" r="{r_pt:.2f}" fill="{fill}" stroke="{stroke}" stroke-width="{lw}"/>'
        )
        k = 0.5522847498 * r_pt
        fr, fg, fb = self._rgb(fill)
        sr, sg, sb = self._rgb(stroke)
        self.pdf_cmds.append(
            f"q {fr:.3f} {fg:.3f} {fb:.3f} rg {sr:.3f} {sg:.3f} {sb:.3f} RG {lw:.2f} w "
            f"{cx+r_pt:.2f} {cy:.2f} m "
            f"{cx+r_pt:.2f} {cy+k:.2f} {cx+k:.2f} {cy+r_pt:.2f} {cx:.2f} {cy+r_pt:.2f} c "
            f"{cx-k:.2f} {cy+r_pt:.2f} {cx-r_pt:.2f} {cy+k:.2f} {cx-r_pt:.2f} {cy:.2f} c "
            f"{cx-r_pt:.2f} {cy-k:.2f} {cx-k:.2f} {cy-r_pt:.2f} {cx:.2f} {cy-r_pt:.2f} c "
            f"{cx+k:.2f} {cy-r_pt:.2f} {cx+r_pt:.2f} {cy-k:.2f} {cx+r_pt:.2f} {cy:.2f} c B Q"
        )

    def text(self, p: Tuple[float, float], label: str, dx_pt: float = 0.0, dy_pt: float = 0.0, size: float = 8.5, color: str = "#0f172a", bold: bool = False, align: str = "middle") -> None:
        cx, cy = self.pt_pdf(*p)
        scx, scy = self.pt_svg(*p)
        px, py = cx + dx_pt, cy + dy_pt
        sx, sy = scx + dx_pt, scy - dy_pt
        anchor = {"left": "start", "middle": "middle", "right": "end"}[align]
        weight = "bold" if bold else "normal"
        self.svg_cmds.append(
            f'<text x="{sx:.2f}" y="{sy:.2f}" font-family="Helvetica, Arial, sans-serif" font-size="{size}" font-weight="{weight}" fill="{color}" text-anchor="{anchor}" dominant-baseline="central">{self._svg_esc(label)}</text>'
        )
        # Approximate text width for PDF alignment
        est_w = len(label) * size * 0.52
        if align == "middle":
            px -= est_w / 2.0
        elif align == "right":
            px -= est_w
        py -= size * 0.32
        r, g, b = self._rgb(color)
        font = "/F2" if bold else "/F1"
        self.pdf_cmds.append(
            f"q BT {font} {size:.1f} Tf {r:.3f} {g:.3f} {b:.3f} rg {px:.2f} {py:.2f} Td ({self._pdf_esc(label)}) Tj ET Q"
        )

    def title(self, text: str) -> None:
        sx = self.W / 2.0
        sy = 14.0
        self.svg_cmds.append(
            f'<text x="{sx:.2f}" y="{sy:.2f}" font-family="Helvetica, Arial, sans-serif" font-size="10.5" font-weight="bold" fill="#0f172a" text-anchor="middle">{self._svg_esc(text)}</text>'
        )
        est_w = len(text) * 10.5 * 0.50
        px = sx - est_w / 2.0
        py = self.H - 16.0
        self.pdf_cmds.append(
            f"q BT /F2 10.5 Tf 0.059 0.090 0.165 rg {px:.2f} {py:.2f} Td ({self._pdf_esc(text)}) Tj ET Q"
        )

    def save(self, stem: str) -> Tuple[Path, Path]:
        svg_path = OUT_DIR / f"{stem}.svg"
        pdf_path = OUT_DIR / f"{stem}.pdf"
        svg_body = (
            f'<?xml version="1.0" encoding="UTF-8"?>\n'
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.W:.1f}" height="{self.H:.1f}" viewBox="0 0 {self.W:.1f} {self.H:.1f}">\n'
            f'<rect width="100%" height="100%" fill="#ffffff"/>\n'
            + "\n".join(self.svg_cmds)
            + "\n</svg>\n"
        )
        svg_path.write_text(svg_body, encoding="utf-8")

        # Write crisp standalone PDF 1.4
        stream = ("\n".join(self.pdf_cmds) + "\n").encode("latin-1", errors="replace")
        objs: List[bytes] = []
        objs.append(b"1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n")
        objs.append(b"2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n")
        objs.append(
            f"3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {self.W:.2f} {self.H:.2f}] "
            f"/Resources << /Font << /F1 4 0 R /F2 5 0 R >> >> /Contents 6 0 R >>\nendobj\n".encode("ascii")
        )
        objs.append(b"4 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>\nendobj\n")
        objs.append(b"5 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold >>\nendobj\n")
        objs.append(
            f"6 0 obj\n<< /Length {len(stream)} >>\nstream\n".encode("ascii") + stream + b"endstream\nendobj\n"
        )

        out = bytearray(b"%PDF-1.4\n")
        offsets = [0]
        for obj in objs:
            offsets.append(len(out))
            out.extend(obj)
        xref_pos = len(out)
        out.extend(f"xref\n0 {len(objs)+1}\n".encode("ascii"))
        out.extend(b"0000000000 65535 f \n")
        for off in offsets[1:]:
            out.extend(f"{off:010d} 00000 n \n".encode("ascii"))
        out.extend(
            f"trailer\n<< /Size {len(objs)+1} /Root 1 0 R >>\nstartxref\n{xref_pos}\n%%EOF\n".encode("ascii")
        )
        pdf_path.write_bytes(bytes(out))
        return pdf_path, svg_path


def evec(ang: float) -> Tuple[float, float]:
    return math.cos(ang), math.sin(ang)


def add(a: Tuple[float, float], b: Tuple[float, float]) -> Tuple[float, float]:
    return a[0] + b[0], a[1] + b[1]


def sub(a: Tuple[float, float], b: Tuple[float, float]) -> Tuple[float, float]:
    return a[0] - b[0], a[1] - b[1]


def rot(v: Tuple[float, float], ang: float) -> Tuple[float, float]:
    c, s = math.cos(ang), math.sin(ang)
    return v[0] * c - v[1] * s, v[0] * s + v[1] * c


# ---------------------------------------------------------------------------
# Figure 1: Anchored k = 5 Boundary Strip & Single Break Pentagon (h = 2)
# ---------------------------------------------------------------------------
def make_fig1() -> None:
    # Build an exact, geometrically valid k=5 boundary strip with break at h=2:
    # tau = (0, 4, 30, 4, 0, 0, 0) deg -> sum = 38 deg < 60 deg (nonconcave),
    # tau_2 + 2*tau_3 + tau_4 = 68 deg >= 60 deg (satisfies Lemma A.11!),
    # |s_2 - r_3| = 1.0326 >= 1, and p_{-1} at 120 deg gives |p_{-1} - p_0| = |p_{-1} - q_0| = 1!
    taus_deg = [0.0, 4.0, 30.0, 4.0, 0.0, 0.0, 0.0]
    assert sum(taus_deg) < 60.0
    assert taus_deg[1] + 2.0 * taus_deg[2] + taus_deg[3] >= 60.0
    phis = [0.0]
    for td in taus_deg:
        phis.append(phis[-1] - math.radians(td))
    p = [(0.0, 0.0)]
    for ang in phis:
        p.append(add(p[-1], evec(ang)))
    p_m1 = evec(math.radians(120.0))  # exact equilateral triangle p_{-1} p_0 q_0!

    q = [add(p[j], evec(phis[j] + math.pi / 3.0)) for j in range(8)]
    t = {}
    for j in [1, 3, 4]:
        t[j] = add(q[j], sub(q[j + 1], p[j + 1]))
    s2 = add(q[2], rot(sub(t[1], q[2]), -math.pi / 3.0))
    r3 = add(q[3], rot(sub(t[3], q[3]), math.pi / 3.0))

    # Strict geometric validity assertions (all pairwise distances >= 1 and exact unit edges!)
    assert abs(math.hypot(p_m1[0] - p[0][0], p_m1[1] - p[0][1]) - 1.0) < 1e-12
    assert abs(math.hypot(p_m1[0] - q[0][0], p_m1[1] - q[0][1]) - 1.0) < 1e-12
    d_s2_r3 = math.hypot(s2[0] - r3[0], s2[1] - r3[1])
    assert d_s2_r3 > 1.0, f"|s2 - r3| = {d_s2_r3} <= 1"
    all_pts = [p_m1] + p + q + list(t.values()) + [s2, r3]
    for i in range(len(all_pts)):
        for j in range(i + 1, len(all_pts)):
            dij = math.hypot(all_pts[i][0] - all_pts[j][0], all_pts[i][1] - all_pts[j][1])
            assert dij >= 1.0 - 1e-9, f"Invalid penny packing in Fig 1: pair ({i},{j}) dist={dij}"

    c = VectorCanvas(540, 275, (-1.15, 7.65), (-3.55, 2.75), margin=26)
    c.title("Fig. 1: Anchored k = 5 Boundary Strip (p-1..p8, q0..q7) & Break Pentagon at h = 2")

    c.polygon([p[3], q[3], r3, s2, q[2]], fill="#f59e0b", alpha=0.22, stroke="#d97706", lw=1.0)
    for j in range(8):
        c.polygon([p[j], p[j + 1], q[j]], fill="#3b82f6", alpha=0.08)

    c.line(p_m1, p[0], "#1e293b", 1.3)
    c.line(p_m1, q[0], "#64748b", 1.0)
    for j in range(8):
        c.line(p[j], p[j + 1], "#0f172a", 1.5)
        c.line(p[j], q[j], "#334155", 1.0)
        c.line(p[j + 1], q[j], "#334155", 1.0)
    for j in range(1, 8):
        if taus_deg[j - 1] == 0.0:
            c.line(q[j - 1], q[j], "#2563eb", 1.1)
    for j, tv in t.items():
        c.line(q[j], tv, "#059669", 1.1)
        c.line(q[j + 1], tv, "#059669", 1.1)
    c.line(q[2], s2, "#dc2626", 1.3)
    c.line(t[1], s2, "#dc2626", 1.0, dash=(3, 2))
    c.line(q[3], r3, "#dc2626", 1.3)
    c.line(t[3], r3, "#dc2626", 1.0, dash=(3, 2))
    c.line(s2, r3, "#dc2626", 1.2, dash=(4, 2))

    c.dot(p_m1, 3.0, "#475569")
    c.text(p_m1, "p-1", -13, 0, 8.2, "#334155")
    for j in range(9):
        col = "#dc2626" if j == 0 else "#1e293b"
        c.dot(p[j], 3.3 if j == 0 else 2.9, col)
        c.text(p[j], f"p{j}", -4 if j >= 5 else 0, -11, 8.2, col, bold=(j == 0))
    for j in range(8):
        c.dot(q[j], 2.9, "#2563eb")
        dx = -9 if j == 0 else (10 if j in (3, 7) else (-8 if j == 2 else 0))
        dy = 10 if j not in (2, 3) else 8
        c.text(q[j], f"q{j}", dx, dy, 8.2, "#1d4ed8")
    for j, tv in t.items():
        c.dot(tv, 3.1, "#059669")
        c.text(tv, f"t{j}", 0, 10, 8.4, "#047857", bold=True)
    c.dot(s2, 3.4, "#dc2626")
    c.text(s2, "s2", -10, 10, 8.5, "#b91c1c", bold=True)
    c.dot(r3, 3.4, "#dc2626")
    c.text(r3, "r3", 10, 10, 8.5, "#b91c1c", bold=True)

    c.text((1.8, -2.95), f"Valid break at h = 2: tau = (0,4,30,4,0,0,0) deg, |s2-r3| = {d_s2_r3:.3f} > 1; red dot p0: deg(p0) = 3", 0, 0, 7.8, "#475569")
    c.save("fig1_strip_break")


# ---------------------------------------------------------------------------
# Figure 2: Rigid h = 3 Closed-Form Geometry (Lemma 3.4 / Lemma D1)
# ---------------------------------------------------------------------------
def make_fig2() -> None:
    s3 = math.sqrt(3.0)
    tau5 = math.radians(20.0)
    p3 = (-1.0, 0.0)
    p4 = (0.0, 0.0)
    q3 = (-0.5, s3 / 2.0)
    s3_pt = (0.0, s3)
    Lstar = (0.5, 1.5 * s3)
    lo, hi = 0.0, math.pi / 3.0 - tau5
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        q4_m = evec(math.pi / 3.0 - mid)
        r4_m = add(q4_m, evec(2 * math.pi / 3.0 - mid - tau5))
        if math.hypot(r4_m[0] - s3_pt[0], r4_m[1] - s3_pt[1]) < 1.0:
            lo = mid
        else:
            hi = mid
    tau4 = 0.5 * (lo + hi)
    p5 = evec(-tau4)
    q4 = evec(math.pi / 3.0 - tau4)
    p6 = add(p5, evec(-(tau4 + tau5)))
    q5 = add(p5, evec(math.pi / 3.0 - tau4 - tau5))
    t4 = add(q4, evec(math.pi / 3.0 - tau4 - tau5))
    r4 = add(q4, evec(2 * math.pi / 3.0 - tau4 - tau5))
    w1 = add(s3_pt, (1.0, 0.0))
    assert abs(math.hypot(r4[0] - s3_pt[0], r4[1] - s3_pt[1]) - 1.0) < 1e-12
    assert abs(math.hypot(r4[0] - q4[0], r4[1] - q4[1]) - 1.0) < 1e-12
    assert abs(math.hypot(r4[0] - t4[0], r4[1] - t4[1]) - 1.0) < 1e-12
    d_r4_Lstar = math.hypot(r4[0] - Lstar[0], r4[1] - Lstar[1])
    d_w1_r4 = math.hypot(w1[0] - r4[0], w1[1] - r4[1])
    assert d_r4_Lstar > 1.0 and d_w1_r4 < 1.0

    c = VectorCanvas(480, 325, (-1.65, 2.85), (-1.70, 3.95), margin=26)
    c.title("Fig. 2: Rigid h = 3 Closed-Form Geometry (Lemma 3.4 / D1, tau5 = 20 deg)")

    c.circle(Lstar, 1.0, stroke="#059669", lw=0.85, dash=(4, 2.5))
    c.circle(r4, 1.0, stroke="#dc2626", lw=0.85, dash=(4, 2.5))

    t2 = (-1.0, s3)
    L_m13 = (-0.5, 1.5 * s3)
    for u, v in [(p3, p4), (p3, q3), (p4, q3), (q3, t2), (q3, s3_pt), (t2, s3_pt),
                 (t2, L_m13), (s3_pt, L_m13), (s3_pt, Lstar), (L_m13, Lstar)]:
        c.line(u, v, "#475569", 1.1)
    for u, v in [(p4, p5), (p4, q4), (p5, q4), (p5, p6), (p5, q5), (p6, q5),
                 (q4, t4), (q5, t4), (q4, r4), (t4, r4), (s3_pt, r4)]:
        c.line(u, v, "#1e293b", 1.25)

    c.line(r4, Lstar, "#059669", 1.2, dash=(2.5, 2.0))
    c.line(Lstar, w1, "#9333ea", 1.0, dash=(2.5, 2.0))
    c.line(w1, r4, "#dc2626", 1.3, dash=(2.0, 1.5))

    for pt, lbl, col, dx, dy in [
        (p3, "p3", "#334155", -10, -10),
        (p4, "p4", "#334155", 0, -11),
        (p5, "p5", "#334155", -2, -11),
        (p6, "p6", "#334155", 12, -2),
        (q3, "q3", "#2563eb", -12, 0),
        (q4, "q4", "#2563eb", -11, -3),
        (q5, "q5", "#2563eb", 12, 0),
        (t2, "t2", "#475569", -11, 2),
        (s3_pt, "s3", "#0f172a", -13, -7),
        (L_m13, "L(1-L,3)", "#475569", -26, 8),
        (Lstar, "L*", "#059669", 0, 11),
        (t4, "t4", "#059669", 12, 3),
        (r4, "r4", "#dc2626", 13, -4),
        (w1, "w1", "#9333ea", 13, 8),
    ]:
        c.dot(pt, 3.2, col)
        c.text(pt, lbl, dx, dy, 8.2, col, bold=(lbl in ("L*", "r4", "s3", "w1")))

    c.text((0.60, -1.48), f"|r4 - L*| = {d_r4_Lstar:.3f} > 1 (Part 1);   |w1 - r4| = {d_w1_r4:.3f} < 1 (Part 3)", 0, 0, 8.0, "#334155")
    c.save("fig2_lemma_D1")


# ---------------------------------------------------------------------------
# Figure 3: Rigid h = 2 Q(sqrt3, sqrt11) Frame & Lemma 4.2 (D2) Collision
# ---------------------------------------------------------------------------
def make_fig3() -> None:
    s3 = math.sqrt(3.0)
    s33 = math.sqrt(33.0)
    tau3 = math.acos(5.0 / 6.0)
    p3 = (0.0, 0.0)
    p4 = (1.0, 0.0)
    q3 = (0.5, s3 / 2.0)
    q4 = (1.5, s3 / 2.0)
    r3 = (0.0, s3)
    t3 = (1.0, s3)
    Lm13 = (0.5, 1.5 * s3)
    L03 = (1.5, 1.5 * s3)
    Lm23 = (-0.5, 1.5 * s3)
    p2 = (-math.cos(tau3), -math.sin(tau3))
    q2 = (math.cos(math.pi / 3.0 + tau3) - math.cos(tau3), math.sin(math.pi / 3.0 + tau3) - math.sin(tau3))
    s2 = (-s33 / 6.0, 5.0 * s3 / 6.0)
    t1 = add(s2, (-math.cos(tau3), -math.sin(tau3)))
    dx, dy = r3[0] - s2[0], r3[1] - s2[1]
    wstar = (s2[0] + dx / 2.0 - s3 * dy / 2.0, s2[1] + s3 * dx / 2.0 + dy / 2.0)
    x1_b = add(s2, rot(sub(wstar, s2), math.pi / 3.0))
    d_coll = math.hypot(Lm23[0] - wstar[0], Lm23[1] - wstar[1])
    assert abs(d_coll - math.sqrt(2.0 - s33 / 3.0)) < 1e-12

    c = VectorCanvas(520, 330, (-2.45, 2.35), (-1.20, 3.65), margin=26)
    c.title("Fig. 3: Rigid h = 2 Q(sqrt3, sqrt11) Frame & Lemma 4.2(1) Collision")

    c.circle(wstar, 1.0, stroke="#dc2626", lw=0.85, dash=(4, 2.5))
    c.polygon([s2, r3, wstar], fill="#f59e0b", alpha=0.22, stroke="#d97706", lw=1.0)

    for u, v in [(p3, p4), (p3, q3), (p4, q3), (p4, q4), (q3, q4), (q3, r3), (q3, t3), (q4, t3),
                 (r3, t3), (r3, Lm13), (t3, Lm13), (t3, L03), (Lm13, L03)]:
        c.line(u, v, "#1e293b", 1.2)
    for u, v in [(p2, p3), (p2, q2), (p3, q2), (q2, s2), (q2, t1), (t1, s2), (s2, r3), (s2, wstar), (r3, wstar), (s2, x1_b), (wstar, x1_b)]:
        c.line(u, v, "#2563eb", 1.15)
    c.line(Lm13, Lm23, "#dc2626", 1.1, dash=(3, 2))
    c.line(r3, Lm23, "#dc2626", 1.1, dash=(3, 2))
    c.line(Lm23, wstar, "#dc2626", 1.6)

    for pt, lbl, col, dx_, dy_ in [
        (p2, "p2", "#2563eb", -12, -4),
        (p3, "p3", "#1e293b", 0, -11),
        (p4, "p4", "#1e293b", 0, -11),
        (q2, "q2", "#2563eb", -12, -2),
        (q3, "q3", "#1e293b", 11, -3),
        (q4, "q4", "#1e293b", 11, -2),
        (t1, "t1", "#2563eb", -12, 4),
        (s2, "s2", "#1d4ed8", -13, -3),
        (r3, "r3", "#1e293b", 13, -7),
        (t3, "t3", "#1e293b", 12, 0),
        (Lm13, "L(-1,3)", "#059669", 18, 9),
        (L03, "L(0,3)", "#059669", 16, 8),
        (wstar, "w*", "#d97706", -13, -5),
        (x1_b, "x1 (Y2b)", "#7c3aed", -24, 9),
        (Lm23, "L(-2,3) [forbidden]", "#dc2626", 4, 14),
    ]:
        c.dot(pt, 3.2, col)
        c.text(pt, lbl, dx_, dy_, 8.1, col, bold=(lbl in ("w*", "L(-1,3)", "L(-2,3) [forbidden]", "s2", "r3")))

    c.text((-0.05, -1.00), f"Exact collision: |L(-2,3) - w*|^2 = 2 - sqrt(11/3)  =>  |L(-2,3) - w*| = {d_coll:.4f} < 1  (deg L(-1,3) <= 5)", 0, 0, 7.8, "#991b1b")
    c.save("fig3_lemma_D2")


# ---------------------------------------------------------------------------
# Figure 4: Exact Parity-Graded Pach-Toth B_16 Strip (3 blocks) + Pfender G_11
# ---------------------------------------------------------------------------
def make_fig4() -> None:
    M = 1940987
    K = 3 * M
    D = 12916956.0
    s3 = math.sqrt(3.0)
    sM = math.sqrt(float(M))
    sK = math.sqrt(float(K))

    v0_int = [
        (0, 0, 12916956, 0), (0, 0, 25833912, 0), (0, 0, 38750868, 0),
        (6458478, 0, 6458478, 0), (6458478, 0, 19375434, 0), (6458478, 0, 32292390, 0), (6458478, 0, 45209346, 0),
        (11458590, 0, 54792894, 0), (13750308, 0, 42500952, 0), (18750420, 0, 52084500, 0),
        (13910568, 0, 5961672, 0), (9936120, 0, -4968060, 0), (17388210, 0, -5464866, 0),
        (15845866, 7352, -366254, 2224), (19166344, 7012, -602044, -2564), (17624000, 14364, 4496568, -340),
    ]
    v0 = [((xb * s3 + xc * sM) / D, (ya + yd * sK) / D) for xb, xc, ya, yd in v0_int]
    a00 = (11896983.0 + 85.0 * sK) / D
    a01 = (-281605.0 * s3 + 3591.0 * sM) / D
    p1x = 18750420.0 * s3 / D
    p1y = 52084500.0 / D

    def glide(pt: Tuple[float, float]) -> Tuple[float, float]:
        return a00 * pt[0] + a01 * pt[1] + p1x, a01 * pt[0] - a00 * pt[1] + p1y

    blocks = [v0]
    for _ in range(2):
        blocks.append([glide(p) for p in blocks[-1]])

    s11 = math.sqrt(11.0)
    s33 = math.sqrt(33.0)
    g11_int = [
        (0, 0, 0, 6), (-3, -1, 1, 3), (0, -2, 2, 6), (-3, -3, 3, 3), (-6, -2, 2, 0),
        (-6, 0, 0, 0), (3, 1, 1, 3), (0, 2, 2, 6), (3, 3, 3, 3), (6, 2, 2, 0), (6, 0, 0, 0),
    ]
    g11 = [((xa + xd * s33) / 12.0 + 12.7, (yb * s3 + yc * s11) / 12.0 + 1.0) for xa, xd, yb, yc in g11_int]

    c = VectorCanvas(550, 255, (-0.5, 14.9), (-1.15, 6.2), margin=24)
    c.title("Fig. 4: Exact Parity-Graded Q(sqrt3, sqrt1940987) B16 Glide Strip (5/16) & Pfender G11")

    colors = ["#1d4ed8", "#059669", "#7c3aed"]
    for b_idx, blk in enumerate(blocks):
        for i in range(16):
            for j in range(i + 1, 16):
                if abs(math.hypot(blk[i][0] - blk[j][0], blk[i][1] - blk[j][1]) - 1.0) < 1e-6:
                    c.line(blk[i], blk[j], colors[b_idx], 1.1)
        if b_idx > 0:
            prev = blocks[b_idx - 1]
            for u, v in [(9, 0), (9, 3), (15, 2), (15, 6)]:
                c.line(prev[u], blk[v], "#dc2626", 1.35)
    for b_idx, blk in enumerate(blocks):
        for i, p in enumerate(blk):
            is_port = i in (9, 15)
            c.dot(p, 3.0 if is_port else 2.2, "#dc2626" if is_port else colors[b_idx], lw=0.7)

    c.text((1.4, -0.80), "B0 (normal)", 0, 0, 8.2, colors[0], bold=True)
    c.text((4.6, -0.80), "B1 = T(B0) (reflected)", 0, 0, 8.2, colors[1], bold=True)
    c.text((7.8, -0.80), "B2 = B0 + tau", 0, 0, 8.2, colors[2], bold=True)

    c.line((10.45, -0.85), (10.45, 5.7), "#cbd5e1", 0.9, dash=(4, 3))

    for i in range(11):
        for j in range(i + 1, 11):
            if abs(math.hypot(g11[i][0] - g11[j][0], g11[i][1] - g11[j][1]) - 1.0) < 1e-6:
                c.line(g11[i], g11[j], "#334155", 1.2)
    for i, p in enumerate(g11):
        c.dot(p, 2.9, "#0f172a" if i == 0 else "#d97706")
    c.text((12.7, -0.80), "Pfender G11 (chi >= 4, g(11) <= 4)", 0, 0, 8.1, "#b45309", bold=True)

    c.save("fig4_pach_toth_g11")


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print(f"Generated 4 exact vector PDF + SVG figures under {OUT_DIR}")


if __name__ == "__main__":
    main()
