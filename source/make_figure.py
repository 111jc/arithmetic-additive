"""Regenerate the vector figure. Requires ReportLab and the adjacent check.py."""
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

from check import direct_board, original_colors


def draw():
    target = Path(__file__).with_name("atlas.pdf")
    font_dir = Path(reportlab.__file__).parent / "fonts"
    for face, file in (("Vera","Vera.ttf"),("VeraBold","VeraBd.ttf"),("VeraItalic","VeraIt.ttf")):
        pdfmetrics.registerFont(TTFont(face, str(font_dir / file)))
    plot = canvas.Canvas(str(target), pagesize=(474, 174), invariant=1, initialFontName="Vera")
    plot.setTitle("Nimbers and losing positions on the compressed board")
    plot.setAuthor("Jiacong Liang")
    width, height, step = 41, 29, 4.15
    board = direct_board(width - 1, 2 * (height - 1), ((1, 2), (3, 4), (4, 6)))
    colors = original_colors(width - 1, 2 * (height - 1))
    palette = ["#233a52", "#568a99", "#a5c5be", "#edf0dc"]
    paths = {1: "#77365b", 2: "#278063", 3: "#2769ac",
             4: "#adb3b4", 5: "#adb3b4", 6: "#adb3b4"}
    panels = (28, 266)
    bottom = 33

    def label(x, y, s, size=8, font="Vera", color="#273840"):
        plot.setFillColor(HexColor(color))
        plot.setFont(font, size)
        plot.drawString(x, y, s)

    for index, left in enumerate(panels):
        label(left - 16, 160, "(a)" if index == 0 else "(b)", 10, "VeraBold")
        for x in range(width):
            for t in range(height):
                X, T = left + step*x, bottom + step*t
                if index == 0:
                    plot.setFillColor(HexColor(palette[board[x][2*t]]))
                    plot.rect(X, T, step + 0.05, step + 0.05, stroke=0, fill=1)
                elif (c := colors[x][2*t]):
                    plot.setFillColor(HexColor(paths[c]))
                    if c in (1, 2, 3):
                        plot.circle(X+step/2, T+step/2, step*0.48, stroke=0, fill=1)
                    else:
                        plot.rect(X+0.6, T+0.6, step-1.2, step-1.2, stroke=0, fill=1)
        plot.setStrokeColor(HexColor("#5b6771"))
        plot.setLineWidth(0.45)
        plot.rect(left, bottom, step*width, step*height, stroke=1, fill=0)
        for x in (0, 10, 20, 30, 40):
            X = left + step*(x+0.5)
            plot.line(X,bottom,X,bottom-2)
            label(X-3,bottom-11,str(x),7)
        for t in (0, 10, 20, 28):
            T = bottom + step*(t+0.5)
            plot.line(left-2,T,left,T)
            label(left-13,T-2.5,str(t),7)
        label(left+step*width+4,bottom-1,"x",9,"VeraItalic")
        label(left-8,bottom+step*height+3,"t",9,"VeraItalic")
    for val, color in enumerate(palette):
        x = panels[0] + (val * 37)
        plot.setFillColor(HexColor(color))
        plot.setStrokeColor(HexColor("#586466"))
        plot.setLineWidth(0.35)
        plot.rect(x, 4, 8, 8, stroke=1, fill=1)
        label(x+11,4,str(val),8)
    for j,(name,color) in enumerate((("P",paths[1]),("G",paths[2]),("B",paths[3]),("L, H",paths[4]))):
        x = panels[1] + j*39
        plot.setFillColor(HexColor(color))
        if j<3:
            plot.circle(x+4,8,3.7,stroke=0,fill=1)
        else:
            plot.rect(x,4,8,8,stroke=0,fill=1)
        label(x+11,4,name,8)
    plot.showPage()
    plot.save()


if __name__ == "__main__":
    draw()
