"""Compare three descriptions of the game. Requires only Python 3.10+."""

from collections import Counter
import json


def table_value(x, t):
    if 6 * x <= 7 * t:
        return (0, 1, 0, 1, 2, 3, 2)[x % 7]
    if 3 * t < 2 * x:
        return t % 4
    return (0, 3, 2, 3, 2, 1, 0, 1)[(t - 2 * x) % 8]


def direct_board(max_x, max_y, moves):
    """Use the actual game coordinates, checking each legal move individually."""
    board = [bytearray(max_y + 1) for _ in range(max_x + 1)]
    for x, column in enumerate(board):
        for y in range(max_y + 1):
            seen = {board[x - a][y - b] for a, b in moves if a <= x and b <= y}
            value = 0
            while value in seen:
                value += 1
            column[y] = value
    return board


def original_colors(max_x, max_y):
    """Forward closure in physical y. Tag the lower blue ray separately."""
    purple, green, blue, lower, red, yellow = range(1, 7)
    updates = {
        purple: ((2, 4, green), (6, 8, blue)),
        green: ((5, 8, purple), (6, 8, blue)),
        blue: ((6, 8, blue),),
        lower: ((6, 8, lower),),
        red: ((2, 4, yellow),),
        yellow: ((5, 8, red),),
    }
    colors = [bytearray(max_y + 1) for _ in range(max_x + 1)]
    for y in range(max_y + 1):
        colors[0][y] = purple if y < 2 else red
    for x in range(1, max_x + 1):
        for y in range(min(max_y + 1, 2)):
            colors[x][y] = lower
    for x, col in enumerate(colors):
        for y, color in enumerate(col):
            for dx, dy, target in updates.get(color, ()):
                nx, ny = x + dx, y + dy
                if nx > max_x or ny > max_y:
                    continue
                if colors[nx][ny] not in (0, target):
                    raise ValueError(("color collision", nx, ny, target, colors[nx][ny]))
                colors[nx][ny] = target
    return colors


def compare(board, u, v, colors=None):
    hist = Counter()
    for x, column in enumerate(board):
        for y, g in enumerate(column):
            predicted = table_value(x // u, y // v)
            if predicted != g:
                raise ValueError(("nimber", u, v, x, y, g, predicted))
            if colors is not None and bool(colors[x][y]) != (g == 0):
                raise ValueError(("color", x, y, g, colors[x][y]))
            hist[g] += 1
    return [hist[i] for i in range(4)]


def index_coefficients(max_x, max_t):
    """Expand the five geometric series by their nonnegative parameters."""
    counts = [bytearray(max_t + 1) for _ in range(max_x + 1)]
    for j in range(max_t // 4 + 1):
        for x in range(6 * j + 1, max_x + 1):
            counts[x][4 * j] += 1
    for i in range(max_x // 7 + 1):
        for s in (0, 2):
            x = 7 * i + s
            if x <= max_x:
                for t in range(6 * i + s + 1, max_t + 1):
                    counts[x][t] += 1
            j = 0
            while x + 6 * j <= max_x and 6 * i + s + 4 * j <= max_t:
                counts[x + 6 * j][6 * i + s + 4 * j] += 1
                j += 1
    return counts


def run():
    max_x, max_y = 768, 1024
    raw = direct_board(max_x, max_y, ((1, 2), (3, 4), (4, 6)))
    colors = original_colors(max_x, max_y)
    hist = compare(raw, 1, 2, colors)
    coef = index_coefficients(max_x, max_y // 2)
    for x, column in enumerate(coef):
        for t, count in enumerate(column):
            if count != int(raw[x][2 * t] == 0):
                raise ValueError(("coefficient", x, t, count))

    scaled_cells = 0
    for u in range(1, 6):
        for v in range(1, 8):
            moves = ((u, v), (3 * u, 2 * v), (4 * u, 3 * v))
            other = direct_board(103, 107, moves)
            scaled_cells += sum(compare(other, u, v))

    small = direct_board(16, 12, ((1, 1), (3, 2), (4, 3)))
    return {
        "original_inclusive_maxima": [max_x, max_y],
        "direct_mex_and_forward_coloring_cells": sum(hist),
        "nimber_histogram_0_through_3": hist,
        "raw_middle_cells": sum(c in (1, 2, 3) for col in colors for c in col),
        "geometric_series_coefficients": len(coef) * len(coef[0]),
        "independent_scales": 35,
        "raw_cells_across_scale_tests": scaled_cells,
        "mismatches": 0,
        "base_rows_in_increasing_t": [
            "".join(str(col[t]) for col in small) for t in range(13)
        ],
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
