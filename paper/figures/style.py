"""Shared palette and fonts for the figures (hughes-article.cls colours)."""

# Third Party
import matplotlib

matplotlib.use('Agg')
matplotlib.rcParams.update({
    'font.family': 'DejaVu Sans',
    'mathtext.fontset': 'dejavusans',
    'savefig.dpi': 300,
    'pdf.fonttype': 42,
})

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
AMBER_BG = '#FDF6E7'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'
GREEN = '#1E6B45'
CRIMSON = '#A93226'
