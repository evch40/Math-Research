"""Build one offline HTML file from the same checked HTML, CSS and JS sources."""
from pathlib import Path
import re

base = Path(__file__).resolve().parent
html = (base / "index.html").read_text(encoding="utf-8")
styles = (base / "style.css").read_text(encoding="utf-8")
sheet = '<link rel="stylesheet" href="style.css">'
assert html.count(sheet) == 1
html = html.replace(sheet, "<style>\n" + styles + "\n</style>")
scripts = re.findall(r'<script src="([^"]+)" defer></script>', html)
assert scripts == ["thermal-model.js", "thermal-examples.js", "app.js"]
for script in scripts:
    html = html.replace('<script src="' + script + '" defer></script>', "")
snippets = []
for filename in scripts:
    source = (base / filename).read_text(encoding="utf-8")
    assert "</script" not in source.lower(), "Embedded closing tag in " + filename
    snippets.append("<script>\n" + source + "\n</script>")
assert html.count("</body>") == 1
html = html.replace("</body>", "\n".join(snippets) + "\n</body>")
(base / "thermal-telemetry-lab.html").write_text(html, encoding="utf-8")
