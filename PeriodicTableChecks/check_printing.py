#!/usr/bin/env python3
"""Optional. Compare page 18 of Eureka 65. Requires Poppler pdftotext on PATH.
Usage: python3 check_printing.py /path/to/eureka_65.pdf
"""
import csv, re, subprocess, sys
from pathlib import Path
from itertools import groupby

rows = list(csv.DictReader(Path(__file__).with_name("atoms.tsv").open(encoding="utf8"), delimiter="\t"))
source = subprocess.check_output(["pdftotext", "-f", "18", "-l", "18", "-layout",
                                 str(Path(sys.argv[1]).resolve()), "-"], text=True)
data = re.findall(r"(\d+\.\d+)\s+(\d+)\s+([A-Z][a-z]?)\s+([A-Za-z0-9.]+)", source)
z = {int(r["Z"]): r for r in rows[:92]}
if len(data)!=92 or {int(x[1]) for x in data}!=set(range(1,93)):
    raise SystemExit("Expected 92 rows on page 18. Check the printing and the PDF text layer.")
changes = []
for ppm,n,sym,entry in data:
    num = int(n)
    r = z[num]
    if (r["symbol"],r["printed_ppm"]) != (sym,ppm):
        raise SystemExit(f"Abundance or element mismatch at {num}")
    want = r["word"]
    if num < 92:
        parent = z[num+1]
        parts = [rows[int(k)] for k in parent["children"].split(",")]
        literal = "".join(str(sum(1 for _ in g))+x for x,g in groupby(parent["word"]))
        if literal!="".join(p["word"] for p in parts) or parts.count(r)!=1:
            raise SystemExit(f"Decay mismatch at {num+1}")
        want = ".".join(p["word"] if p==r else p["symbol"] for p in parts)
    if want!=entry:
        changes.append((num,sym,entry,want))
print("All 92 abundances, symbols and atomic numbers match, including trailing zeros.")
print("Third-column discrepancies (number, symbol, Eureka 65, verified):")
for change in sorted(changes,reverse=True):
    print(*change)
if sorted(x[0] for x in changes)!=[31,34,64,72]:
    raise SystemExit("Unexpected list of discrepancies")
