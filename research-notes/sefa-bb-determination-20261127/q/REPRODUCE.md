# Reproduction

The commands below use only the included Q inputs, Python 3 and Node.js. Run them from the package root. The rebuild overwrites generated outputs in the three supplied subdirectories; use a private copy when comparing against the hashes. The fresh audit used Python 3.14.7 and Node.js 24.22.3 on Windows. No Q contradiction is required as a test fixture.

    python replay.py

The driver runs the complete historical baseline verification, the VM quotient and reassembly, the final nine-cell quotient, the independent closure reconstruction and the five corruption tests. For just the final certificate, run:

    python b-champion-radius4/verify.py
    python b-champion-radius4/check_corruptions.py

The latter runs can be repeated without regenerating the machine. The former rewrites its own computed receipt and windows. The literal file uses LF and has a byte-level SHA-256; preserve the table bytes on checkout. The historical baseline full run includes billions of physical steps. The numerical detector is archived as ancillary evidence; it is outside the main Q replay. The two initial MD papers and detector manifest give its external import paths.

Typesetting and rasterization:

    pdflatex -interaction=nonstopmode -halt-on-error Q75239.tex
    pdflatex -interaction=nonstopmode -halt-on-error Q75239.tex
    pdftoppm -r 40 -png Q75239.pdf qa/page

The initial rendering used MiKTeX. A page contact sheet is in qa/contact.png. SHA256SUMS pins this release layout and source bytes. It excludes generated TeX auxiliary files, raw page rasterizations and itself.
To repeat the independent intermediate reconstruction:

    python -B b-bb100000-root-review-20261127/verify_q91384.py --packet b-bb100000-20261127 --source q105611-b-sh-20261127 --node node --output qa/q91384-fresh.json

That checker compares all supplied pins and performs its work in a temporary directory.
