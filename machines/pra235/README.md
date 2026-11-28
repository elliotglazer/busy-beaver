# Reproduce PRA235

The complete proof and binary table are in `pra235/`. The two candidate-specific checkers are standard-library Python. From the packet root run

```
python -B pra235/check.py
python -B pra235/binding.py
```

To rerun the unchanged logical and predecessor applications, execute these additional commands from the same directory.

```
python -B pra243/check_seeds.py
node pra243/register_check.cjs
python -B pra241/check.py
python -B pra241/negative.py
python -B pra236/check.py
python -B pra236/binding.py
```

To regenerate the PDF, run `pdflatex -interaction=batchmode -halt-on-error pra235.tex` twice in `pra235/`. The optional full-page raster audit runs there with `python -B visual_check.py` and uses Poppler and Pillow. MANIFEST.json gives raw sizes and SHA-256 digests. FINDINGS.md covers the bounded optimization search and the initial startup discrepancy.
