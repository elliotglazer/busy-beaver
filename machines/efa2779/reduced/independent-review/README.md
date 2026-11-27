# Independent EFA2779 review, preserved copy

`REVIEW.md`, `check-efa.mjs` and `receipt.json` were copied byte-for-byte from the Z agent's separate `z-efa-review-20261127` directory. The original checker imports the adjacent EFA project in that original layout. Its source SHA256 is 09620988d6ea8426f53c4ff3f075c385adaa4ddb5bf423437732d71138db2b04; the original receipt SHA256 is 64a1041f07ae67787959dc0e98d74b13daeffa987b33494680c162a368393f2a.

`check-local.mjs` changes only three relative input/import paths and the output filename to `receipt-local.json`, so it can be rerun from this copied location:

```text
node reduced/independent-review/check-local.mjs
```

Its replay passed and produced exactly the same receipt bytes as the independent review. The checker does not import `cover` or `foldPartial`; it reconstructs the full bounded neighborhoods and literal row projection directly. It shares the pinned ordinary spec, VM source generator, header compiler and loader, and the review explicitly inherits the ordinary proof calibration from the separately reviewed baseline.