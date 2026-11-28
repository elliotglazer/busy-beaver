# Ordinary consistency of Z₂ in 245 working states

The two-symbol table has 245 working states and one halt state. Its blank-tape run searches for a contradiction in the ordinary-consistency construction for second-order arithmetic. The two proof translations relating the native calculus and Z₂ remain paper arguments. The executable checks cover the construction and simulation below.

The previous table had 246 working states. Moving a subtree between adjacent decoder roots preserves the 218 gate21 operations and allows one more state to be removed. The SAT solver found the 245-state quotient and reported UNSAT at 244 for this layout and its covered-transition equivalence constraints. The optimization over other layouts remains open.

Run the following from this directory with Python 3 and its standard library.

```sh
python -B replay.py
```

The script checks the archive digest and enclosed manifest, compares the published table with the archived copy, and replays 9,234 windows at 4,054 sites. It checks 505 transition arms, 44,269 startup steps and 52 assignments of bound labels. A changed first write must fail. The script also replays the 104-node native irreflexivity derivation and compares the new receipt with the published one.

The archive contains the explicit decoder forest, projection, source and donor dependencies, and replay code. The table SHA-256 is `da8c7994297749e57ed9e5ed12824bcc788863081d41d202a6271ba26b6e1582`.
