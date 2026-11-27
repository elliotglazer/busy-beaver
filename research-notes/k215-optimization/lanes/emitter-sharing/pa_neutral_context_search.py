from pathlib import Path
HERE = Path(__file__).resolve().parent
program = (HERE/'pa214_context_fold.py').read_text(encoding='utf-8-sig')
for label in [28,81]:
    for flip in [False,True]:
        suffix = f'neutral{label}-' + ('flipped' if flip else 'samebit')
        body = program.replace("HERE/'unfold1305-214/candidate.native.tm'", f"HERE/'unfold1331-keep{label}-214/candidate.native.tm'")
        body = body.replace("f'context-fold-", f"f'context-{suffix}-fold-")
        body = body.replace("'pa214-context-fold-search.json'", f"'pa214-{suffix}-context-search.json'")
        if flip:
            body = body.replace('N[keep,b]=(b,-1,selector)','N[keep,b]=(1-b,-1,selector)')
        exec(compile(body, f'neutral_{label}_{flip}', 'exec'))
