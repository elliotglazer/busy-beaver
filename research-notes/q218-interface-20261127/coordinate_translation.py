"""Syntax of a finite-coordinate interpretation. Input labels are ranks in [0,n)."""
def var(name):
    return ("v",name)


def eq(a,b):
    return ("e",a,b)


def imp(a,b):
    return ("i",a,b)


F=("f",)
TOP=imp(F,F)
BIND=(0,1)
ENV=2


def conjunction(forms):
    parts=list(forms)
    if not parts:
        return TOP
    while len(parts)>1:
        new=[]
        for j in range(0,len(parts)-1,2):
            a,b=parts[j:j+2]
            new.append(imp(imp(a,imp(b,F)),F))
        if len(parts)%2:
            new.append(parts[-1])
        parts=new
    return parts[0]


def path(n,j):
    if type(n) is not int or type(j) is not int or n<1 or not 0<=j<n:
        raise ValueError("invalid coordinate")
    depth=(n-1).bit_length()
    return tuple((j>>k)&1 for k in reversed(range(depth)))


def side(term,branch):
    return ("r" if branch else "l",term)


def get(n,j,e):
    result=e
    for b in path(n,j):
        result=side(result,b)
    return result


def update(n,j,e,z):
    trail=[]
    cursor=e
    for b in path(n,j):
        trail.append((b,side(cursor,1-b)))
        cursor=side(cursor,b)
    value=z
    for b,untouched in reversed(trail):
        value=("p",untouched,value) if b else ("p",value,untouched)
    return value


def guard(n,i,e,w):
    path(n,i)
    return conjunction(eq(get(n,j,e),get(n,j,w)) for j in range(n) if j!=i)


def translate(form,n,e=None,parity=0):
    if e is None:
        e=var(ENV)
    t=form[0]
    if t=="f":
        return F
    if t in ("eq","rho"):
        return ("e" if t=="eq" else "m",get(n,form[1],e),get(n,form[2],e))
    if t=="i":
        return imp(translate(form[1],n,e,parity),translate(form[2],n,e,parity))
    if t!="all":
        raise ValueError("unknown native formula")
    b=BIND[parity]
    if b in term_vars(e):
        raise ValueError("source environment would be captured by first target binder")
    w=var(b)
    return ("all",b,imp(guard(n,form[1],e,w),translate(form[2],n,w,1-parity)))


def term_vars(t):
    if t[0]=="v":
        return {t[1]}
    return set().union(*(term_vars(child) for child in t[1:]))


def nodes(tree):
    todo=[tree]
    count=0
    while todo:
        t=todo.pop()
        count+=1
        todo.extend(x for x in t[1:] if isinstance(x,tuple))
    return count


def names(tree):
    pending=[tree]
    found=set()
    while pending:
        t=pending.pop()
        if t[0] in ("v","all"):
            found.add(t[1])
        pending.extend(child for child in t[1:] if isinstance(child,tuple))
    return found
