exec(open(__file__.replace('inspect_new_fold.py','inspect_lost_fold.py')).read().split('for n in e.groups[189]:')[0])
B=next(n for n in e.groups[189] if s.metrics(n)['leaf_occurrences']==80);X,Y=B;A=(X,B)
print('B80',len(np.get(B,[])),[(p[-6:],p[-1:])for p in np.get(B,[])])
print('A132',len(np.get(A,[])),[(p[-6:],p[-1:])for p in np.get(A,[])])
print('new nodes child1 B',[(s.metrics(n)['leaf_occurrences'],np[n][0])for n in np if n not in op and n[1]==B])
print('new nodes child0/1 A or B',[(s.metrics(n)['leaf_occurrences'],np[n][0],n[0]in(A,B),n[1]in(A,B))for n in np if n not in op and any(c in (A,B)for c in n)])
print('providers',[(q,b)for(q,b),act in e.T.items()if act[2]==189])

