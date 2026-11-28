function zRules() {
  const rules = [];
  const term = (name, ...args) => [name, ...args];
  const fn = name => (...args) => term(name, ...args);
  const [Z,S,F,I,A,E,M,N,W,D,NF,VSub,Sub,Th] =
    ['Z','S','F','I','A','E','M','N','W','D','NF','VS','Sub','Th'].map(fn);
  function add(name, head, ...premises) { rules.push({name, head, premises}); }
  const x='x', y='y', z='z', u='u', v='v', a='a', b='b', c='c', h='h';
  function ax(name, names, formulas, phi, ...side) {
    add(name, Th(phi), ...names.map(n=>N(n)), ...formulas.map(p=>W(p)), ...side);
  }
  const bot=F(), neg=p=>I(p,bot), and=(p,q)=>neg(I(p,neg(q))), or=(p,q)=>I(neg(p),q);
  const iff=(p,q)=>and(I(p,q),I(q,p)), exists=(n,p)=>neg(A(n,neg(p)));
  function close(ns,p) { return ns.reduceRight((f,n)=>A(n,f),p); }
  const num=n=>n?S(num(n-1)):Z(), [n0,n1,n2,n3]=[0,1,2,3].map(num);
  add('zero-name',N(Z())); add('next-name',N(S(x)),N(x));
  add('false-formula',W(bot)); add('imp-formula',W(I(a,b)),W(a),W(b));
  add('all-formula',W(A(x,a)),N(x),W(a));
  for(const op of [E,M]) add('atom-'+op(x,y)[0],W(op(x,y)),N(x),N(y));
  add('zero-positive',D(Z(),S(x)),N(x)); add('positive-zero',D(S(x),Z()),N(x));
  add('unequal-successors',D(S(x),S(y)),D(x,y));
  add('absent-false',NF(x,bot));
  for(const op of [E,M]) add('absent-'+op(y,z)[0],NF(x,op(y,z)),D(x,y),D(x,z));
  add('absent-imp',NF(x,I(a,b)),NF(x,a),NF(x,b));
  add('bound',NF(x,A(x,a))); add('absent-body',NF(x,A(y,a)),NF(x,a));
  add('hit',VSub(x,y,x,y)); add('miss',VSub(x,y,z,z),D(x,z));
  add('unchanged',Sub(x,y,a,a),NF(x,a)); add('identity-sub',Sub(x,x,a,a));
  for(const op of [E,M]) add('sub-'+op(u,v)[0],Sub(x,y,op(u,v),op(z,h)),
    VSub(x,y,u,z),VSub(x,y,v,h));
  add('sub-imp',Sub(x,y,I(a,b),I(c,h)),Sub(x,y,a,c),Sub(x,y,b,h));
  add('sub-all',Sub(x,y,A(z,a),A(z,b)),D(x,z),D(y,z),Sub(x,y,a,b));
  ax('K',[],[a,b],I(a,I(b,a)));
  ax('S',[],[a,b,c],I(I(a,I(b,c)),I(I(a,b),I(a,c))));
  ax('Peirce',[],[a,b],I(I(I(a,b),a),a)); ax('ex-falso',[],[a],I(bot,a));
  ax('instantiation',[x,y],[a,b],I(A(x,a),b),Sub(x,y,a,b));
  ax('distribution',[x],[a,b],I(A(x,I(a,b)),I(A(x,a),A(x,b))));
  ax('weakening',[x],[a],I(a,A(x,a)),NF(x,a));
  ax('reflexivity',[x],[],E(x,x)); ax('symmetry',[x,y],[],I(E(x,y),E(y,x)));
  ax('transitivity',[x,y,z],[],I(E(x,y),I(E(y,z),E(x,z))));
  ax('membership-left',[x,y,z],[],I(E(x,y),I(M(x,z),M(y,z))));
  ax('membership-right',[x,y,z],[],I(E(x,y),I(M(z,x),M(z,y))));
  add('modus-ponens',Th(b),Th(I(a,b)),Th(a)); add('generalization',Th(A(x,a)),N(x),Th(a));
  ax('extensionality',[],[],close([n0,n1],I(A(n2,iff(M(n2,n0),M(n2,n1))),E(n0,n1))));
  ax('empty-set',[],[],exists(n0,A(n1,neg(M(n1,n0)))));
  ax('pairing',[],[],close([n0,n1],exists(n2,A(n3,iff(M(n3,n2),or(E(n3,n0),E(n3,n1)))))));
  ax('union',[],[],A(n0,exists(n1,A(n2,iff(M(n2,n1),exists(n3,and(M(n3,n0),M(n2,n3))))))));
  ax('power-set',[],[],A(n0,exists(n1,A(n2,iff(M(n2,n1),A(n3,I(M(n3,n2),M(n3,n0))))))));
  const empty=A(n2,neg(M(n2,n1)));
  const successor=A(n3,iff(M(n3,n2),or(M(n3,n1),E(n3,n1))));
  ax('infinity',[],[],exists(n0,and(exists(n1,and(M(n1,n0),empty)),
    A(n1,I(M(n1,n0),exists(n2,and(M(n2,n0),successor)))))));
  ax('foundation',[],[],A(n0,I(exists(n1,M(n1,n0)),
    exists(n1,and(M(n1,n0),A(n2,I(M(n2,n1),neg(M(n2,n0)))))))));
  ax('separation',[x,y,z],[a],exists(y,A(x,iff(M(x,y),and(M(x,z),a)))),
    D(x,y),D(x,z),D(y,z),NF(y,a));
  return {rules, goal:Th(bot)};
}
export { zRules };
