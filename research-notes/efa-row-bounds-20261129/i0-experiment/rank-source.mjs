// Fixed first-order definitions. Each symbol denotes a set predicate.
// pu, ex, all, ... construct syntax. Capitalized macro parameters are variables.
import {properUltrapower} from './ultrapower.mjs';
export function rankTheory(mode='rank', useLevelHistory=false, useChainChoice=false, marked=false, upper=false, topLevels=false) {
  const defs = [];
  const app = (name,...xs) => ({name,xs});
  const [eq,mem] = ['=','in'].map(s=>(...xs)=>app(s,...xs));
  const neg = p=>({op:'not',p});
  const imp = (p,q)=>({op:'implies',p,q});
  const and = (...ps)=>ps.reduceRight((q,p)=>({op:'and',p,q}));
  const or = (p,q)=>imp(neg(p),q);
  const iff=(p,q)=>({op:'iff',p,q});
  const bind = (op,ns,p)=>ns.split(' ').reduceRight((body,v)=>({op,v,p:body}),p);
  const all=(ns,p)=>bind('all',ns,p), ex=(ns,p)=>bind('ex',ns,p);
  const each=(v,X,p)=>all(v,imp(mem(v,X),p));
  const some=(v,X,p)=>ex(v,and(mem(v,X),p));
  function define(name,pars,body){defs.push({name,params:pars.split(' '),body});return (...xs)=>app(name,...xs);}
  const sub=define('subset','X Y',each('t','X',mem('t','Y')));
  const tr=define('transitive','X',each('y','X',sub('y','X')));
  const ord=define('ordinal','X',and(tr('X'),each('y','X',tr('y'))));
  const zero=define('zero','X',all('y',neg(mem('y','X'))));
  const succ=define('successor','X Y',all('z',iff(mem('z','Y'),or(mem('z','X'),eq('z','X')))));
  const power=define('powerset','X Y',all('z',iff(mem('z','Y'),sub('z','X'))));
  const pair=define('orderedPair','P X Y',ex('a b',and(
    all('t',iff(mem('t','a'),eq('t','X'))),
    all('t',iff(mem('t','b'),or(eq('t','X'),eq('t','Y')))),
    all('t',iff(mem('t','P'),or(eq('t','a'),eq('t','b')))))));
  const val=define('value','G X Y',some('p','G',pair('p','X','Y')));
  const fun=define('function','G D A',and(
    each('p','G',some('x','D',some('y','A',pair('p','x','y')))),
    each('x','D',some('y','A',and(val('G','x','y'),each('z','A',imp(val('G','x','z'),eq('y','z'))))))));
  const res=define('restriction','G H D',all('p',iff(mem('p','H'),and(mem('p','G'),some('x','D',ex('y',pair('p','x','y')))))));
  const stage=useLevelHistory ? define('rankLevel','L V',and(
    all('t',iff(mem('t','L'),and(mem('t','V'),ord('t')))),
    ex('h',and(mem('V','h'),each('a','h',all('x',iff(mem('x','a'),
      some('b','h',and(mem('b','a'),sub('x','b')))))))))) :
    define('rankLevel','L V',and(ord('L'),ex('C H A',and(succ('L','C'),fun('H','C','A'),val('H','L','V'),
    each('b','C',each('y','A',imp(val('H','b','y'),all('t',iff(mem('t','y'),
      some('a','b',some('x','A',and(val('H','a','x'),sub('t','x')))))))))))));
  if(mode==='direct')return {defs,axiom:properUltrapower({define,app,eq,mem,neg,imp,and,or,iff,all,ex,each,some,sub,tr,ord,zero,succ,power,pair,val,fun,res,stage}), all, iff, app};
  // lambda-DC: every history of length <lambda on a nonempty set A has an R-successor.
  // R is any binary relation on such histories and possible next values (irrelevant pairs allowed).
  const markedBelow=marked&&define('markedBelow','x y L',and(sub('x','y'),
    some('i','L',and(mem('i','y'),neg(mem('i','x'))))));
  const comparable=useChainChoice&&(marked?
    define('comparable','x y L',or(eq('x','y'),or(markedBelow('x','y','L'),markedBelow('y','x','L')))):
    define('comparable','x y',or(sub('x','y'),sub('y','x'))));
  const dc=upper ? define('upperBoundChoice','L',all('A',ex('C',and(
    sub('C','A'),each('y','C',each('z','C',comparable('y','z'))),
    each('x','A',imp(each('y','C',sub('y','x')),
      each('i','L',imp(mem('i','x'),some('y','C',mem('i','y')))))))))) :
    marked ? define('markedChain','L',all('A',ex('C',and(
    sub('C','A'),each('y','C',each('z','C',comparable('y','z','L'))),
    or(each('y','A',imp(each('z','C',comparable('y','z','L')),mem('y','C'))),
       each('b','L',some('i','L',and(neg(mem('i','b')),some('z','C',mem('i','z')))))))))) :
    useChainChoice ? define('chainChoice','L',all('A',ex('C',and(
    sub('C','A'),each('y','C',each('z','C',comparable('y','z'))),
    each('b','L',all('f',imp(and(fun('f','b','C'),each('z','C',some('i','b',val('f','i','z')))),
      each('y','A',imp(each('z','C',comparable('y','z')),mem('y','C')))))))))) :
    define('dependentChoice','L',all('A R',imp(and(neg(zero('A')),
    each('b','L',all('h',imp(fun('h','b','A'),some('y','A',val('R','h','y')))))),
    ex('f',and(fun('f','L','A'),each('b','L',ex('h y',and(res('f','h','b'),val('f','b','y'),val('R','h','y')))))))));
  // Assignments are total maps D to D. The literal Berkeley paper uses the same
  // finite-support truth-family argument; equality on transitive D is definable.
  const ass=define('assignments','D U',all('s',iff(mem('s','U'),fun('s','D','D'))));
  const agree=define('agree','D s t i',each('x','D',imp(neg(eq('x','i')),each('y','D',iff(val('s','x','y'),val('t','x','y'))))));
  const atom=define('atomicTruth','Q U D i k',and(sub('Q','U'),each('s','U',iff(mem('s','Q'),some('x','D',some('y','D',and(val('s','i','x'),val('s','k','y'),mem('x','y'))))))));
  const cylinder=define('cylinder','Q U D R S i',and(sub('Q','U'),each('s','U',iff(mem('s','Q'),some('t','U',and(agree('D','s','t','i'),imp(mem('t','R'),mem('t','S'))))))));
  const family=define('truthFamily','D U F',and(
    each('i','D',each('k','D',some('Q','F',atom('Q','U','D','i','k')))),
    each('i','D',each('R','F',each('S','F',some('Q','F',cylinder('Q','U','D','R','S','i')))))));
  const emb=define('nonidentityElementary','D',ex('U e j F',and(ass('D','U'),mem('e','U'),mem('j','U'),
    each('x','D',val('e','x','x')),neg(eq('e','j')),family('D','U','F'),
    each('R','F',imp(mem('e','R'),mem('j','R'))))));
  // Use the limit-lambda witness available from ZFC + I0 in Corollary 4.3.
  // This guarantees an infinite D for the truth-family freshness argument.
  const limit=define('nonzeroLimit','L',and(ord('L'),neg(zero('L')),each('a','L',some('b','L',mem('a','b')))));
  const history=topLevels&&define('levelHistory','h',each('a','h',all('x',iff(mem('x','a'),
    some('b','h',and(mem('b','a'),sub('x','b')))))));
  const last=topLevels&&define('largestMember','w D',and(mem('w','D'),each('x','D',sub('x','w'))));
  const axiom=topLevels ? ex('h D W V',and(history('h'),mem('D','h'),last('W','D'),last('V','W'),dc('V'),emb('D'))) :
    ex('L V W D',and(limit('L'),stage('L','V'),power('V','W'),power('W','D'),dc('L'),emb('D')));
  return {defs,axiom, all, iff, app};
}
