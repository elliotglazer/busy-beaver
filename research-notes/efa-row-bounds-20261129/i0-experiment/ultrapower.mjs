// Fixed relational definitions for ZFC + proper-ultrapower I0.
// Capitalized argument names are also ordinary first-order variables.
export function properUltrapower(dsl) {
  const {define,eq,mem,neg,imp,and,or,iff,all,ex,each,some,sub,tr,ord,zero,succ,power,pair,val,fun,stage}=dsl;
  const limit=define('limit','L',and(ord('L'),neg(zero('L')),each('a','L',some('b','L',mem('a','b')))));
  const omega=define('omega','O',and(limit('O'),each('n','O',neg(limit('n')))));
  const even=define('evenOrdinal','L',and(ord('L'),ex('O n C H A z B',and(omega('O'),mem('n','O'),succ('n','C'),
    fun('H','C','A'),zero('z'),val('H','z','B'),val('H','n','L'),ord('B'),or(zero('B'),limit('B')),
    each('i','n',ex('k a c b',and(succ('i','k'),val('H','i','a'),val('H','k','b'),succ('a','c'),succ('c','b'))))))));
  const ran=define('range','A G',all('y',iff(mem('y','A'),ex('x',val('G','x','y')))));
  const ass=define('assignments','U O D',all('s',iff(mem('s','U'),fun('s','O','D'))));
  const has=define('codedPairMember','C a b',some('p','C',pair('p','a','b')));
  const agree=define('agreeOutside','s t O i',each('k','O',imp(neg(eq('k','i')),all('y',iff(val('s','k','y'),val('t','k','y'))))));
  const atomic=(equal)=>define(equal?'equalTruth':'membershipTruth','r U i k',and(sub('r','U'),
    each('s','U',iff(mem('s','r'),ex('x y',and(val('s','i','x'),val('s','k','y'),(equal?eq:mem)('x','y')))))));
  const atmem=atomic(false),ateq=atomic(true);
  const implTruth=define('implicationTruth','c U a b',and(sub('c','U'),each('s','U',iff(mem('s','c'),imp(mem('s','a'),mem('s','b'))))));
  const projection=define('existentialTruth','c U a O i',and(sub('c','U'),each('s','U',iff(mem('s','c'),some('t','a',agree('s','t','O','i'))))));
  const emptyTruth=define('truthOfBottom','Q',zero('Q'));
  const closeAtom=f=>each('i','O',each('k','O',ex('a b',and(f('a','U','i','k'),f('b','V','i','k'),has('C','a','b')))));
  const closed=define('pairedTruthClosure','C O U V',and(
    ex('a',and(emptyTruth('a'),has('C','a','a'))),closeAtom(ateq),closeAtom(atmem),
    all('a b',imp(has('C','a','b'),each('i','O',ex('x y',and(projection('x','U','a','O','i'),projection('y','V','b','O','i'),has('C','x','y')))))),
    all('a b c d',imp(and(has('C','a','b'),has('C','c','d')),ex('x y',and(implTruth('x','U','a','c'),implTruth('y','V','b','d'),has('C','x','y')))))));
  const generated=define('generatedTruth','R O U',all('C',imp(closed('C','O','U','U'),has('C','R','R'))));
  const defSet=define('definableSubset','x D O',and(sub('x','D'),ex('U R i s',and(ass('U','O','D'),mem('i','O'),mem('s','U'),
    generated('R','O','U'),each('v','D',iff(mem('v','x'),some('t','R',and(agree('s','t','O','i'),val('t','i','v')))))))));
  const defPower=define('definableSubsets','Q D O',all('x',iff(mem('x','Q'),defSet('x','D','O'))));
  const tc=define('transitiveClosureSingleton','C X',and(tr('C'),mem('X','C'),all('D',imp(and(tr('D'),mem('X','D')),sub('C','D')))));
  const history=define('constructibleStage','Q X L',and(ord('L'),ex('O H A C',and(omega('O'),succ('L','C'),fun('H','C','A'),val('H','L','Q'),
    each('b','C',each('y','A',imp(val('H','b','y'),and(
      imp(zero('b'),tc('y','X')),
      each('a','b',imp(succ('a','b'),some('z','A',and(val('H','a','z'),defPower('y','z','O'))))),
      imp(limit('b'),all('t',iff(mem('t','y'),some('a','b',some('z','A',and(val('H','a','z'),mem('t','z')))))))))))))));
  const lc=define('constructible','X x',ex('L Q',and(ord('L'),history('Q','X','L'),mem('x','Q'))));
  const elem=define('elementary','J D E',ex('O U V C',and(omega('O'),fun('J','D','E'),ass('U','O','D'),ass('V','O','E'),
    closed('C','O','U','V'),each('s','U',some('t','V',and(
      each('i','O',ex('x y',and(val('s','i','x'),val('J','x','y'),val('t','i','y')))),
      all('a b',imp(has('C','a','b'),iff(mem('s','a'),mem('t','b'))))))))));
  const ultrafilter=define('constructibleUltrafilter','X U',and(mem('X','U'),each('A','U',and(sub('A','X'),lc('X','A'),neg(zero('A')))),
    each('A','U',each('B','U',some('C','U',and(sub('C','A'),sub('C','B'))))),
    each('A','U',all('B',imp(and(sub('A','B'),sub('B','X'),lc('X','B')),mem('B','U')))),
    all('A',imp(and(sub('A','X'),lc('X','A')),or(mem('A','U'),some('B','U',each('t','X',iff(mem('t','B'),neg(mem('t','A'))))))))));
  const cf=define('constructibleFunction','X f',and(lc('X','f'),ex('A',and(ran('A','f'),fun('f','X','A'),each('a','A',lc('X','a'))))));
  const ueq=define('ultrapowerEqual','U f g',some('A','U',each('t','A',ex('x',and(val('f','t','x'),val('g','t','x'))))));
  const uin=define('ultrapowerMember','U f g',some('A','U',each('t','A',ex('x y',and(val('f','t','x'),val('g','t','y'),mem('x','y'))))));
  const uv=define('ultrapowerValue','X U f y',ex('R V C',and(mem('f','R'),val('C','f','y'),tr('V'),fun('C','R','V'),ran('V','C'),
    each('g','R',cf('X','g')),
    each('g','R',each('h','R',all('a b',imp(and(val('C','g','a'),val('C','h','b')),and(iff(eq('a','b'),ueq('U','g','h')),iff(mem('a','b'),uin('U','g','h'))))))),
    each('g','R',all('h',imp(and(cf('X','h'),uin('U','h','g')),some('r','R',ueq('U','h','r'))))))));
  const ry=(y)=>and(lc('X',y),uv('X','U','f',y));
  const realize=define('realizesUltrapower','X U',and(
    all('f',imp(cf('X','f'),ex('y',and(ry('y'),all('z',imp(ry('z'),eq('y','z'))))))),
    all('y',imp(lc('X','y'),ex('f',and(cf('X','f'),uv('X','U','f','y'))))),
    all('f g y z',imp(and(cf('X','f'),cf('X','g'),uv('X','U','f','y'),uv('X','U','g','z')),
        and(lc('X','y'),lc('X','z'),iff(eq('y','z'),ueq('U','f','g')),iff(mem('y','z'),uin('U','f','g')))))));
  const umap=define('ultrapowerEmbedding','X U x y',and(lc('X','x'),ex('f',and(cf('X','f'),each('t','X',val('f','t','x')),uv('X','U','f','y')))));
  const ures=define('ultrapowerRestriction','X U D E G',and(fun('G','D','E'),each('x','D',all('y',iff(val('G','x','y'),umap('X','U','x','y'))))));
  const windows=define('stageElementarity','X U',all('a',imp(ord('a'),ex('b D E J',and(ord('b'),umap('X','U','a','b'),
    history('D','X','a'),history('E','X','b'),umap('X','U','D','E'),ures('X','U','D','E','J'),elem('J','D','E'))))));
  // A right inverse for each family of nonempty sets is conventional choice.
  const ac=all('A',imp(each('s','A',neg(zero('s'))),ex('g B',and(fun('g','A','B'),each('s','A',some('y','s',val('g','s','y')))))));
  const large=ex('L K V X U G',and(even('L'),ord('K'),mem('K','L'),stage('L','V'),power('V','X'),
    ultrafilter('X','U'),realize('X','U'),umap('X','U','X','X'),umap('X','U','L','L'),neg(umap('X','U','K','K')),
    each('a','K',umap('X','U','a','a')),ures('X','U','V','V','G'),lc('X','G'),windows('X','U')));
  return and(ac,large);
}

