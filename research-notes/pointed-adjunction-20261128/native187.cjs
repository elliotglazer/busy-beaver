'use strict';

// In the nine-token replacement at native slot 34, keep the internal address
// suffixes of two phrases already implemented by the PA184 donor machine.
const phrases = [
  {prefix: '0', state: 149, suffixes: ['0', '100', '101', '11']},
  {prefix: '10', state: 82, suffixes: ['0', '10', '11']},
  {prefix: '110', suffixes: ['']},
  {prefix: '111', suffixes: ['']},
];
const suffixes = phrases.flatMap(p => p.suffixes.map(s => p.prefix + s));
const entries = new Map(phrases.filter(p => p.state !== undefined).map(p => [p.prefix, p.state]));

// The 188-state intermediate table uses the blank startup arm exactly where
// the original state 123 has a spare zero arm. Its later entries to old state
// zero can instead use old state 24. All certified paths are replayed again
// after this reassignment, including startup from physical state zero.
function relocateStartup(dense, spare, partner) {
  if (spare === 0 || partner === 0 || spare === partner) throw Error('startup roles overlap');
  function index(q) {
    if (q === 0) return partner - Number(partner > spare);
    if (q === spare) return 0;
    return q - Number(q > spare);
  }
  const table = Array.from({length: dense.length - 1}, () => []);
  for (let q = 1; q < dense.length; q++) {
    for (let b = 0; b < 2; b++) {
      const row = q === spare && b === 0 ? dense[0][0] : dense[q][b];
      table[index(q)][b] = {...row, q: index(q), n: index(row.n)};
    }
  }
  return {table, index};
}

module.exports = {suffixes, entries, relocateStartup};
