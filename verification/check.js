#!/usr/bin/env node
/* The numbers and boundaries the README states, checked against the Lean files.
 *
 *   node verification/check.js          check
 *   node verification/check.js --break  break each copy in memory and see it fail
 *
 * No dependencies.  `lake build` is run separately (CI does both).
 */
'use strict';
const fs = require('fs');
const path = require('path');

const ROOT = path.join(__dirname, '..');
const DIR = path.join(ROOT, 'LeanAllPapers');

function load() {
  const files = {};
  for (const f of fs.readdirSync(DIR).filter((x) => x.endsWith('.lean')).sort()) files['LeanAllPapers/' + f] = fs.readFileSync(path.join(DIR, f), 'utf8');
  return {
    root: fs.readFileSync(path.join(ROOT, 'LeanAllPapers.lean'), 'utf8'),
    files,
    readme: fs.readFileSync(path.join(ROOT, 'README.md'), 'utf8'),
    licence: fs.existsSync(path.join(ROOT, 'LICENSE')) ? fs.readFileSync(path.join(ROOT, 'LICENSE'), 'utf8') : '',
  };
}

const DECL = /^[ \t]*(?:theorem|lemma)[ \t]/gm;
/* A closed identity between numerals, proved by computation: "6 + 3 = 9 := by decide". */
const CLOSED = /^[ \t]*(?:theorem|lemma)\s+\S+\s*:\s*([0-9\s+\-*/=<>≤≠∧().%]+?)\s*:=\s*(?:rfl|by decide|by rfl)\b/gm;

/* Comments are removed before looking for sorry, admit and axiom. */
function code(t) {
  let out = '', i = 0, depth = 0;
  while (i < t.length) {
    if (t.startsWith('/-', i)) { depth++; i += 2; continue; }
    if (depth > 0 && t.startsWith('-/', i)) { depth--; i += 2; continue; }
    if (depth > 0) { i++; continue; }
    if (t.startsWith('--', i)) { const j = t.indexOf('\n', i); i = j < 0 ? t.length : j; continue; }
    out += t[i++];
  }
  return out;
}

function count(re, t) { return (t.match(re) || []).length; }

function perNamespace(t) {
  const out = {};
  let ns = null;
  for (const line of t.split('\n')) {
    const m = /^namespace (\S+)/.exec(line);
    if (m) ns = m[1];
    if (/^[ \t]*(?:theorem|lemma)[ \t]/.test(line)) out[ns] = (out[ns] || 0) + 1;
  }
  return out;
}

const num = (s) => Number(String(s).replace(/,/g, ''));

function problems(x) {
  const bad = [];
  const all = Object.values(x.files).join('');
  const theorems = count(DECL, all);
  const lines = (x.root + Object.values(x.files).join('')).split('\n').length - 1;
  const closed = Object.values(x.files).reduce((a, t) => a + count(CLOSED, t), 0);

  /* One. The size line. */
  const size = /Current size: ([\d,]+) theorems, ([\d,]+) lines including the root import file\./.exec(x.readme);
  if (!size) bad.push('README has no size line');
  else {
    if (num(size[1]) !== theorems) bad.push('README says ' + size[1] + ' theorems; the files have ' + theorems);
    if (num(size[2]) !== lines) bad.push('README says ' + size[2] + ' lines; the files have ' + lines);
  }
  const c = /Of these, ([\d,]+) are closed identities between numerals/.exec(x.readme);
  if (!c) bad.push('README does not say how many theorems are closed identities between numerals');
  else if (num(c[1]) !== closed) bad.push('README says ' + c[1] + ' closed identities; the files have ' + closed);

  /* Two. The five full texts. */
  const ft = x.files['LeanAllPapers/FullTexts20261217.lean'] || '';
  const per = perNamespace(ft);
  const want = [['Public Boys\' Schools sections 4--11', 'PublicBoysFull'], ['Legal Risk full text', 'LegalRiskFull'],
    ['Justice and Algorithms documentation', 'JusticeFull'], ['Naval Gazette entry\\s+note', 'NavalFull'], ['Wizard at Thirty', 'WizardFull']];
  for (const [label, ns] of want) {
    const m = new RegExp(label + '\\s*\\((\\d+)(?: theorems)?\\)').exec(x.readme);
    if (!m) bad.push('README gives no count for ' + ns);
    else if (num(m[1]) !== (per[ns] || 0)) bad.push('README says ' + m[1] + ' for ' + ns + '; the file has ' + (per[ns] || 0));
  }

  /* Three. No sorry, admit or axiom outside comments; every module is imported. */
  for (const [f, t] of Object.entries(x.files)) {
    const k = code(t);
    if (/\bsorry\b/.test(k)) bad.push(f + ' uses sorry');
    if (/\badmit\b/.test(k)) bad.push(f + ' uses admit');
    if (/^\s*(?:private\s+|protected\s+)?axiom\s/m.test(k)) bad.push(f + ' declares an axiom');
    const mod = f.replace(/\.lean$/, '').replace(/\//g, '.');
    if (!x.root.split('\n').includes('import ' + mod)) bad.push(f + ' is not imported by LeanAllPapers.lean');
  }

  /* Four. Works kept apart from this line of work.  The fiction site does not name its operator,
   * and the creative martial-arts name is used only on its own site. */
  const KEEP_OUT = [/stealth/i, /quiet[- ]?wizard/i, /ステルス/, /tenki/i, /kenri/i, /天機/];
  for (const [f, t] of Object.entries(Object.assign({ 'README.md': x.readme, 'LeanAllPapers.lean': x.root }, x.files))) {
    for (const re of KEEP_OUT) if (re.test(t)) bad.push(f + ' mentions ' + re);
  }

  /* Five. A PhilArchive record whose deletion was requested is never cited without saying so. */
  for (const [f, t] of Object.entries(Object.assign({ 'README.md': x.readme }, x.files))) {
    for (const m of t.matchAll(/(?:philarchive|philpapers)\.org\/(?:rec|archive)\/NEMFSI/g)) {
      if (!/deletion requested on 2026-09-26/.test(t.slice(m.index, m.index + 240))) bad.push(f + ' cites NEMFSI without the deletion request');
    }
    for (const m of t.matchAll(/NEMFSI/g)) {
      if (!/deletion requested on 2026-09-26/.test(t.slice(m.index, m.index + 80))) bad.push(f + ' names NEMFSI without the deletion request');
    }
  }

  /* Six. Licence and disclosure. */
  if (!/^MIT License/.test(x.licence)) bad.push('LICENSE is not the MIT licence');
  for (const s of ['## Use of language models', 'Claude is not an author.', 'The author is responsible for everything here.']) {
    if (!x.readme.includes(s)) bad.push('README lacks "' + s + '"');
  }
  return { bad, theorems, lines, closed, per };
}

function main() {
  const x = load();
  if (process.argv.includes('--break')) {
    const clone = () => JSON.parse(JSON.stringify(x));
    const cases = [
      ['theorem count', (y) => { y.readme = y.readme.replace(/Current size: [\d,]+/, 'Current size: 785'); }],
      ['line count', (y) => { y.readme = y.readme.replace(/theorems, [\d,]+ lines/, 'theorems, 8,094 lines'); }],
      ['closed identities', (y) => { y.readme = y.readme.replace(/Of these, [\d,]+/, 'Of these, 1'); }],
      ['a full-text count', (y) => { y.readme = y.readme.replace(/Legal Risk full text\s*\(\d+/, 'Legal Risk full text (81'); }],
      ['an extra theorem', (y) => { y.files['LeanAllPapers/Records.lean'] += '\ntheorem extra : 1 = 1 := rfl\n'; }],
      ['sorry', (y) => { y.files['LeanAllPapers/Records.lean'] += '\nexample : False := sorry\n'; }],
      ['admit', (y) => { y.files['LeanAllPapers/Records.lean'] += '\nexample : False := by admit\n'; }],
      ['axiom', (y) => { y.files['LeanAllPapers/Records.lean'] += '\naxiom bad : False\n'; }],
      ['module not imported', (y) => { y.root = y.root.replace('import LeanAllPapers.Records\n', ''); }],
      ['fiction site named', (y) => { y.files['LeanAllPapers/Records.lean'] += '\n-- Stealth Wizard principles\n'; }],
      ['martial-arts name', (y) => { y.readme += '\nTenki Kenri-ryu\n'; }],
      ['NEMFSI bare', (y) => { y.files['LeanAllPapers/ExpandedPapers.lean'] = y.files['LeanAllPapers/ExpandedPapers.lean'].replace('deletion requested on 2026-09-26', 'see record'); }],
      ['no licence', (y) => { y.licence = ''; }],
      ['no disclosure', (y) => { y.readme = y.readme.replace('Claude is not an author.', ''); }],
    ];
    let ok = 0;
    for (const [name, f] of cases) {
      const y = clone(); f(y);
      const r = problems(y);
      if (r.bad.length) ok++; else console.log('did not fail: ' + name);
    }
    console.log('break: ' + ok + ' / ' + cases.length + ' fail as they should');
    process.exit(ok === cases.length && problems(x).bad.length === 0 ? 0 : 1);
  }
  const r = problems(x);
  console.log(r.theorems + ' theorems, ' + r.lines + ' lines, ' + r.closed + ' closed identities between numerals');
  console.log('full texts: ' + JSON.stringify(r.per));
  if (r.bad.length) { for (const b of r.bad) console.log('FAIL ' + b); process.exit(1); }
  console.log('ok');
}

main();
