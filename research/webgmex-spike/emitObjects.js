'use strict';
/**
 * Spike: the trusted transcription. Writes the stored objects of a .webgmex export (its project.json) as a Lean
 * literal of JSON values (`J`, see Decoder.lean), one definition per object, as they are: no field is dropped,
 * renamed or interpreted. Hashes stay strings; Lean finds objects by them itself.
 *
 *   node emitObjects.js <file.webgmex> <out.lean> <namespace>
 */
const fs = require('fs');
const path = require('path');
const AdmZip = require('/home/tamas/_PROJECTS_/_NFM2027_/nfm2027-bluerov/node_modules/adm-zip');

const [file, out, ns] = process.argv.slice(2);
const json = JSON.parse(new AdmZip(file).readAsText('project.json'));

function str(s) {
    // A Lean string literal: escape backslash, quote and control characters; everything else as is.
    return '"' + s.replace(/[\\"\u0000-\u001f\u007f]/g, c => {
        if (c === '\\' || c === '"') { return '\\' + c; }
        if (c === '\n') { return '\\n'; }
        if (c === '\t') { return '\\t'; }
        if (c === '\r') { return '\\r'; }
        return '\\x' + c.charCodeAt(0).toString(16).padStart(2, '0');
    }) + '"';
}

// A JSON number as m * 10^e, from its shortest decimal form.
function num(n) {
    const [digits, exp] = n.toExponential().split('e');
    const [whole, frac = ''] = digits.split('.');
    const m = BigInt(whole + frac);
    const e = Number(exp) - frac.length;
    return '(.num (' + m + ') (' + e + '))';
}

const LIST_PART = 60;
function list(terms) {
    if (!terms.length) { return '[]'; }
    const parts = [];
    for (let i = 0; i < terms.length; i += LIST_PART) {
        parts.push('[' + terms.slice(i, i + LIST_PART).join(', ') + ']');
    }
    return parts.length > 1 ? '(' + parts.join(' ++ ') + ')' : parts[0];
}

function term(v) {
    if (v === null) { return '.null'; }
    if (typeof v === 'boolean') { return '(.bool ' + v + ')'; }
    if (typeof v === 'number') { return num(v); }
    if (typeof v === 'string') { return '(.str ' + str(v) + ')'; }
    if (Array.isArray(v)) { return '(.arr ' + list(v.map(term)) + ')'; }
    return '(.obj ' + list(Object.keys(v).map(k => '(' + str(k) + ', ' + term(v[k]) + ')')) + ')';
}

const lines = ['namespace ' + ns, ''];
const names = json.objects.map((object, i) => {
    lines.push('def o' + i + ' : J := ' + term(object), '');
    return 'o' + i;
});
lines.push('def objects : List J := ' + list(names), '');
lines.push('def rootHash : String := ' + str(json.rootHash), '');
lines.push('end ' + ns, '');
fs.writeFileSync(out, lines.join('\n'));
console.log(out, json.objects.length, 'objects', fs.statSync(out).size, 'bytes');
