// Fast drop-in replacement for makefun-site 1.0.0: run(input) returns byte-identical output.
// Pass 1: single-pass markdown with batched escaping, regex-free front matter, per-case slug cache,
// templates compiled to JS functions. All caches are local to one run() call.

const MONTHS = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
const RESERVED = ['posts', 'tags', 'page'];
const byCodeUnits = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

// ---------- text helpers ----------
const ESC_MAP = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
const ESC_TEST = /[&<>"']/;
const ESC_RE = /[&<>"']/g;
function esc(s) {
  return ESC_TEST.test(s) ? s.replace(ESC_RE, (c) => ESC_MAP[c]) : s;
}
function escChar(c) {
  return c === '&' ? '&amp;' : c === '<' ? '&lt;' : c === '>' ? '&gt;' : c === '"' ? '&quot;' : c === "'" ? '&#39;' : c;
}
function isWS(cu) {
  return cu === 0x20 || (cu >= 0x09 && cu <= 0x0d) || cu === 0xa0 || cu === 0x1680 || (cu >= 0x2000 && cu <= 0x200a) || cu === 0x2028 || cu === 0x2029 || cu === 0x202f || cu === 0x205f || cu === 0x3000 || cu === 0xfeff;
}
function slugifyRaw(text) {
  const plain = text.normalize('NFKD').replace(/\p{M}/gu, '');
  let out = '';
  let gap = false;
  for (const ch of plain) {
    let keep = null;
    if (ch >= 'A' && ch <= 'Z') keep = ch.toLowerCase();
    else if ((ch >= 'a' && ch <= 'z') || (ch >= '0' && ch <= '9')) keep = ch;
    if (keep === null) { gap = out.length > 0; continue; }
    if (gap) out += '-';
    gap = false;
    out += keep;
  }
  if (out.length > 64) {
    out = out.slice(0, 64);
    let e = out.length;
    while (e > 0 && out[e - 1] === '-') e--;
    if (e < out.length) out = out.slice(0, e);
  }
  return out === '' ? 'untitled' : out;
}
function uniqueSlug(slug, taken) {
  let out = slug;
  for (let n = 2; taken.has(out); n++) out = `${slug}-${n}`;
  taken.add(out);
  return out;
}
function longDateRaw(date) {
  const y = date.slice(0, 4), m = date.slice(5, 7), d = date.slice(8, 10);
  return `${Number(d)} ${MONTHS[Number(m) - 1]} ${y}`;
}
const WS_ASCII = new Uint8Array(128);
for (const c of [9, 10, 11, 12, 13, 32]) WS_ASCII[c] = 1;
function countWordsLine(text) {
  let count = 0, inWord = false;
  for (let i = 0; i < text.length; i++) {
    const cu = text.charCodeAt(i);
    if (cu < 128 ? WS_ASCII[cu] === 1 : isWS(cu)) inWord = false;
    else if (!inWord) { count++; inWord = true; }
  }
  return count;
}

// ---------- front matter ----------
const FM_KEYS = new Set(['title', 'date', 'tags', 'draft', 'layout', 'slug', 'summary']);
function daysIn(y, m) {
  if (m === 2) return (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0 ? 29 : 28;
  return m === 4 || m === 6 || m === 9 || m === 11 ? 30 : 31;
}
function stringOf(raw) {
  if (raw.charCodeAt(0) === 34) {
    if (raw.length < 2 || raw[raw.length - 1] !== '"') return { error: 'a quoted string is not closed' };
    const end = raw.length - 1;
    let special = 0; // 1 = backslash first, 2 = quote first
    for (let i = 1; i < end; i++) {
      const c = raw[i];
      if (c === '\\') { special = 1; break; }
      if (c === '"') { special = 2; break; }
    }
    if (special === 0) return { value: raw.slice(1, end) };
    if (special === 2) return { error: 'a quoted string holds a stray quote' };
    let out = '';
    for (let i = 1; i < raw.length - 1; i++) {
      const c = raw[i];
      if (c === '\\') {
        const nx = raw[i + 1];
        if ((nx !== '"' && nx !== '\\') || i + 1 === raw.length - 1) return { error: 'a quoted string holds an escape other than \\" or \\\\' };
        out += nx; i++;
      } else if (c === '"') return { error: 'a quoted string holds a stray quote' };
      else out += c;
    }
    return { value: out };
  }
  if (raw.charCodeAt(0) === 91) return { error: 'a bare string opens on [' };
  return { value: raw };
}
function valueOf(key, raw) {
  switch (key) {
    case 'title':
    case 'summary': {
      const s = stringOf(raw);
      return 'error' in s ? { error: `key "${key}": ${s.error}` } : s;
    }
    case 'date': {
      let ok = raw.length === 10 && raw[4] === '-' && raw[7] === '-';
      if (ok) for (let i = 0; i < 10; i++) { if (i === 4 || i === 7) continue; const c = raw[i]; if (c < '0' || c > '9') { ok = false; break; } }
      const y = ok ? Number(raw.slice(0, 4)) : 0, mo = ok ? Number(raw.slice(5, 7)) : 0, d = ok ? Number(raw.slice(8, 10)) : 0;
      if (!ok || y < 1970 || y > 2099 || mo < 1 || mo > 12 || d < 1 || d > daysIn(y, mo)) return { error: 'key "date": not a date from 1970-01-01 to 2099-12-31 (YYYY-MM-DD)' };
      return { value: raw };
    }
    case 'tags': {
      if (raw[0] !== '[' || raw[raw.length - 1] !== ']') return { error: 'key "tags": not a list [a, b]' };
      const inner = raw.slice(1, -1);
      if (inner.trim() === '') return { value: [] };
      const tags = inner.split(',').map((t) => t.trim());
      for (const t of tags) if (t === '' || t.includes('"') || t.includes('[') || t.includes(']')) return { error: 'key "tags": an empty tag, or one holding " [ or ]' };
      return { value: tags };
    }
    case 'draft':
      return raw === 'true' ? { value: true } : raw === 'false' ? { value: false } : { error: 'key "draft": true or false' };
    case 'layout': {
      let ok = raw.length > 0;
      if (ok) for (let i = 0; i < raw.length; i++) { const c = raw[i]; if (!((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c === '-')) { ok = false; break; } }
      return ok ? { value: raw } : { error: 'key "layout": not a template name' };
    }
    case 'slug': {
      let ok = raw.length >= 1 && raw.length <= 64 && raw[0] !== '-' && raw[raw.length - 1] !== '-';
      if (ok) { let prevDash = false; for (let i = 0; i < raw.length; i++) { const c = raw[i]; if (c === '-') { if (prevDash) { ok = false; break; } prevDash = true; } else if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) prevDash = false; else { ok = false; break; } } }
      return ok ? { value: raw } : { error: 'key "slug": not a slug' };
    }
    default:
      return { error: `unknown key "${key}"` };
  }
}
function isBlankLine(line) {
  for (let i = 0; i < line.length; i++) { const c = line[i]; if (c !== ' ' && c !== '\t') return false; }
  return true;
}
function parseFrontMatter(text) {
  const firstEnd = text.indexOf('\n');
  const first = firstEnd === -1 ? text : text.slice(0, firstEnd);
  if (first !== '---') return { error: 'no front matter' };
  if (firstEnd === -1) return { error: 'the front matter is not closed' };
  const fmLines = [];
  let pos = firstEnd + 1, bodyStart = -1;
  for (;;) {
    const e = text.indexOf('\n', pos);
    const line = e === -1 ? text.slice(pos) : text.slice(pos, e);
    if (line === '---') { bodyStart = e === -1 ? text.length : e + 1; break; }
    fmLines.push(line);
    if (e === -1) break;
    pos = e + 1;
  }
  if (bodyStart === -1) return { error: 'the front matter is not closed' };
  const data = {};
  for (let idx = 0; idx < fmLines.length; idx++) {
    const line = fmLines[idx];
    if (isBlankLine(line) || line.charCodeAt(0) === 35) continue;
    let k = 0;
    while (k < line.length) { const c = line[k]; if ((c >= 'a' && c <= 'z') || c === '_') k++; else break; }
    const ln = idx + 2;
    if (k === 0 || line[k] !== ':') return { error: `line ${ln} is not "key: value"` };
    let raw;
    if (k + 1 === line.length) raw = '';
    else if (line[k + 1] === ' ') raw = line.slice(k + 2);
    else return { error: `line ${ln} is not "key: value"` };
    const key = line.slice(0, k);
    let e2 = raw.length;
    while (e2 > 0 && (raw[e2 - 1] === ' ' || raw[e2 - 1] === '\t')) e2--;
    if (e2 < raw.length) raw = raw.slice(0, e2);
    if (!FM_KEYS.has(key)) return { error: `unknown key "${key}"` };
    if (Object.hasOwn(data, key)) return { error: `key "${key}" is given twice` };
    if (raw === '') return { error: `key "${key}" has no value` };
    const v = valueOf(key, raw);
    if ('error' in v) return v;
    data[key] = v.value;
  }
  if (!Object.hasOwn(data, 'title')) return { error: 'no title' };
  return { data, body: text.slice(bodyStart) };
}

// ---------- markdown ----------
const ESCAPABLE = new Uint8Array(128);
for (const c of ['\\', '`', '*', '_', '[', ']', '(', ')', '#', '+', '-', '.', '!', '>']) ESCAPABLE[c.charCodeAt(0)] = 1;
const isEscapable = (ch) => { const cu = ch.charCodeAt(0); return cu < 128 && ESCAPABLE[cu] === 1; };

function findUnescaped(s, what, from) {
  const last = s.length - what.length;
  for (let j = from; j <= last; j++) {
    if (s[j] === '\\' && j + 1 < s.length && isEscapable(s[j + 1])) { j++; continue; }
    if (s.startsWith(what, j)) return j;
  }
  return -1;
}
function findSingleStar(s, from) {
  for (let j = from; j < s.length; j++) {
    const c = s[j];
    if (c === '\\' && j + 1 < s.length && isEscapable(s[j + 1])) { j++; continue; }
    if (c !== '*') continue;
    if (s[j + 1] === '*') { j++; continue; }
    return j;
  }
  return -1;
}
function hasWS(s) {
  for (let i = 0; i < s.length; i++) if (isWS(s.charCodeAt(i))) return true;
  return false;
}
const INLINE_SPECIAL = /[\\`*\[]/;
function inline(s, linkFn) {
  if (s.search(INLINE_SPECIAL) === -1) return esc(s);
  const n = s.length;
  let out = '';
  let plain = 0, i = 0;
  while (i < n) {
    const cc = s.charCodeAt(i);
    if (cc === 92 && i + 1 < n && s.charCodeAt(i + 1) < 128 && ESCAPABLE[s.charCodeAt(i + 1)] === 1) {
      if (i > plain) out += esc(s.slice(plain, i));
      out += escChar(s[i + 1]); i += 2; plain = i; continue;
    }
    if (cc === 96) {
      const j = s.indexOf('`', i + 1);
      if (j > i + 1) { if (i > plain) out += esc(s.slice(plain, i)); out += '<code>' + esc(s.slice(i + 1, j)) + '</code>'; i = j + 1; plain = i; }
      else i++;
      continue;
    }
    if (cc === 42) {
      if (s[i + 1] === '*') {
        const j = findUnescaped(s, '**', i + 2);
        if (j > i + 2) { if (i > plain) out += esc(s.slice(plain, i)); out += '<strong>' + inline(s.slice(i + 2, j), linkFn) + '</strong>'; i = j + 2; plain = i; }
        else i += 2;
      } else {
        const j = findSingleStar(s, i + 1);
        if (j > i + 1) { if (i > plain) out += esc(s.slice(plain, i)); out += '<em>' + inline(s.slice(i + 1, j), linkFn) + '</em>'; i = j + 1; plain = i; }
        else i++;
      }
      continue;
    }
    if (cc === 91) {
      const k = findUnescaped(s, ']', i + 1);
      const m = k !== -1 && s[k + 1] === '(' ? s.indexOf(')', k + 2) : -1;
      const target = m === -1 ? '' : s.slice(k + 2, m);
      if (target !== '' && !hasWS(target)) {
        if (i > plain) out += esc(s.slice(plain, i));
        out += '<a href="' + esc(linkFn(target)) + '">' + inline(s.slice(i + 1, k), linkFn) + '</a>'; i = m + 1; plain = i;
      } else i++;
      continue;
    }
    i++;
  }
  if (n > plain) out += esc(s.slice(plain, n));
  return out;
}
function trimLine(line) {
  let a = 0, b = line.length;
  while (a < b && (line[a] === ' ' || line[a] === '\t')) a++;
  while (b > a && (line[b - 1] === ' ' || line[b - 1] === '\t')) b--;
  return a === 0 && b === line.length ? line : line.slice(a, b);
}
function fenceOpen(line) {
  if (line.charCodeAt(0) !== 96 || line.charCodeAt(1) !== 96 || line.charCodeAt(2) !== 96) return null;
  let i = 3;
  while (i < line.length) {
    const c = line[i];
    if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c === '_' || c === '+' || c === '-') i++;
    else break;
  }
  const lang = line.slice(3, i);
  while (i < line.length && (line[i] === ' ' || line[i] === '\t')) i++;
  return i === line.length ? lang : null;
}
function fenceClose(line) {
  if (line.charCodeAt(0) !== 96 || line.charCodeAt(1) !== 96 || line.charCodeAt(2) !== 96) return false;
  for (let i = 3; i < line.length; i++) if (line[i] !== ' ' && line[i] !== '\t') return false;
  return true;
}
function headingOf(line) {
  let d = 0;
  while (d < line.length && line[d] === '#') d++;
  if (d === 0 || d > 6 || d >= line.length) return null;
  if (line[d] !== ' ' && line[d] !== '\t') return null;
  let s = d;
  while (s < line.length && (line[s] === ' ' || line[s] === '\t')) s++;
  let e = line.length;
  while (e > s && (line[e - 1] === ' ' || line[e - 1] === '\t')) e--;
  if (e <= s) return null;
  return { depth: d, text: line.slice(s, e) };
}
function isHR(line) {
  const c = line[0];
  if (c !== '-' && c !== '*') return false;
  if (line[1] !== c || line[2] !== c) return false;
  for (let i = 3; i < line.length; i++) if (line[i] !== ' ' && line[i] !== '\t') return false;
  return true;
}
function bulletOf(line) {
  return (line[0] === '-' || line[0] === '*') && line[1] === ' ' ? line.slice(2) : null;
}
function orderedOf(line) {
  let i = 0;
  while (i < line.length && line[i] >= '0' && line[i] <= '9') i++;
  if (i === 0 || i > 9) return null;
  if (line[i] !== '.' || line[i + 1] !== ' ') return null;
  return { num: Number(line.slice(0, i)), rest: line.slice(i + 2) };
}
function isContinued(line) {
  let i = 0;
  while (i < line.length && line[i] === ' ') i++;
  return i >= 2 && i < line.length && !isWS(line.charCodeAt(i));
}
function fenceBool(line) {
  if (line.charCodeAt(0) !== 96 || line.charCodeAt(1) !== 96 || line.charCodeAt(2) !== 96) return false;
  let i = 3;
  while (i < line.length) {
    const c = line[i];
    if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c === '_' || c === '+' || c === '-') i++;
    else break;
  }
  while (i < line.length && (line[i] === ' ' || line[i] === '\t')) i++;
  return i === line.length;
}
function headingBool(line) {
  let d = 0;
  while (d < line.length && line[d] === '#') d++;
  if (d === 0 || d > 6 || d >= line.length) return false;
  if (line[d] !== ' ' && line[d] !== '\t') return false;
  let s = d;
  while (s < line.length && (line[s] === ' ' || line[s] === '\t')) s++;
  return s < line.length;
}
function endsParagraph(line) {
  return isBlankLine(line) || fenceBool(line) || headingBool(line) || isHR(line);
}
function renderMarkdown(src, linkFn, slugCached) {
  const lines = src.split('\n');
  const ids = new Set();
  const toc = [];
  let html = '';
  let excerpt = null;
  let words = 0;
  let i = 0;
  const n = lines.length;
  while (i < n) {
    const line = lines[i];
    if (isBlankLine(line)) { i++; continue; }
    const fence = fenceOpen(line);
    if (fence !== null) {
      words += countWordsLine(line);
      let body = '';
      i++;
      while (i < n && !fenceClose(lines[i])) { words += countWordsLine(lines[i]); body += esc(lines[i]) + '\n'; i++; }
      if (i < n) words += countWordsLine(lines[i]);
      i++;
      html += fence === '' ? `<pre><code>${body}</code></pre>\n` : `<pre><code class="language-${esc(fence)}">${body}</code></pre>\n`;
      continue;
    }
    const h = headingOf(line);
    if (h !== null) {
      words += countWordsLine(line);
      const id = uniqueSlug(slugCached(h.text), ids);
      const ih = inline(h.text, linkFn);
      html += `<h${h.depth} id="${id}">${ih}</h${h.depth}>\n`;
      if (h.depth === 2 || h.depth === 3) toc.push({ level: h.depth, id, html: ih });
      i++;
      continue;
    }
    if (isHR(line)) { words += countWordsLine(line); html += '<hr>\n'; i++; continue; }
    if (line.charCodeAt(0) === 62) {
      const kept = [];
      while (i < n && lines[i].charCodeAt(0) === 62) {
        words += countWordsLine(lines[i]);
        let q = lines[i].slice(1);
        if (q.charCodeAt(0) === 32) q = q.slice(1);
        const t = trimLine(q);
        if (t !== '') kept.push(t);
        i++;
      }
      html += kept.length === 0 ? '<blockquote>\n</blockquote>\n' : `<blockquote>\n<p>${inline(kept.join('\n'), linkFn)}</p>\n</blockquote>\n`;
      continue;
    }
    const bul = bulletOf(line);
    const ord = bul === null ? orderedOf(line) : null;
    if (bul !== null || ord !== null) {
      const isOrd = ord !== null;
      const items = [];
      while (i < n) {
        if (isOrd) {
          const m = orderedOf(lines[i]);
          if (m !== null) { words += countWordsLine(lines[i]); items.push([trimLine(m.rest)]); i++; }
          else if (isContinued(lines[i])) { words += countWordsLine(lines[i]); items[items.length - 1].push(trimLine(lines[i])); i++; }
          else break;
        } else {
          const m = bulletOf(lines[i]);
          if (m !== null) { words += countWordsLine(lines[i]); items.push([trimLine(m)]); i++; }
          else if (isContinued(lines[i])) { words += countWordsLine(lines[i]); items[items.length - 1].push(trimLine(lines[i])); i++; }
          else break;
        }
      }
      const tag = isOrd ? 'ol' : 'ul';
      const open = isOrd && ord.num !== 1 ? `<ol start="${ord.num}">` : `<${tag}>`;
      let block = open + '\n';
      for (const parts of items) block += `<li>${inline(parts.join('\n'), linkFn)}</li>\n`;
      html += block + `</${tag}>\n`;
      continue;
    }
    words += countWordsLine(line);
    const parts = [trimLine(line)];
    i++;
    while (i < n && !endsParagraph(lines[i])) { words += countWordsLine(lines[i]); parts.push(trimLine(lines[i++])); }
    const ih = inline(parts.join('\n'), linkFn);
    if (excerpt === null) excerpt = ih;
    html += `<p>${ih}</p>\n`;
  }
  return { html, toc, excerpt: excerpt ?? '', words };
}

// ---------- templates: parse (ported semantics) + compile ----------
export class TemplateError extends Error {}
const PATH_RE = /^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/;
const FOR_RE = /^for ([A-Za-z_][A-Za-z0-9_]*) in (\S+)$/;
const IF_RE = /^if (not )?(\S+)$/;
const INCLUDE_RE = /^include "([a-z0-9-]+)"$/;
function pathOf(name, text) {
  if (!PATH_RE.test(text)) throw new TemplateError(`template "${name}": ${JSON.stringify(text)} is not a path`);
  return text.split('.');
}
function tokenize(name, src) {
  const tokens = [];
  let text = '';
  let i = 0;
  while (i < src.length) {
    const open = src.indexOf('{', i);
    if (open === -1 || open === src.length - 1) { text += src.slice(i); break; }
    const next = src[open + 1];
    if (next !== '{' && next !== '%') { text += src.slice(i, open + 1); i = open + 1; continue; }
    text += src.slice(i, open);
    if (next === '{') {
      const raw = src[open + 2] === '{';
      const close = src.indexOf(raw ? '}}}' : '}}', open + (raw ? 3 : 2));
      if (close === -1) throw new TemplateError(`template "${name}": a ${raw ? '{{{' : '{{'} is not closed`);
      if (text !== '') tokens.push({ t: 'text', text });
      text = '';
      tokens.push({ t: raw ? 'raw' : 'var', path: pathOf(name, src.slice(open + (raw ? 3 : 2), close).trim()) });
      i = close + (raw ? 3 : 2);
      continue;
    }
    const close = src.indexOf('%}', open + 2);
    if (close === -1) throw new TemplateError(`template "${name}": a {% is not closed`);
    const end = close + 2;
    const lineStart = src.lastIndexOf('\n', open - 1) + 1;
    const nl = src.indexOf('\n', end);
    const lineEnd = nl === -1 ? src.length : nl;
    const standalone = /^[ \t]*$/.test(src.slice(lineStart, open)) && /^[ \t]*$/.test(src.slice(end, lineEnd));
    if (standalone) text = text.slice(0, text.length - (open - lineStart));
    if (text !== '') tokens.push({ t: 'text', text });
    text = '';
    tokens.push({ t: 'tag', tag: src.slice(open + 2, close).trim() });
    i = standalone ? (nl === -1 ? src.length : nl + 1) : end;
  }
  if (text !== '') tokens.push({ t: 'text', text });
  return tokens;
}
function parseTemplate(name, src) {
  const root = { kind: 'root', body: [] };
  const stack = [root];
  let body = root.body;
  for (const tok of tokenize(name, src)) {
    if (tok.t === 'text') body.push({ kind: 'text', text: tok.text });
    else if (tok.t === 'var' || tok.t === 'raw') body.push({ kind: tok.t, path: tok.path });
    else {
      const tag = tok.tag;
      const top = stack[stack.length - 1];
      let m;
      if ((m = FOR_RE.exec(tag)) !== null) {
        const node = { kind: 'for', name: m[1], path: pathOf(name, m[2]), body: [] };
        body.push(node); stack.push(node); body = node.body;
      } else if ((m = IF_RE.exec(tag)) !== null) {
        const node = { kind: 'if', not: m[1] !== undefined, path: pathOf(name, m[2]), then: [], else: null };
        body.push(node); stack.push(node); body = node.then;
      } else if (tag === 'else') {
        if (top.kind !== 'if' || top.else !== null) throw new TemplateError(`template "${name}": an else outside an if`);
        top.else = []; body = top.else;
      } else if (tag === 'endfor' || tag === 'endif') {
        if (top.kind !== (tag === 'endfor' ? 'for' : 'if')) throw new TemplateError(`template "${name}": an ${tag} with no open ${tag.slice(3)}`);
        stack.pop();
        const parent = stack[stack.length - 1];
        body = parent.kind === 'root' ? parent.body : parent.kind === 'for' ? parent.body : parent.else ?? parent.then;
      } else if ((m = INCLUDE_RE.exec(tag)) !== null) body.push({ kind: 'include', name: m[1] });
      else throw new TemplateError(`template "${name}": {% ${tag} %} is not a tag`);
    }
  }
  if (stack.length > 1) throw new TemplateError(`template "${name}": a ${stack[stack.length - 1].kind} is not closed`);
  return root.body;
}
function lookup(scope, path) {
  let s = scope;
  while (s !== null && !Object.hasOwn(s.vars, path[0])) s = s.parent;
  if (s === null) return undefined;
  let v = s.vars[path[0]];
  for (let k = 1; k < path.length; k++) {
    if (v === null || typeof v !== 'object' || !Object.hasOwn(v, path[k])) return undefined;
    v = v[path[k]];
  }
  return v;
}
function textOf(v) {
  if (typeof v === 'string') return v;
  if (typeof v === 'number') return String(v);
  if (typeof v === 'boolean') return v ? 'true' : 'false';
  if (Array.isArray(v)) return v.map(textOf).join(', ');
  return '';
}
function truthy(v) {
  if (Array.isArray(v)) return v.length > 0;
  return v !== undefined && v !== null && v !== false && v !== '' && v !== 0;
}
const HELP = { e: esc, t: textOf, l: lookup, u: truthy };
function renderNodes(nodes, scope, fns, depth) {
  let out = '';
  for (const nd of nodes) {
    switch (nd.kind) {
      case 'text': out += nd.text; break;
      case 'var': out += esc(textOf(lookup(scope, nd.path))); break;
      case 'raw': out += textOf(lookup(scope, nd.path)); break;
      case 'if': {
        const v = truthy(lookup(scope, nd.path));
        const branch = v !== nd.not ? nd.then : nd.else;
        if (branch !== null) out += renderNodes(branch, scope, fns, depth);
        break;
      }
      case 'for': {
        const xs = lookup(scope, nd.path);
        if (!Array.isArray(xs)) break;
        for (let k = 0; k < xs.length; k++) {
          const vars = { [nd.name]: xs[k], loop: { index: k + 1, first: k === 0, last: k === xs.length - 1, length: xs.length } };
          out += renderNodes(nd.body, { vars, parent: scope }, fns, depth);
        }
        break;
      }
      case 'include': {
        const f = fns.get(nd.name);
        if (f !== undefined && depth < 8) out += f(scope, fns, depth + 1, HELP);
        break;
      }
    }
  }
  return out;
}
let uid = 0;
function genNodes(nodes, scopeVar, out) {
  for (const nd of nodes) {
    switch (nd.kind) {
      case 'text': out.push(`o+=${JSON.stringify(nd.text)};`); break;
      case 'var': out.push(`o+=H.e(H.t(H.l(${scopeVar},${JSON.stringify(nd.path)})));`); break;
      case 'raw': out.push(`o+=H.t(H.l(${scopeVar},${JSON.stringify(nd.path)}));`); break;
      case 'if': {
        const id = ++uid;
        out.push(`{const q${id}=H.u(H.l(${scopeVar},${JSON.stringify(nd.path)}));if(q${id}!==${nd.not}){`);
        genNodes(nd.then, scopeVar, out);
        if (nd.else !== null) { out.push('}else{'); genNodes(nd.else, scopeVar, out); }
        out.push('}}');
        break;
      }
      case 'for': {
        const id = ++uid;
        const sv = `s${id}`;
        out.push(`{const a${id}=H.l(${scopeVar},${JSON.stringify(nd.path)});if(Array.isArray(a${id})){const n${id}=a${id}.length;for(let k${id}=0;k${id}<n${id};k${id}++){const ${sv}={vars:{[${JSON.stringify(nd.name)}]:a${id}[k${id}],loop:{index:k${id}+1,first:k${id}===0,last:k${id}===n${id}-1,length:n${id}}},parent:${scopeVar}};`);
        genNodes(nd.body, sv, out);
        out.push('}}}');
        break;
      }
      case 'include':
        out.push(`{const f=F.get(${JSON.stringify(nd.name)});if(f!==undefined&&D<8)o+=f(${scopeVar},F,D+1,H);}`);
        break;
    }
  }
}
function compileTemplate(nodes) {
  uid = 0;
  const parts = ['let o="";'];
  genNodes(nodes, 'S', parts);
  parts.push('return o;');
  try {
    return new Function('S', 'F', 'D', 'H', parts.join('\n'));
  } catch {
    return (S, F, D, H) => renderNodes(nodes, S, { get: (nm) => F.get(nm) }, D);
  }
}

// ---------- build ----------
function resolvePath(dir, rel) {
  const parts = dir === '' ? [] : dir.split('/');
  for (const seg of rel.split('/')) {
    if (seg === '' || seg === '.') continue;
    if (seg === '..') { if (parts.length === 0) return null; parts.pop(); }
    else parts.push(seg);
  }
  return parts.join('/');
}
const dirOf = (path) => (path.includes('/') ? path.slice(0, path.lastIndexOf('/')) : '');
const SCHEME = /^[A-Za-z][A-Za-z0-9+.-]*:/;

export function run(input) {
  const slugCache = new Map();
  const slugCached = (t) => { let v = slugCache.get(t); if (v === undefined) { v = slugifyRaw(t); slugCache.set(t, v); } return v; };
  const dateCache = new Map();
  const longCached = (d) => { let v = dateCache.get(d); if (v === undefined) { v = longDateRaw(d); dateCache.set(d, v); } return v; };

  const report = [];
  const nodeMap = new Map();
  for (const name of Object.keys(input.templates).sort(byCodeUnits)) {
    try { nodeMap.set(name, parseTemplate(name, input.templates[name])); }
    catch (err) { if (!(err instanceof TemplateError)) throw err; report.push(err.message); }
  }
  const fns = new Map();
  for (const [name, nodes] of nodeMap) fns.set(name, compileTemplate(nodes));
  const templates = nodeMap; // has() semantics for layout existence = parsed templates

  const base = input.site.base_url.replace(/\/+$/, '');
  const files = [...input.files].sort((x, y) => byCodeUnits(x.path, y.path));
  let sources = [];
  const statics = [];
  for (const f of files) {
    if (f.path.endsWith('.md')) sources.push({ path: f.path, text: f.content.includes('\r') ? f.content.replace(/\r\n?/g, '\n') : f.content });
    else statics.push({ path: f.path, content: f.content });
  }
  // front matter + filters (check order identical to reference)
  const kept = [];
  for (const s of sources) {
    const fm = parseFrontMatter(s.text);
    if ('error' in fm) { report.push(`refused ${s.path}: ${fm.error}`); continue; }
    s.data = fm.data; s.body = fm.body;
    s.post = s.path.startsWith('posts/');
    const own = RESERVED.find((d) => d !== 'posts' && s.path.startsWith(`${d}/`));
    if (own !== undefined) { report.push(`refused ${s.path}: ${own}/ is the generator's own`); continue; }
    if (s.post && !Object.hasOwn(s.data, 'date')) { report.push(`refused ${s.path}: a post needs a date`); continue; }
    const layout = s.data.layout ?? (s.post ? 'post' : 'page');
    if (!templates.has(layout)) { report.push(`refused ${s.path}: layout "${layout}" is no template that parses`); continue; }
    s.layout = layout;
    if (s.data.draft === true) { report.push(`draft ${s.path}`); continue; }
    kept.push(s);
  }
  sources = kept;
  // permalinks
  const bySource = new Map();
  const taken = new Map();
  const takenIn = (dir) => { let set = taken.get(dir); if (set === undefined) { set = new Set(dir === '' ? RESERVED : []); taken.set(dir, set); } return set; };
  for (const s of sources) {
    const dir = s.post ? 'posts' : dirOf(s.path);
    const slug = uniqueSlug(s.data.slug ?? slugCached(s.data.title), takenIn(dir));
    s.slug = slug;
    s.outDir = dir === '' ? slug : `${dir}/${slug}`;
    s.url = `${base}/${s.outDir}/`;
    bySource.set(s.path, s);
  }
  // markdown
  const broken = new Set();
  const staticPaths = new Set(statics.map((f) => f.path));
  const linkCache = new Map();
  for (const s of sources) {
    const dir = dirOf(s.path);
    const linkFn = (target) => {
      if (SCHEME.test(target) || target.startsWith('/') || target.startsWith('#')) return target;
      const key = dir + '\n' + target;
      const hit = linkCache.get(key);
      if (hit !== undefined) { if (hit.broken) broken.add(`broken-link ${s.path} -> ${target}`); return hit.href; }
      const hash = target.indexOf('#');
      const rel = hash === -1 ? target : target.slice(0, hash);
      const frag = hash === -1 ? '' : target.slice(hash);
      const path = rel === '' ? null : resolvePath(dir, rel);
      if (path !== null && bySource.has(path)) { const href = `${bySource.get(path).url}${frag}`; linkCache.set(key, { href, broken: false }); return href; }
      if (path !== null && staticPaths.has(path)) { const href = `${base}/${path}${frag}`; linkCache.set(key, { href, broken: false }); return href; }
      broken.add(`broken-link ${s.path} -> ${target}`);
      linkCache.set(key, { href: target, broken: true });
      return target;
    };
    const md = renderMarkdown(s.body, linkFn, slugCached);
    s.html = md.html; s.toc = md.toc; s.excerpt = md.excerpt; s.words = md.words;
  }
  // collections
  const posts = sources.filter((s) => s.post);
  posts.sort((x, y) => byCodeUnits(y.data.date, x.data.date) || byCodeUnits(x.slug, y.slug));
  posts.forEach((p, k) => { p.newer = k === 0 ? null : posts[k - 1]; p.older = k === posts.length - 1 ? null : posts[k + 1]; });
  // tags
  const bySlug = new Map();
  const ownTags = (s) => {
    const seen = new Set();
    const out = [];
    for (const name of s.data.tags ?? []) { const sl = slugCached(name); if (!seen.has(sl)) { seen.add(sl); out.push(name); } }
    return out;
  };
  for (const p of posts) {
    p.tagRefs = [];
    for (const name of ownTags(p)) {
      const slug = slugCached(name);
      let tag = bySlug.get(slug);
      if (tag === undefined) { tag = { name, slug, url: `${base}/tags/${slug}/`, posts: [] }; bySlug.set(slug, tag); }
      tag.posts.push(p);
      p.tagRefs.push(tag);
    }
  }
  for (const s of sources) if (!s.post) s.tagRefs = ownTags(s).map((name) => bySlug.get(slugCached(name)) ?? { name, slug: slugCached(name), url: '', posts: [] });
  const tagList = [...bySlug.values()].sort((x, y) => y.posts.length - x.posts.length || byCodeUnits(x.slug, y.slug));
  // layouts
  const linkOf = (s) => (s === null ? null : { title: s.data.title, url: s.url, date: s.data.date ?? '', date_long: s.data.date === undefined ? '' : longCached(s.data.date) });
  const cardOf = (s) => ({
    title: s.data.title, url: s.url, date: s.data.date ?? '', date_long: s.data.date === undefined ? '' : longCached(s.data.date),
    summary: s.data.summary ?? '', excerpt: s.excerpt, reading_minutes: Math.max(1, Math.ceil(s.words / 200)),
    tags: s.tagRefs.map((t) => ({ name: t.name, slug: t.slug, url: t.url })),
  });
  const pageOf = (s) => ({
    ...cardOf(s), slug: s.slug, content: s.html,
    toc: s.toc.map((h) => ({ level: h.level, id: h.id, html: h.html })),
    newer: linkOf(s.newer ?? null), older: linkOf(s.older ?? null), is_post: s.post,
  });
  const cards = new Map(posts.map((p) => [p, cardOf(p)]));
  const site = { title: input.site.title, base_url: base };
  const allTags = tagList.map((t) => ({ name: t.name, slug: t.slug, url: t.url, count: t.posts.length }));
  const recent = posts.slice(0, input.site.recent).map((p) => cards.get(p));
  const render = (name, vars) => {
    const f = fns.get(name);
    return f === undefined ? null : f({ vars: { site, tags: allTags, recent, ...vars }, parent: null }, fns, 0, HELP);
  };
  const output = {};
  for (const s of sources) output[`${s.outDir}/index.html`] = render(s.layout, { page: pageOf(s) });
  const per = input.site.per_page;
  const pages = Math.max(1, Math.ceil(posts.length / per));
  const indexUrl = (k) => (k === 1 ? `${base}/` : `${base}/page/${k}/`);
  for (let k = 1; k <= pages; k++) {
    const html = render('index', {
      posts: posts.slice((k - 1) * per, k * per).map((p) => cards.get(p)),
      pager: { number: k, total: pages, url: indexUrl(k), newer_url: k === 1 ? '' : indexUrl(k - 1), older_url: k === pages ? '' : indexUrl(k + 1) },
    });
    if (html !== null) output[k === 1 ? 'index.html' : `page/${k}/index.html`] = html;
  }
  for (const t of tagList) {
    const html = render('tag', { tag: { name: t.name, slug: t.slug, url: t.url, count: t.posts.length, posts: t.posts.map((p) => cards.get(p)) } });
    if (html !== null) output[`tags/${t.slug}/index.html`] = html;
  }
  const tagsHtml = render('tags', {});
  if (tagsHtml !== null) output['tags/index.html'] = tagsHtml;
  for (const f of statics) {
    if (Object.hasOwn(output, f.path)) report.push(`shadowed ${f.path}: a built page has its path`);
    else output[f.path] = f.content;
  }
  // report
  const lines = [...report, ...broken].sort(byCodeUnits);
  const pageCount = sources.filter((s) => !s.post).length;
  lines.push(`built ${pageCount} pages, ${posts.length} posts, ${tagList.length} tags and ${statics.length} static files`);
  output['build-report.txt'] = `${lines.join('\n')}\n`;
  return output;
}
