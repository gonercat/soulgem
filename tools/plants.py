"""plants.py EXPORT OUTDIR ROOT...: write three false copies of a leanexport file into OUTDIR.

neg.ndjson   one theorem more: the negation of the first ROOT's statement, with that ROOT's proof
cut.ndjson   one theorem more: the first ROOT's statement, with its proof cut short by the last argument of its body
flag.ndjson  hasLargeElim is flipped on the last inductive type
Exits 1 if there is an axiom but the three standard ones, a ROOT is not there as a theorem, or a copy has no target.
Returns the numbers of constants and of declaration records (a mutual block is one), and the false declaration of each copy.
"""
import array
import collections
import json
import shutil
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DECLS = {"def", "thm", "opaque", "axiom", "quot", "inductive"}


def dump(record):
    return json.dumps(record, separators=(",", ":"), ensure_ascii=False).encode() + b"\n"


def main(src, out, *roots):
    names, decls, count = {0: ""}, [], collections.Counter()
    offsets, false_id, root, flag, offset = array.array("Q"), None, None, None, 0
    with open(src, "rb") as f:
        for line in f:
            r = json.loads(line)
            index = next((k for k in ("in", "ie", "il") if k in r), "")
            kind = next(k for k in r if k != index)
            count[kind] += 1
            if kind in DECLS:
                d = r[kind]
                if kind == "inductive":
                    decls += [(k, names[x["name"]]) for k in ("types", "ctors", "recs") for x in d[k]]
                    flag = offset, len(line)
                else:
                    decls.append((kind, names[d["name"]]))
                    if kind == "thm" and names[d["name"]] == roots[0]:
                        root = d
            elif index == "in":
                p = r[kind]
                names[r["in"]] = (names[p["pre"]] + "." if p["pre"] else "") + str(p.get("str", p.get("i")))
            elif index == "ie":
                assert r["ie"] == len(offsets), line[:200]
                offsets.append(offset)
                if kind == "const" and false_id is None and names[r["const"]["name"]] == "False":
                    false_id = r["ie"]
            offset += len(line)
        axioms, proved = {n for k, n in decls if k == "axiom"}, {n for k, n in decls if k == "thm"}
        if axioms - STANDARD or set(roots) - proved or None in (false_id, flag):
            sys.exit(f"FAILED: {src}: {len(proved)} theorems, without {set(roots) - proved or 'none'}; other axioms: {axioms - STANDARD or 'none'}")

        def node(i):
            f.seek(offsets[i])
            return json.loads(f.readline())
        chain, body = [], node(root["value"])
        while k := next((k for k in ("lam", "letE") if k in body), None):
            chain.append((k, body))
            body = node(body[k]["body"])
        if "app" not in body:
            sys.exit(f"FAILED: the body of {roots[0]} is {body}")
    name, expr = len(names), len(offsets)
    head = lambda s: {"in": name, "str": {"pre": 0, "str": s}}
    neg = [head("planted_false"),
           {"forallE": {"binderInfo": "default", "body": false_id, "name": name, "type": root["type"]}, "ie": expr},
           {"thm": {**root, "all": [name], "name": name, "type": expr}}]
    cut, last = [head("planted_cut")], body["app"]["fn"]
    for k, r in reversed(chain):
        cut.append({**r, k: {**r[k], "body": last}, "ie": expr})
        last, expr = expr, expr + 1
    cut.append({"thm": {**root, "all": [name], "name": name, "value": last}})
    for file, records in ("neg", neg), ("cut", cut):
        shutil.copyfile(src, f"{out}/{file}.ndjson")
        with open(f"{out}/{file}.ndjson", "ab") as f:
            f.writelines(map(dump, records))
    with open(src, "rb") as f, open(f"{out}/flag.ndjson", "wb") as g:
        while f.tell() < flag[0]:
            g.write(f.read(min(1 << 24, flag[0] - f.tell())))
        r = json.loads(f.read(flag[1]))
        t = r["inductive"]["types"][0]
        t["hasLargeElim"] = not t["hasLargeElim"]
        g.write(dump(r))
        shutil.copyfileobj(f, g, 1 << 24)
    return ({"constants": len(decls), "records": sum(count[k] for k in DECLS)},
            {"neg.ndjson": "planted_false", "cut.ndjson": "planted_cut", "flag.ndjson": names[t["name"]]})
