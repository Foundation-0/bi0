#!/usr/bin/env python3
"""Build the research-DAG manifest that `aletheia research-verify` checks.

Each number in the short report below is tied, byte for byte, to the place
in a receipt file where that number was written by the script that computed
it. The verifier then confirms that every cited number really is at that
place in a file with that SHA-256.

    python3 -I -B manifests/build_research_dag.py            (from the expedition root)
    PYTHONPATH=<aletheia checkout> python3 -m aletheia research-verify \
        --check manifests/research_dag.v1.json --primary-docs manifests/research_dag_primary_docs.json

Standard library only. Written by an AI agent.
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

DOCS = {
    "genetic_code_receipt": "probes/biology/genetic_code_receipt.json",
    "rumer_null_receipt": "probes/biology/rumer_null_receipt.json",
    "trait_tables_receipt": "probes/biology/trait_tables_receipt.json",
    "mutualistic_webs_receipt": "probes/biology/mutualistic_webs_receipt.json",
    "bridges_receipt": "probes/convergence/bridges_receipt.json",
}

# (claim id, track, document, text around the number in the document, the number, oracle class)
CLAIMS = (
    ("c_code_cost", "t_code", "genetic_code_receipt", '"polar_cost": "136591/26300"', "136591/26300", "exact"),
    ("c_code_lump", "t_code", "genetic_code_receipt", '"sum_squares": "77/54"', "77/54", "exact"),
    ("c_code_hits", "t_code", "genetic_code_receipt",
     '"exact_chance_of_at_least_that_many_under_uniform_null": "49123327952016423/12907507911160000000000"',
     "49123327952016423/12907507911160000000000", "exact"),
    ("c_rumer_all", "t_code", "rumer_null_receipt", '"share": "347/715"', "347/715", "exact"),
    ("c_rumer_nested", "t_code", "rumer_null_receipt", '"share": "61/85"', "61/85", "exact"),
    ("c_traits_b1", "t_traits", "trait_tables_receipt", '"p_value": "7/400"', "7/400", "sampled"),
    ("c_traits_a4", "t_traits", "trait_tables_receipt", '"value": "598/717"', "598/717", "exact"),
    ("c_webs_w1", "t_webs", "mutualistic_webs_receipt", '"share": "135/149"', "135/149", "sampled"),
    ("c_webs_w3", "t_webs", "mutualistic_webs_receipt", '"share": "26/149"', "26/149", "sampled"),
    ("c_bridge_lump", "t_bridges", "bridges_receipt", '"1": "1/3"', "1/3", "exact"),
)

REPORT = (
    "Living systems expedition, pilot results, not reviewed by a person. "
    "Genetic code: the standard code has mean squared polar requirement change {c_code_cost} over point substitutions; "
    "its codon chain is not exactly lumpable to amino acids, with sum of squared deviations {c_code_lump}; "
    "natural reassignments land on a neighbouring amino acid far more often than a uniform draw would, exact chance {c_code_hits}. "
    "Rumer exchange: an exchanging relabelling exists for a share {c_rumer_all} of all equal-sized splits of the box grid "
    "and for a share {c_rumer_nested} of the nested choices. "
    "Trait tables: on the sealed part the surface-law exponent is not rejected at the planned level, permutation p value {c_traits_b1}; "
    "PanTHERIA longevity is at most the AnAge value in a share {c_traits_a4} of compared species. "
    "Mutualistic networks: under the fixed fill null a share {c_webs_w1} of networks are more nested than chance; "
    "under the fixed degree null a share {c_webs_w3} are less nested than chance, which the plan did not predict. "
    "Convergence: the continuum lumpability function returns {c_bridge_lump} for the standard code chain, equal to this expedition's own value."
)

# (track id, scope, recorded steps). A step is one recorded stage with its own
# output: a plan, a calibration, a run with a receipt, a three-mode replay,
# an independent re-computation, a build. The counts are of what was done.
TRACKS = (
    ("t_code", "genetic code structure, exact", 6),         # probe, replay, check_001, rumer null, guard test + mutation, advocate
    ("t_traits", "trait table census and preregistered scaling tests", 6),   # plan, self-test, dev, verdict, replay, check_002
    ("t_webs", "preregistered nestedness of mutualistic networks", 6),       # plan, calibration, stopped run + amendment, verdict, replay, check_003
    ("t_identities", "Lean identities for selection, saturation and scaling", 3),  # build, axiom print, table literal check
    ("t_bridges", "executed links to sibling repositories", 4),              # three links, replay
)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    docs = {k: (ROOT / v).read_bytes() for k, v in DOCS.items()}
    report = REPORT
    spans = {}
    # fill the placeholders left to right so byte offsets are final
    while True:
        starts = [(report.find("{" + c[0] + "}"), c) for c in CLAIMS if "{" + c[0] + "}" in report]
        if not starts:
            break
        pos, claim = min(starts)
        token = claim[4]
        report = report[:pos] + token + report[pos + len(claim[0]) + 2:]
        spans[claim[0]] = (pos, pos + len(token))
    report.encode("ascii")
    citations = []
    for cid, _track, doc, context, token, oracle in CLAIMS:
        raw = docs[doc]
        at = raw.find(context.encode("ascii"))
        if at < 0:
            print("FAIL context not found for", cid)
            return 2
        start = at + context.index(token)
        end = start + len(token)
        if raw[start:end].decode("ascii") != token:
            print("FAIL token mismatch for", cid)
            return 2
        citations.append({
            "claim_id": cid, "claim_kind": "numeric",
            "start_byte": spans[cid][0], "end_byte": spans[cid][1],
            "doc_id": doc, "url_or_path": DOCS[doc],
            "snapshot_sha256": sha(raw), "primary_excerpt_sha256": sha(raw[start:end]),
            "primary_start_byte": start, "primary_end_byte": end,
            "source_tier": "primary_code_or_paper", "oracle_class": oracle, "novelty_tag": "N0",
        })
    manifest = {
        "schema_version": "aletheia.research_dag.v1",
        "report_text": report,
        "planned_track_ids": [t[0] for t in TRACKS],
        "tracks": [{"track_id": tid, "scope": scope, "steps_used": steps, "budget_max_steps": 12,
                    "fan_out_min": 3, "fan_out_max": 5, "status": "COMPLETED"} for tid, scope, steps in TRACKS],
        "dag_nodes": [t[0] for t in TRACKS],
        "dag_edges": [["t_code", "t_bridges"], ["t_identities", "t_bridges"],
                      ["t_traits", "t_identities"], ["t_code", "t_identities"]],
        "gap_handoffs": [],
        "required_claim_ids": [c[0] for c in CLAIMS],
        "sources_gathered": list(DOCS),
        "citations": citations,
        "conflicts": [],
        "unresolved_section": [],
        "reflection": {"research_loop_count": 2, "max_research_loops": 3, "is_sufficient": True,
                       "knowledge_gaps": []},
        "rtl_artifacts": [],
        "harness_integrity": {
            "required_checks": ["primary_sha256", "runner_strips"],
            "executed_checks": ["primary_sha256", "runner_strips"],
            "stripped_checks": [],
            "runner_claimed_pass": True,
        },
    }
    (ROOT / "manifests" / "research_dag.v1.json").write_text(
        json.dumps(manifest, indent=1, sort_keys=True) + "\n", encoding="ascii")
    (ROOT / "manifests" / "research_dag_primary_docs.json").write_text(
        json.dumps({k: v.decode("ascii") for k, v in docs.items()}, sort_keys=True) + "\n", encoding="ascii")
    print("wrote manifests/research_dag.v1.json with", len(citations), "citations")
    return 0


if __name__ == "__main__":
    sys.exit(main())
