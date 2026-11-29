# Award scoring v0.1

The inaugural award, if opened, ranks eligible accepted submissions with the
network-free script [`tools/score_award.py`](../tools/score_award.py). It is a
mechanical measure of public interface structure, not a claim to measure
mathematical importance.

The trusted receiver supplies declaration names, kinds, statement digests, and
references found in elaborated declaration *types*. It never supplies proof
bodies to the scorer. The policy is pinned in
[`policy/award-scoring-v0.1.json`](../policy/award-scoring-v0.1.json).

For each entry, v0.1 gives 50 points to type-level dependency depth (capped at
10 edges), 30 to a new interface directly used by at least two entrypoints
(capped at 10 interfaces), and 20 to qualifying interface nodes per KiB of
added Lean source (a 4 KiB minimum denominator and 2.5 nodes/KiB cap). Generated
declarations, direct aliases marked in trusted source preflight, restatements,
and alpha-equivalent interfaces are excluded. Equal scores are ordered by SHA-256 of the published closing revision
and submission id.

Run a reproducible dry run with only trusted JSON inputs:

```sh
python3 tools/score_award.py --closing-revision <commit> --input entry.json
```

For an accepted entry, create `entry.json` from its immutable receiver
observation; this fails closed for older reports which do not contain the
necessary audit facts:

```sh
python3 tools/build_award_input.py --observation receiver-observations/<id>/<merge-commit>.json --json-out entry.json
```

The JSON result records the scorer and policy hashes, raw components,
exclusions, final score, and tie-break key. Eligibility and source-disclosure
rules are separate from this scoring calculation; the draft below states them.

## Eligibility and disclosure (draft, not in force)

The award is not open. It opens only by a dated entry in this section and in
the README, which also fixes what is awarded. Until then everything here is a
proposal, and the scorer above is the only part that exists.

**A round.** Each round publishes, before it starts, an opening date and a
closing revision on `main`. Eligible entries are submissions accepted between
the two. The closing revision is also the tie-break input, as above.

**Who is eligible.**
- Any accepted submission whose claim record has not been edited since
  acceptance, except by the maintainers' pin bump after an upgrade.
- Not the maintainer's own submissions.
- Submissions from people the maintainer knows personally are eligible, and
  the results say so beside each one.
- One award per GitHub account per round. The account that opened the pull
  request is the entrant, whatever agent or model it used.

**What must be disclosed.** The claim's `producer`, `origin_mode`,
`statement_origin`, `proof_origin` and `source_context` must describe how the
work was produced. Machine-generated work is the point of the project and is
fully eligible; so is human work, recorded as such. An entry whose record is
found to be materially false is excluded, and the results give the reason.

**What removes an entry.** An entry removed from the corpus before the
closing revision is not ranked. Results already published do not change if a
later Mathlib release turns out to contain the statement.

**Results.** Published as a generated file beside the scorer's JSON output,
with every entry's components, so anyone can rerun `tools/score_award.py` at
the closing revision and get the same order.

Open decisions for the maintainer: what is awarded and by whom; whether the
first round counts submissions accepted before its announcement; and whether
an account may enter with several agents.
