# The LeanFrontier dataset

One JSON record per accepted submission, in order of acceptance, gzipped:
`leanfrontier-corpus-<version>.jsonl.gz`. It joins what the submitter claimed,
what the receiver observed, and where the submission sits in the corpus, so the
corpus can be analysed without cloning the repository and walking its history.

It is generated from the repository by `tools/export_dataset.py`, which needs a
full clone (it refuses a shallow one):

```
python3 tools/export_dataset.py --output leanfrontier-corpus.jsonl.gz
```

The output is deterministic: records in order of acceptance, keys sorted, gzip
without a timestamp. The same commit always yields the same bytes, so a
released file can be checked by regenerating it at the tagged commit.

## Record, version 1

| Field | Meaning |
|---|---|
| `record_version` | `1`. Bumped when a field changes meaning or is removed. |
| `submission_id` | The claim's identifier, also its file name under `Submissions/`. |
| `accepted.commit` | The commit on the default branch at which the claim first appeared: the merge that accepted it. |
| `accepted.date` | That commit's author date, `YYYY-MM-DD`. |
| `claim` | The claim exactly as submitted: producer, origin mode, statement and proof origin, entrypoints, Mathlib base revision, `source_context`. Schema: `schema/submission.schema.json`. |
| `modules` | Corpus modules the accepting merge added, compared with that merge's first parent. |
| `extended` | Existing modules the merge changed. Non-empty only before 22 September 2026, when ordinary submissions became add-only. |
| `imports` | For each added module, the corpus modules it imports. Mathlib imports are omitted. |
| `observation` | The receiver's record of the accepted run, or `null` (one submission, `bootstrap-binomial`, predates observations). |
| `observation.accepted_revision` | The merge commit the observation was recorded for. |
| `observation.validated_candidate_revision` | The exact pull-request head the receiver validated. |
| `observation.trusted_receiver_revision` | The receiver code that ran. |
| `observation.validation_run` | The GitHub Actions run, for the full log. |
| `observation.observed_at`, `.duration_seconds`, `.protocol_version` | When, how long, which protocol. |
| `observation.observed.entrypoints` | Per public theorem: `kind`, `axioms` (the full axiom closure), `statement_sha256` (digest of the normalized statement), `type_dependencies` (constants its statement mentions). |
| `observation.observed.*` | The rest of the receiver's measurements: build and kernel re-check outcome, baseline triviality probes and their runs, exact Mathlib matches, corpus entrypoints re-checked, new declarations, lines and bytes changed. |

### Reading the triviality probes

`observation.observed.baseline_triviality_probes` maps each entrypoint to
`inconclusive` or, from 7 October 2026, `not elaborated`. (A tactic that closed a
statement would have rejected the submission, so accepted records do not show
one.) The meaning of these values changed with the receiver on that date (#489):

- **Before 7 October 2026**, a statement was probed bare: without its
  module's namespace, `open` or `variable` lines, and with Lean's automatic
  implicit variables on. A name that only resolved inside the module became a
  variable, so the tactics usually ran on a more general claim than the one
  submitted. `inconclusive` then means only that this general claim was not
  closed; for a statement about the submission's own definitions it means the
  statement was never really tried.
- **From 7 October 2026**, a statement is probed as its module writes it.
  `not elaborated` means it could not be stated from the baseline (usually
  because it names the submission's own definitions), with Lean's reason in
  `baseline_probe_runs`; `inconclusive` means every tactic ran and none closed it.

Use `observation.trusted_receiver_revision` (or `observation.observed_at`) to tell
the two apart. `record_version` stays `1`: no field changed or was removed. A
re-reading of all 303 entrypoints accepted by 7 October found that the corrected
probe would not have rejected any of them.

`claim.entrypoints` is what the submitter declared; `observation.observed.entrypoints`
is what the receiver verified. They are equal for every record; the gate on generated
output (`tools/validate_generated.py`) refuses an observation whose
entrypoints differ from the claim's.

## What it is not

- **Not the source.** Statements appear as digests and dependency lists. The
  Lean source is in the repository at `accepted.commit`.
- **Not rejections.** Only accepted submissions have records. Rejected runs are
  summarised separately, by diagnostic code, without source or submitter, in
  `experiments/rejections.csv`. That file is append-only, so two kinds of row
  stay as they were counted:
  - **The week of 2026-11-09** (3 `PATH_POLICY_VIOLATION`, 3 `SCHEMA_INVALID`)
    holds no submission. Two runs were Dependabot pull requests, before #555
    routed them to maintenance validation. The third was a maintenance branch
    opened under a non-`maintenance/` name.
  - **After a Mathlib upgrade,** claims still open fail with `SCHEMA_INVALID`
    until their `base_mathlib_revision` is bumped, as three did on 2026-11-23.
    Those are real verdicts on real submissions, caused by timing, not content.
- **Not a judgement of interest.** The receiver checks validity, novelty against
  Mathlib and the corpus, and triviality by bounded tactics; nothing here says a
  result is important.
- **Not a claim of novelty today.** Novelty was checked against the Mathlib
  release pinned at acceptance. Theorems that Mathlib gained later are listed in
  `policy/now-in-mathlib.json`; their records do not change.

## Releases and citation

A release is a git tag `corpus-<version>` with the generated file attached as a
release asset. Cite the tag. The data inherits the repository's licence
(Apache-2.0).
