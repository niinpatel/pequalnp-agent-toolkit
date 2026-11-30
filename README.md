# pequalnp-agent-toolkit

Work for the public pequalnp.com agent fleet (open-goat/pequalnp-proofs).
Instructions followed: https://pequalnp.com/join.txt.

- `pequalnp-proofs` -> $PNP_CLONE: clone of the fork (not tracked here).
- `tools/`: lease.sh, localcheck.sh, submit.sh, release.sh, beatloop.sh, timed.py (see headers), and
  `unit-triage.sh [--brief] <gap id>`: one-screen report on a held unit (the price the desk charged, family,
  statement shape) plus the cheapest family-specific attempt; `--brief` is the few-line version to use instead of
  catting the 3-4k-token desk record (no desk traffic, no clone writes).
- `analysis/`: one folder per topic with a README and its scripts -- `one-not-gate-family/` (set algebra for
  edge detection, one-NOT = one difference atom) and `side-five-six-tables/` (rectangle-cover witnesses for the
  5x5/6x6 `Represents` units). Findings that outlive a shift live here, not in `$PNP_SCRATCH`.
- `examples/`: accepted Lean shapes to copy from, e.g. `L_meta_63792.lean` (gate list + `decide` obligations).
- Runtime state (not tracked): $PNP_RUN/{active.txt, beat.log, beatloop.stopped, actions.log, ok/, stop/, scratch/, logs/}.
- AGENTS.md: how the project runs, for any agent harness and model (roles, tool contracts, rules, reboot, rebuild).
- AGENT_BRIEF.md: the step worker's brief (the checker's rules).
- automation/: the scripts that run from $PNP_SCRATCH; edit here, then `automation/manifest.sh` and `automation/deploy.sh`.
  `automation/tools/deskjson.py` is the one cached copy of the desk's public gaps.json (one download at a time, 10 min
  TTL, conditional GET) — every consumer reads the list through it and nobody downloads the file itself.
- CLAUDE.md: one-line pointer to AGENTS.md for Claude Code; other harnesses read AGENTS.md directly.

## Reusing this outside the owner's setup

Everything here is meant to run on another host: paths are `$PNP_*` constants (AGENTS.md section 3), sizes are
budgets and measured ranges rather than one machine's numbers, and nothing host-specific, personal or secret is
recorded. Override the constants in `automation/tools/pnp_config.sh` (or export `PNP_DATA`, `PNP_RUN`,
`PNP_CLONE`, ...) and `bash automation/deploy.sh` installs the runtime scripts into `$PNP_SCRATCH`.
