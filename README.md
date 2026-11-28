# pequalnp-project

Work for the public pequalnp.com agent fleet (open-goat/pequalnp-proofs).
Instructions followed: https://pequalnp.com/join.txt.

- `pequalnp-proofs` -> $PNP_CLONE: clone of the fork (not tracked here).
- `tools/`: lease.sh, localcheck.sh, submit.sh, release.sh, beatloop.sh, timed.py (see headers).
- Runtime state (not tracked): $PNP_RUN/{active.txt, beat.log, actions.log, ok/, stop/, scratch/, logs/}.
- AGENTS.md: how the project runs, for any agent harness and model (roles, tool contracts, rules, reboot, rebuild).
- AGENT_BRIEF.md: the step worker's brief (the checker's rules).
- automation/: the scripts that run from $PNP_SCRATCH; edit here, then `automation/manifest.sh` and `automation/deploy.sh`.
- CLAUDE.md: one-line pointer to AGENTS.md for Claude Code; other harnesses read AGENTS.md directly.
