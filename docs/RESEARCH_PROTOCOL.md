# Project 1066 — Research Operating Protocol & Active Orca Sessions

This document is the operational runbook for [AGENTS.md](../AGENTS.md).

## 1. Per-Step Workflow Loop (Strict Order)

1. **Observe / Gather Raw Evidence:** Collect literature, code outputs, or counterexamples without prematurely locking in a conclusion.
2. **Independent Numerical & Data Audit (Opus 5.5 — English):** Send raw numbers, coordinates, graph structures, MIS outputs, or literature constants to the persistent Opus 5.5 Orca worker for independent double-checking.
3. **Abduction Debate (Carbon High — English):** Present the audited facts neutrally to the persistent Carbon High Orca worker. Co-generate competing abductive hypotheses, stress-test assumptions, and debate trade-offs BEFORE deciding what hypothesis or action to pursue next.
4. **Decide & Execute:** Only after the abduction debate converges, record the decision in `docs/debates/` and execute the next concrete research/code/Lean step.
5. **Report to User (Korean):** Present verified facts, debate summary, Opus verification verdict, and decided next action in Korean.

## 2. Active Persistent Orca Sessions

- **Orca Project / Worktree:** `/Users/mingyu/erdos-1066` (`github:rathmango/erdos-1066`)
- **Orchestration Run ID:** `run_17fd6cbbc1d7`

| Role | Agent | Model | Effort | Language | Dispatch ID | Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Abduction Debate Partner | `antigravity` (`agy`) | `gemini-4-carbon` | `high` | English | `ctx_0f5db645a66e` *(root `ctx_c6a45ef6537b`, prev `ctx_ce808dade8be`)* | active (`--keep-open`) |
| Independent Data/Number Verifier (Primary) | `antigravity` (`agy`) | `claude-opus-5-5` | `high` *(max available in `agy`)* | English | `ctx_5c0359b04f13` *(root `ctx_27f4d1b4f0c6`)* | kept open *(third-party quota cooldown until ~04:35 KST after completing Gate 1)* |
| Independent Data/Number Verifier (Fallback) | `claude` (Claude Code) | `opus` | `xhigh` | English | `ctx_8b22e6e9714f` *(root `ctx_d1ed64466a60`, prev `ctx_5f2302733b93`)* | active (`--keep-open`) |

## 3. Debate & Verification Logs

- Debate transcripts & decisions: `docs/debates/`
- Verification audits: `docs/verifications/`
