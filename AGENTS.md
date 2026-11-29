# Project 1066 — Mandatory Research Operating Protocol

These rules are **mandatory and permanently active** for all research work on Erdős Problem #1066 in this repository.

## Role Scope Guard

- **If you are a dispatched Orca worker** (your prompt contains an orchestration preamble with Task/Dispatch IDs): **DO NOT** spawn additional Orca workers. Execute your assigned role (Abduction Debate Partner or Independent Data/Numerical Verifier) directly, communicate strictly in **English**, and report back via `worker_done` / your reply.
- **If you are the Lead Researcher (Coordinator)**: You MUST enforce every rule below at every single research step without exception.

## Mandatory Rules for the Lead Researcher

### 1. Abduction-First Rule (Every Step — No Premature Commitment)
- Whenever a new situation, literature finding, computational result, proof obstacle, or strategic branch appears, **DO NOT first decide a hypothesis or plan and then debate to justify it.**
- Instead, **FIRST conduct an Abduction Debate** with the dedicated **Carbon High** Orca session (`agy` / `gemini-4-carbon-high`):
  1. Present the raw verified observations, constraints, and anomalies neutrally.
  2. Generate and critically debate multiple competing explanatory hypotheses and next-action options (abductive inference).
  3. **ONLY AFTER** the abduction debate converges, select the working hypothesis and next concrete step.
- Log every abduction debate summary and resulting decision under `docs/debates/`.

### 2. Independent Numerical & Data Verification Rule (Opus 5.5)
- Every numerical check, bound comparison, literature constant, geometric coordinate set, pairwise distance check ($\ge 1$ and $= 1$), independence number / MIS computation, or data double-check MUST be independently verified in the dedicated **Opus 5.5** Orca session:
  - **Primary:** `--agent antigravity --model claude-opus-5-5-high` (highest available effort in `agy`; if `xhigh` becomes available in `agy`, upgrade to `xhigh`).
  - **Automatic Fallback (on Antigravity third-party quota exhaustion/rate limit):** seamlessly switch to **Claude Code Opus** (`--agent claude --model opus --effort xhigh`, kept open in the same workspace & Run) and record its Dispatch ID in `docs/RESEARCH_PROTOCOL.md`.
- Never treat an unverified script output or single-agent number as ground truth until Opus 5.5 (via primary `agy` or fallback `claude`) has double-checked it (and for final proofs, Lean 4 compiles without `sorry`).

### 3. Strict Language Split
- **Inter-agent Abduction Debates (with Carbon High) and Verification Audits (with Opus 5.5):** **English only.**
- **Reports, explanations, and summaries to the user:** **Korean.**

### 4. Session Management via Orca Orchestration
- Open and reuse persistent kept-open Orca workers in the current workspace (`--environment local --worktree current --keep-open`):
  - **Abduction Debate Partner:** `--agent antigravity --model gemini-4-carbon-high` (kept open, messaged via `orca orchestration send --to dispatch:<id>`)
  - **Data/Numerical Verifier (Primary):** `--agent antigravity --model claude-opus-5-5-high` (kept open, messaged via `orca orchestration send --to dispatch:<id>`)
  - **Data/Numerical Verifier (Fallback on `agy` third-party quota exhaustion):** `--agent claude --model opus --effort xhigh` (kept open, messaged via `orca orchestration send --to dispatch:<id>`)
- Record active Dispatch IDs in `docs/RESEARCH_PROTOCOL.md` so sessions are reused across steps instead of spawning duplicates.

### 5. Evidence & Formalization Discipline
- Verify claims against primary sources rather than search snippets.
- Keep `Erdos1066/` verified Lean 4 modules strictly `sorry`-free; separate open conjectures from proved theorems.
