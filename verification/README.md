# Verification of the infinitude statement

On 26 December 2026, the [Palomar preflight run](https://github.com/Hiphex/erdos-470-ii/actions/runs/51977833744) passed at [commit `7d4af8836ede2fdd9893d2f7517d5f7c931b4eca`](https://github.com/Hiphex/erdos-470-ii/tree/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca). The check ran in this repository with the [pinned Palomar workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/.github/workflows/submission.yml). The snapshot uses Lean 4.35.0 and Mathlib [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

## What passed

Comparator checked that [the proof](https://github.com/Hiphex/erdos-470-ii/blob/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca/Solution.lean) has the same type as [the statement](https://github.com/Hiphex/erdos-470-ii/blob/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca/Challenge.lean). Its sole target was `StatementCheck.exact_target`.

~~~lean
Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird}
~~~

Lean's kernel accepted the proof. The two additional checkers, con-ron and NanoDa, also accepted it. The [original machine report](mechanical-report.json) records the comparison in `comparator`, the kernel results in `comparator_log_tail` and `kernel_attempts`, and the commit in `source`. The report lists zero errors and zero warnings.

The preflight covers infinitude. The counting result has a [separate local axiom report](https://github.com/Hiphex/erdos-470-ii/blob/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca/verification.txt). Human review of the paper and registration with Palomar are separate steps.

## Reproduce the local checks

With Git and Elan installed, run these commands in a fresh directory.

~~~sh
git clone --branch palomar-470-ii --single-branch https://github.com/Hiphex/erdos-470-ii.git
cd erdos-470-ii
git switch --detach 7d4af8836ede2fdd9893d2f7517d5f7c931b4eca
lake exe cache get
lake build Solution
lake env lean --stdin < verification-input.txt
lake env leanchecker --fresh --verbose Solution
~~~

The [local replay log](kernel-replay.txt) records the last step. The commands above replay the solution in Lean. The [GitHub workflow](https://github.com/Hiphex/erdos-470-ii/blob/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca/.github/workflows/palomar-preflight.yml) also compares it with the statement and runs the additional checkers. The template in `Challenge.lean` contains a deliberate `sorry`. The solution never imports that template.

## Archive integrity

The unmodified `mechanical-report.json` came from the GitHub Actions artifact [`mechanical-report-preflight001`](https://github.com/Hiphex/erdos-470-ii/actions/runs/51977833744/artifacts/17923074353). Its ZIP had SHA-256 `fd5c50a0c17cb87bb81a7c32e91d503e7e3bd56540fa81d2f586524ece46384f`, matching GitHub's artifact digest. The [repository manifest](../SHA256SUMS.txt) gives the checksum of the extracted JSON so readers can check it after the hosted artifact expires.
