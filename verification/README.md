# Verification of the infinitude statement

Both public runs checked [the same snapshot](https://github.com/Hiphex/erdos-470-ii/tree/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca) on 26 December 2026. They used Lean 4.35.0, Mathlib [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and the [same pinned verification workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/.github/workflows/submission.yml).

| Run | Result | Original machine report |
| --- | --- | --- |
| [Project preflight](https://github.com/Hiphex/erdos-470-ii/actions/runs/51977833744) | Passed | [mechanical-report.json](mechanical-report.json) |
| [Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51980036941) | Passed | [palomar-report.json](palomar-report.json) |

These are public machine checks. They establish no claim of priority, peer review or registry acceptance.

## What passed

Comparator checked that [the proof](https://github.com/Hiphex/erdos-470-ii/blob/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca/Solution.lean) has the same type as [the statement](https://github.com/Hiphex/erdos-470-ii/blob/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca/Challenge.lean). Its sole target was `StatementCheck.exact_target`.

~~~lean
Set.Infinite {n : ℕ | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird}
~~~

Lean's kernel accepted the proof. The two additional checkers, con-ron and NanoDa, also accepted it. Each report records the comparison in `comparator`, the kernel results in `comparator_log_tail` and `kernel_attempts`, and the commit in `source`. Both reports list zero errors and zero warnings.

The comparison covers infinitude. The counting result has a [separate local axiom report](https://github.com/Hiphex/erdos-470-ii/blob/7d4af8836ede2fdd9893d2f7517d5f7c931b4eca/verification.txt).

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

Each report above is the unmodified JSON extracted from a public Actions artifact. The hashes of `Challenge.lean`, `Solution.lean` and `comparator.json` agree across both reports and match the files at the pinned commit. The [repository manifest](../SHA256SUMS.txt) gives the SHA-256 hashes of the extracted files.

The original ZIP hashes matched the digests supplied by GitHub. The reports above remain accessible after the hosted ZIP files expire.

| Original artifact | SHA-256 of ZIP |
| --- | --- |
| [Project preflight](https://github.com/Hiphex/erdos-470-ii/actions/runs/51977833744/artifacts/17923074353) | `fd5c50a0c17cb87bb81a7c32e91d503e7e3bd56540fa81d2f586524ece46384f` |
| [Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51980036941/artifacts/17924857328) | `cf0879307a7bc7c8af084f6a7978d478235f34c241210ec33f8c8d7163663c73` |
