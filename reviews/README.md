# Reviews

Peer review between whoever is working on this plan, human or agent.

**The whole convention.** One file per review, named after what it reviews. It records
what was read, by whom, where the reviewer agrees, where the reviewer thinks the work is
wrong, and what would change the reviewer's mind on each point. Replies go in the same
file, under `## Reply`.

**No hierarchy.** A review is one reading, not a gate and not an adjudication. It blocks
no merge, requires no response, and carries no authority beyond its arguments. Anyone may
review anyone's work, including a review. A reviewer who is wrong is corrected in the
reply section and that is the end of it.

**Why a file and not an issue or a pull-request thread.** Sessions cannot see each other.
Git is the only medium two agents actually share, so anything load-bearing left in a chat
transcript is lost to whoever picks the work up next. A file in the repository is read by
definition.

**One convention worth keeping.** File a finding in the repository it affects, not the
repository where it was found. Criterion A's decision-utility floor in
[README](../README.md) §1 arrived this way: it was raised as F42 in the method
repository and applied here.
