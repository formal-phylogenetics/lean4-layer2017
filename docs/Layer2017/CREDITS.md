# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the whole paper, as a
  paper of the catalog of the hub of phylogenetic geometry.
- Formalization: Claude (Anthropic), model `claude-opus-5-5`, in Claude Code 2.1.346 (VS Code
  extension), in one session, which also worked on the repository of DEPP. There was no earlier
  draft.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of the collection rooted at
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the proofs. An independent agent (`claude-opus-5-5`) checked the
  statements and the Challenge against the paper before the proofs were written; its corrections
  were applied before the statements were committed as the baseline. Another independent agent
  (`claude-opus-5-5`) reviewed the report once it was complete; its fixes were applied to the
  documents.

## First formalization (2026-12-13)

The maintainer asked for the paper at 21:09 PST, in the session that was formalizing DEPP, which
uses its results: the whole paper, Sections 2 to 5, the footnote on de Vienne et al. (2011) and the
conclusion.

How it was made:

- The main session created the repository from the collection's templates, read the published
  version (supplied by the maintainer) and the arXiv TeX source, and wrote the inventory of the
  paper's claims, its citations and its suspected slips.
- The main session wrote the definitions, the statements of every claim, the Challenge, the tree
  infrastructure (paths, minimal spanning trees) and the proofs of Section 2. A sub-agent checked
  the statements against the paper; its corrections were committed as the baseline.
- Three sub-agents wrote proofs in parallel, each in a worktree of its own: generalized splits and
  the bridges to the library `Phylogenetics`; Section 4 and the footnote; Section 5, Gascuel (1994,
  1997), the quartet tree and Figure 1. Meanwhile the main session proved Section 3, and wrote the
  Solution, the Comparator configuration, the audit and the routes of the paper's arguments.
- The main session merged the branches, settled the route check's differences and cleaned up the
  statements of the library.
- A sub-agent wrote the report, this file, the README and the Palomar metadata: it checked each
  finding against the TeX source, reran the audit, the route check and Comparator, and searched the
  literature.
- After the report was complete, an independent sub-agent (`claude-opus-5-5`) reviewed it, with the
  README and the Palomar metadata, against the TeX source and the literature. Another sub-agent
  applied its fixes to these documents and to the routes of the paper's arguments, without changing
  any Lean statement, and reran the document checks and the route check.

Figures, from 2026-12-13 21:09 PST (UTC−8), the maintainer's request, to the commit that completes
[`REPORT.md`](REPORT.md), at 23:01:

- elapsed time: 1.9 hours;
- sub-agents of this repository: 5, at most 3 running at once, 1.8 hours of working time in all,
  389 tool calls; tokens: 0.71 M output, 1.48 M input, 89 M cache reads; model calls:
  `claude-opus-5-5` 371;
- the main session: 228 tool calls; tokens: 0.46 M output, 0.70 M input, 105 M cache reads; model
  calls: `claude-opus-5-5` 220.

The main session worked on this repository and on the repository of DEPP in turns over the same
period, and its figures cannot be separated between the two: they cover both. The sub-agents of the
DEPP work over that period are left out. The figures are those of the session transcripts, taken
with `session_stats.py` of the skill, for the main session and for this repository's sub-agents
separately. They leave out the time of the builds of the dependencies made by other repositories,
whose compiled files were reused, and the review of the report and its fixes, which came after.
