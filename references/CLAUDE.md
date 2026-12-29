# references/

The local document corpus for the CAS-in-Haskell project. **178 documents, ~835 MB**, plus 12 text sidecars (11 OCR, 1 from a DjVu text layer).

Read [`../notes/cas-haskell-bibliography.md`](../notes/cas-haskell-bibliography.md) and
[`../notes/cas-haskell.md`](../notes/cas-haskell.md) for *what to read and why* — the annotated
reading list, the difficulty ratings, and the staged build plan. Come here for *the files*.
[`../notes/CLAUDE.md`](../notes/CLAUDE.md) carries the rules for editing those two documents.

[`downloaded-references-summary.md`](./downloaded-references-summary.md) is the index: every file,
its citation, its provenance URL, page count, and size. **It is the authority on what exists here.**
[`missing-documents.md`](./missing-documents.md) is the counterpart: what is cited but *not* held,
what was tried, and which files are present but unreadable (image-only scans, lossy OCR).

## Layout

| Directory | Contents |
| :--- | :--- |
| `papers/textbooks/` | The CAS canon — Cohen I/II, Geddes (with the Springer page carrying its blurb), von zur Gathen & Gerhard, Bronstein, A=B, Zippel, Davenport; the three summation papers (Karr ×2, Schneider) that fill A=B's gap; what the code's Gröbner, resultant and integer algorithms cite (Becker & Weispfenning, Gebauer & Möller, Giovini et al., H. Cohen, Sorenson & Webster, Brent); and Axiom Vol. 0 in both the Springer 1992 edition and the FriCAS regeneration, plus the literate volumes |
| `papers/term-rewriting/` | Baader & Nipkow, Terese, Klop, the Abramsky handbook, the Rascal paper |
| `papers/foundations/` | Richardson's undecidability result; Baker on linear forms in logarithms (his 1975 book and the four *Mathematika* papers); Swierstra and Bahr on composing data types, plus Wadler's blog verdict on the former |
| `papers/pattern-matching/` | Krebber's thesis and the two MatchPy papers; Benanav on AC-matching complexity and Eker on the algorithm; both Bachmair AC-discrimination-net papers; the two SMP papers and three volumes of the 1981 SMP manual |
| `papers/cas-architecture/` | SymPy, GiNaC, Fateman on Mathematica/MockMMA, the Rubi and Symbolica writeups (incl. Symbolica's licence and its home page in three states — current, 2023, 2025), a CAS-scoping thesis, the Expreduce and Symja READMEs, and Wikipedia's *Wolfram Language* article |
| `papers/haskell/` | Ishii's typed CAS, Zhu on hash consing, numeric-prelude and numhask, Penner and Milewski on `Fix`/`Free`, Olah's HaskSymb (post *and* README), the `poly`, `dumb-cas`, `sbv`, `algebra`, `constructive-algebra` and `effectful` package pages |
| `papers/wolfram-language/` | The Wolfram evaluation/attributes/values documentation, plus the scoping, control-flow, pattern and infinity pages — the behavioral spec to implement against — and Wolfram's Terms of Use and Mathematica licence, which bound how the documentation may be used as a test corpus |
| `papers/web-articles/` | Blog posts and course sites: opinion and build-logs, not specifications |
| `bronstein-volume-2/` | Integration of algebraic functions — what Bronstein's unpublished second volume would have covered: Trager's thesis, Davenport's monograph, Bronstein's tutorial, 1990 paper and lazy-Hermite report, Risch's 1970 announcement, Raab & Singer's 2022 volume (Risch's 1968 report revised, Trager's thesis typeset), the papers those rest on (Bertrand, van Hoeij, the EUROSAM'79 pair, the ISSAC'91 paper, Davenport 1984, Hardy), the function-field background (Chevalley, Bliss, Stichtenoth, Fulton, both of Weil's 1948 volumes), later work (Kauers, Chen et al., Blake ×3, Miller, Hess, Combot, Masser & Zannier, Schultz, Raab's thesis), sources for the gaps a book on the subject would have (Risch 1969, van Hoeij on parametrisation ×2, Chebyshev 1853, Cantor, Duval, Kaltofen, Chèze & Lecerf; then Sendra–Winkler–Pérez-Díaz on rational curves, Zannier's ICM survey, Serre & Tate, Shimura & Taniyama and Katz and Deuring on good reduction and torsion, Duval 1991, Zassenhaus, Ford's thesis, Gianni & Trager, de Jong, Greuel et al. and Böhm et al. on integral closure, Coates, Volcheck, Lützen's *Liouville*, Bronstein's AAECC paper, Du & Raab), the FriCAS implementation-status page, Abramov's obituary, and a guide to all of it. Nine of its PDFs need their text sidecars. Beside `papers/`, not in it |

Each directory has its own `CLAUDE.md` with a per-file annotation saying what to read it *for*.

## Conventions

- Filenames: `author####_slug.ext`, lowercase, underscores. Multiple authors get the first two or
  three joined by `_` (`geddes_czapor_labahn1992_…`). Authorless web sources use a site or product
  prefix instead (`wolfram_ref_…`, `axiom_bookvol…`, `symbolica_…`).
- PDFs are the published version wherever one exists.
- `.html` files are single-file `curl` captures — of the live page, or of a Wayback snapshot where
  the live page is gone or bot-gated, which the summary row always says. The original **22** were
  fetched **2026-08-29**; **16** on **2026-08-30** — ten in the second validation round (the
  eight README/package/licence captures that anchor verbatim quotes, plus `pickering2014_*` and
  `sympy_docs_*`), four in the third (`symbolica_home`, `symbolica_home_2023_wayback`,
  `wikipedia_wolfram_language`, `numhask_hackage`), and two in the fourth
  (`springer_geddes_book_page`, `symbolica_home_2025_wayback`); **1** on **2026-08-31**, in the fifth
  (`sbv_docs_data_sbv`), **2** on **2026-09-01**, in the eighth (`algebra_hackage`,
  `constructive_algebra_hackage`), **14** Wolfram documentation pages on **2026-09-25**
  (scoping, control flow, patterns, infinities), and **2** Wolfram legal pages on **2026-09-27**
  (`wolfram_terms_of_use`, `wolfram_mathematica_license`), **1** on **2026-11-11**
  (`effectful_hackage`), and **1** supplied on **2026-11-12** (`fricas_wiki_…`, in
  `bronstein-volume-2/`). The summary gives the date per file. They have no
  CSS and no images, but the full text is present — read them with `sed -e 's/<[^>]*>/ /g'` or
  `pandoc -t plain`, not by eye.
- `.pamphlet` files are Axiom's literate LaTeX+SPAD sources; plain text, readable directly.

## Rules

1. **Adding, moving, or deleting a file means updating `downloaded-references-summary.md` and the
   directory's `CLAUDE.md` in the same change.** A stale index is worse than no index.
2. **Every citation in the bibliography resolves to something here — a held file, or a row in the
   summary's "Not obtained" table** with the route tried and the reason. This applies when a source
   is *added* to the bibliography, not only when a fetch fails: adding a citation without attempting
   to obtain it is how five sources ended up cited but unaccounted for. Never let a gap disappear
   silently. The "pointers only, by design" waiver for software repositories and Hackage packages
   covers *citing* a system; it does **not** cover quoting its README, package page or licence
   verbatim. A verbatim quote needs a capture, in the same change that adds the quote. Nor does it
   cover a claim *about* a page — "its README names no version", "the article says this without a
   citation", "numhask is the more recently maintained of the two". Those are assertions about a
   document's contents and go stale the same way a quote does; capture the page.
3. Binaries here are **gitignored** (see `.gitignore`: `references/**/*.{pdf,html,pamphlet}`); only
   the `.md` files are tracked. A fresh clone gets the index but not the corpus — the summary's
   Source column is how to re-fetch it.
4. Provenance: several of the held textbooks and papers are paywalled or in print. The
   bibliography's "Availability at a Glance" section marks which titles are in print and purchasable.
5. **The per-file annotations here repeat claims that also live in `../notes/`.** When a claim about
   a source is corrected in either place, fix every copy in the same change — the annotation in this
   directory tree, the bibliography entry, the prose in `../notes/cas-haskell.md`, and the row in
   `downloaded-references-summary.md`. Corrections that landed in the notes and not here have had to
   be found again twice. See `../notes/CLAUDE.md` rule 4 for the grep that closes it out.
