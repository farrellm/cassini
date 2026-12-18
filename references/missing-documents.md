# Missing Documents

Sources cited in [`../notes/cas-haskell-bibliography.md`](../notes/cas-haskell-bibliography.md) that
are **not** held in this corpus, with what was tried and why the gap stands.

[`downloaded-references-summary.md`](./downloaded-references-summary.md) is the authority on what
*exists* here; its "Not obtained" table is the short version. This file adds the routes attempted and
whether the gap actually costs anything.

Status checked **2026-08-31** (fifth validation round). The three standing gaps were re-tested
this round, not carried forward on trust: `riptutorial.com/wolfram-language` still redirects and
`/topic/2549/evaluation-order` still serves something else, with the Wayback Machine holding no
snapshot of either URL; `axiom-developer.org` still fails to resolve (`curl` exit, HTTP `000`). The
Brun series is unchanged from the third round.

---

## Nothing paywalled is missing any more

An earlier version of this file listed nine gaps, six of them paywalled papers. **All six have since
been supplied and are now held**: Klop's *Term Rewriting Systems* survey, Karr's two summation papers,
Benanav/Kapur/Narendran, Eker, Bachmair et al. (TAPSOFT '93), and the genuine Springer edition of
Jenks & Sutor.

A second pass on 2026-08-30 closed a different class of gap: eight pages that the notes quoted
*verbatim* but that were never captured — the Expreduce, Symja and HaskSymb READMEs, the `poly` and
`dumb-cas` package pages, Wadler's blog post, Symbolica's licence, and the `OwnValues` reference
page. Six of them sat behind the summary's "pointers only, by design" waiver, which covers citing a
software system but not quoting its README; Wadler's post and the `OwnValues` page were never
covered by anything. All eight are now held.

A follow-up sweep then tested **every** quoted phrase of five words or more in both notes against a
plain-text index of the whole corpus. It found two more citations that resolved to nothing —
Pickering's closed-type-family reimplementation (§3) and the unspecific "SymPy internals docs" (§5).
Both are now held, the latter pinned to the specific page meant (*Advanced Expression Manipulation*).
It also found two phrases in quotation marks that were the notes' own wording rather than anyone's:
a compression of the `dumb-cas` description, and the OBJ slogan "programming = equational
specification + rewriting". Those were unquoted rather than sourced.

A **third round** re-ran the whole sweep from scratch instead of trusting the first two, and closed
four more gaps of a kind the earlier passes had not been looking for — claims resting on a document
nobody had opened, rather than quotes resting on a document nobody had fetched:

| Source | § | Why it was missing | Now |
| :--- | :--- | :--- | :--- |
| Symbolica home page | §5 | The notes quoted it as "built for large expressions" | Held — and the quote was **wrong**: that is nobody's wording, here or in the 2023 snapshot (also held), which says "a blazing fast symbolic manipulation toolkit". The phrase was the notes' own paraphrase and has been unquoted. |
| Wikipedia, *Wolfram Language* | §5 | The MockMMA cease-and-desist treatment is an assertion about what that page says **and does not cite** | Held; the assertion checks out — the sentence carries no inline reference. |
| `numhask` package page | §7 | §7 compared numhask against numeric-prelude on upkeep and hierarchy size with only one side held | Held; the comparison is now dated (2026-07-10 vs 2022-05-28) rather than asserted. |
| SymPy, *PeerJ CS* 3:e103 | §5 | Not missing so much as **substituted**: the file held under this citation was the PeerJ Preprints review manuscript, 19 pp. and 24 authors | The published article (27 pp., 27 authors) is now held. The two texts differ by a stray apostrophe in the sentence most often quoted, so a quotation has to name which text it came from; the manuscript is deliberately not held, and nothing quotes it any more. |

The lesson generalises, and is now `../references/CLAUDE.md` rule 2: the "pointers only" waiver covers
*citing* a system, not quoting its page — and not making a claim about what its page says either.

The **fourth round** closed two more of exactly that kind — Springer's book page for Geddes and
Symbolica's 2025 home page, both of them pages the notes made claims *about*.

A **fifth round** (2026-08-31) turned the same sweep on the *recommendations* rather than the
citations, and found one more gap of the third round's kind — a claim resting on a page nobody had
opened. The notes described `sbv` as showing "how to overload `Num`/`Ord` for symbolic values
(`.==`, `.>`)". The `Data.SBV` haddock page says the reverse of the `Ord` half: `SBV a` takes the
standard `Num`, but "we can't use Haskell's `Eq` class since Haskell insists on returning `Bool`" and
"we cannot implement Haskell's `Ord` class since there is no way to return an `Ordering` value from a
symbolic comparison" — hence the mirrored `EqSymbolic`/`OrdSymbolic` classes that `.==` and `.>`
belong to. The page is now held and the claim is corrected in both notes.

| Source | § | Why it was missing | Now |
| :--- | :--- | :--- | :--- |
| `sbv`, *Data.SBV* haddock | §7 | §7 asserted which type classes `sbv` overloads — a claim about the package's documented API, which the "pointers only" waiver does not cover | Held; the assertion was **wrong** on `Eq`/`Ord`, and both notes are corrected. |

The lesson this one adds: a wrong claim about an unheld page does not have to *look* wrong. This one
read as an ordinary one-line library summary for four rounds, and survived every quotation sweep
precisely because it quoted nothing. Sweeping for unanchored quotations does not find unanchored
assertions; those have to be found by asking, entry by entry, what document would settle it.

An **eighth round** (2026-09-01) answered a narrower question — *is anything missing?* — and the
bookkeeping came back clean: 85 index rows against 85 files, and all three standing gaps re-tested
rather than carried forward. riptutorial's two URLs return 200 but serve a generic landing page and
an iOS in-app-purchase tutorial respectively, with the Wayback availability API and CDX index both
empty for them; `axiom-developer.org` still does not resolve; and the held Brun capture names "Part 1"
while promising no sequel. But the same sweep found two more package pages carrying claims and not
held — the third time this class has produced a wrong claim, after `sbv` and the `numhask` comparison.

| Source | § | Why it was missing | Now |
| :--- | :--- | :--- | :--- |
| `algebra` package page | §7 | §7 described Kmett's hierarchy as "magmas → semigroups → groups → rings → modules → algebras" and said its page prescribes `RebindableSyntax` | Held; **both were wrong**. The full documentation index has **no `Magma`**, and `RebindableSyntax` appears nowhere on the page, in `Numeric.Algebra`, or in the README. The magma-rooted hierarchy is `numhask`'s; the `RebindableSyntax` point belongs to the numhask/numeric-prelude comparison. |
| `constructive-algebra` package page | §7 | §7 asserted "coherent rings without Noetherian assumptions" — a claim about the package's documented design | Held; the claim checks out verbatim: "Classical structures are implemented without Noetherian assumptions." |

Corpus now **87 documents / 41 HTML captures**.

A **tenth round** (2026-09-25) filled the gaps `DESIGN.md` §4.13–§4.15 had flagged as "not held".
Fourteen Wolfram pages were captured (scoping, control flow, patterns, infinite results), taking the
corpus to **101 documents / 55 HTML captures**. One of those gaps was a misidentification rather than
an absence. The three scoping tutorials the design named ("How Modules Work", "Blocks and Local
Values", "Variables in Pure Functions and Rules") no longer exist as pages: each URL 301s to
*Modularity and the Naming of Things*, which holds all three as sections and is held as
`wolfram_ref_modularity_and_naming.html`. The other finding, that example outputs are images, is in
the table below.

An **eleventh round** (2026-09-27) captured two Wolfram legal pages that `DESIGN.md` §7.9 rests on:
the Terms of Use, which forbid scraping and bulk downloading Wolfram's websites, and the Mathematica
licence agreement, which governs the local documentation notebooks the design extracts from instead.
Corpus then **103 documents / 57 HTML captures**.

A **`DESIGN.md` review** (2026-11-11) found §4.5.2 describing what `effectful`'s README says under
"Any downsides?" with no capture held, which rule 2 covers. The Hackage page, which carries the
README, is now `papers/haskell/effectful_hackage.html`. Corpus now **104 documents / 58 HTML
captures**.

**A review of the Bronstein entry** (2026-11-11) added eleven citations for the algebraic case of
integration and a directory for them, `bronstein-volume-2/`. Six documents were fetched, with the
Axiom bibliography volume to resolve citation keys. Four more were not got by `curl` — MIT DSpace answered
429, HAL served a bot challenge, the Elsevier DOI was not pursued past its linking hub, and the AMS
note was never tried — and **were supplied by the project owner the same day**: Trager's thesis, Bronstein's RR-3562 and 1990 paper, and Risch's 1970
announcement. Davenport's monograph, the last, came from the owner's own copy. Corpus now **116
documents / 51 PDFs / 7 pamphlets / 58 HTML captures / 4 OCR sidecars**.

**Seven more for `bronstein-volume-2/`** were supplied on 2026-11-12: works that held documents cite
and the bibliography does not, so none had ever been a gap in this file's sense. One of them,
Abramov's obituary of Bronstein, corrected the correction of 2026-11-11 — see the bibliography's
Verification Notes. Four further files supplied with them were not the documents they were named
for (an error page, a block notice, and two truncated downloads); **good copies of all four followed
the same day** — Davenport's 1984 paper, Chevalley, Bliss and Stichtenoth. Eight more came after those — Miller's thesis, the
FriCAS implementation-status page, Hess, Combot, Masser & Zannier, Fulton, a second Chen et al.
paper, and Weil's 1948 book (which is not the 1971 volume cited). Corpus now **135 documents /
69 PDFs / 7 pamphlets / 59 HTML captures / 7 text sidecars** (the seventh, for Weil, once French
tesseract data was installed). Weil's companion volume, *Sur les courbes algébriques*, followed as
a 2022 retranscription and resolved the tutorial's citation for the torsion bound: **136 documents /
70 PDFs**. On 2026-11-13 Raab & Singer's 2022 volume was supplied and twelve more sources for the
algebraic case were fetched: **149
documents / 83 PDFs / 9 text sidecars**. Sixteen of the sources `bronstein-volume-2/recommended-sources.md`
then listed were supplied the same day, two of them image-only: **165 documents / 99 PDFs / 11 text
sidecars**; Ford's thesis and Deuring's 1941 paper followed: **167 documents / 101 PDFs**.

**The pattern, stated plainly.** Every one of these was an assertion *about a package's API* that
quoted nothing, so no quotation sweep could see it, and each read as an ordinary one-line library
summary. Three have now been wrong: `sbv` (which classes it overloads), the `numhask` comparison
(what distinguishes it), and `algebra` (what its hierarchy contains). The rule that catches them is
not a grep — it is asking, entry by entry, *which document settles this*, and then fetching it.

That leaves three gaps of the old kind, none of which is a paywall — the material is gone from the
web or was never written. **None of them costs anything**, because each is fully superseded by
something held here. | Source | § | Status | Superseded by |
| :--- | :--- | :--- | :--- |
| riptutorial, *Wolfram Language — Evaluation Order* | §6 | Site content gone; no Wayback snapshot | `wolfram_ref_evaluation.html` + `wolfram_ref_evaluation_of_expressions.html` |
| Axiom numbered volumes as PDFs | §5 | `axiom-developer.org` does not resolve (curl: `000`); no prebuilt PDFs found | The `.pamphlet` literate sources (held, and greppable — arguably better) |
| Brun, *Building a CAS in Go*, parts 2+ | §9 | Only Part 1 is discoverable; appears abandoned | Nothing to supersede — the parts do not exist |

### Detail

**riptutorial.** `riptutorial.com/wolfram-language` still resolves (200) but serves a generic landing
page; `/topic/2549/evaluation-order` serves unrelated iOS content; the Wayback Machine holds no
snapshot of either URL. The bibliography marks it **"Dead — do not cite."** Everything it summarised
is in the two Wolfram tech notes, including the point that `Hold`, `HoldComplete`, `HoldForm`,
`ReleaseHold` and `Unevaluated` fall out of attributes plus ordinary definitions rather than being
evaluator special cases.

**Axiom volume PDFs.** For a Haskell implementer the `.pamphlet` sources are the better artefact
anyway: plain LaTeX + SPAD, so you can grep the category and domain definitions directly rather than
reading a rendered PDF.

**Brun parts 2+.** Not a gap so much as a series that stopped after Part 1. Part 1 is held as a
Wayback capture, the live URL being Cloudflare-gated.

---

## Cited from the code, not from the bibliography

A sweep on 2026-12-17 checked what the *implementation* depends on, rather than what the notes cite:
every `references/` path in `cassini-core/`, the tooling and `DESIGN.md` (all resolve), and then every
source the code names without a path. Seven are not held. None is in the bibliography, so none has a
row in `downloaded-references-summary.md`'s "Not obtained" table; rule 2 there covers the
bibliography's citations, and these entered through module headers and `DESIGN.md` instead. **No
fetch has been tried for any of them.**

| Source | Cited from | What rests on it | Nearest held cover |
| :--- | :--- | :--- | :--- |
| Gebauer & Möller, "On an installation of Buchberger's algorithm", *J. Symbolic Comput.* 6 (1988) | `cassini-core/src/Cassini/Groebner.hs`; `DESIGN.md` §6.1 | Pruning a new element's S-pairs (criteria M, F and B) | **Partial.** `textbooks/axiom_bookvol10-4_packages.pamphlet`, package `GBEUCLID` (near line 41450), is code by Gebauer and Möller with the criteria as `ecritM` and `ecritB`, over Euclidean domains. It is an implementation, not the paper's statement and proof. |
| Becker & Weispfenning, *Gröbner Bases*, Springer 1993, §5.5 | `Groebner.hs`; `DESIGN.md` §6.1 | Procedure UPDATE, the form in which the module applies those criteria | **None found.** |
| Giovini, Mora, Niesi, Robbiano & Traverso, "One sugar cube, please", ISSAC '91 | `Groebner.hs` | The sugar selection strategy, the default | `haskell/ishii2018_*.pdf` §4.4, which the module follows and which cites it. Low cost. |
| H. Cohen, *A Course in Computational Algebraic Number Theory*, Algorithm 3.3.7 | `cassini-core/src/Cassini/Poly/Resultant.hs`; `DESIGN.md` §5.4 | The resultant by the subresultant algorithm, computed in the coefficient domain throughout | **Partial.** Geddes et al. §7.3 (subresultants) and §9.5 (resultants) carry the theory; the algorithm as written is Cohen's. Springer, 1993, per `textbooks/cohen2003_*.pdf`'s bibliography [22]. |
| Baker's theorem on linear forms in logarithms (no work named) | `cassini-core/src/Cassini/Zero.hs` layer 3; `DESIGN.md` §5.6; regression case 0162 | `isZero` answering `Just False` for a non-zero linear form over ℚ in 1 and logarithms of multiplicatively independent rationals | **None found.** No held textbook states it. A correctness claim rests on it. |
| The bound 3.3·10²⁴ below which the first 13 primes as strong-pseudoprime witnesses prove primality | `cassini-core/src/Cassini/Number/Integer.hs` (`isProbablePrime`); `DESIGN.md` §4.15, which says "bound from memory; the corpus does not hold it" | `PrimeQ` answering as a proof below the bound | **None.** vzGG §18.3 gives the test, not the bound. **[memory]** The likely source is Sorenson & Webster, "Strong pseudoprimes to twelve prime bases" (*Math. Comp.*, 2017); unverified. A correctness claim rests on it. |
| Brent, "An improved Monte Carlo factorization algorithm", *BIT* 20 (1980) | `Number/Integer.hs` (`factorInteger`, `rho`); `DESIGN.md` §4.15 | Pollard's rho with Brent's cycle detection and batched gcds | **Partial.** vzGG §19.4 gives Pollard's rho with Floyd's cycle detection (Algorithm 19.6), and its notes to §19.4 cite "Brent (1980)" as an improvement without describing it. Title and venue are from vzGG's bibliography: *BIT* 20, 176–184. |

**Priority.** Baker's theorem and the primality bound first: each backs an answer cassini gives as
certain. Becker & Weispfenning next, because the module follows its procedure directly; the rest have
a held source covering most of what the code needs.

**Method, and its limit.** The sweep found these by explicit "not held" remarks and by grepping
the code for authors' and theorems' names. A method used without naming anyone would not show up.

---

## A different kind of missing: present but unreadable

Files that are held and correctly indexed, but that a grep-based workflow cannot see.

| File | Extent | Status |
| :--- | :--- | :--- |
| `term-rewriting/terese2003_term_rewriting_systems.pdf` | 908 pp, 181 MB | **Image-only, no mitigation.** Open in a viewer. Optional/advanced material, so tolerable. |
| `term-rewriting/abramsky1992_handbook_of_logic_in_computer_science_vol2.pdf` | 582 pp, 71 MB | **Image-only.** Solved for the chapter that mattered: Klop's *Term Rewriting Systems* (pp. 1–116) is held separately with a full text layer at 700 KB. Keep the Handbook only for its other chapters. |
| `../bronstein-volume-2/trager1984_integration_of_algebraic_functions.pdf` | 83 pp | Image-only, **OCR sidecar `.txt` alongside**. Prose greps; formulas need the page images. |
| `../bronstein-volume-2/bronstein1998_lazy_hermite_reduction.pdf` | 17 pp | **Has a text layer that is garbage** after HAL's cover sheet, so a text-layer check passes it. **OCR sidecar `.txt` alongside.** |
| `../bronstein-volume-2/bronstein1990_integration_of_elementary_functions.pdf` | 57 pp | Publisher OCR: garbled names and formulas, scattered letter-spacing. Greps under-count; no sidecar. |
| `../bronstein-volume-2/vanhoeij1994_integral_basis_algebraic_function_field.pdf` | 11 pp | Image-only, **OCR sidecar `.txt` alongside**. |
| `../bronstein-volume-2/vanhoeij1997_rational_parametrizations_canonical_divisor.pdf` | 19 pp | **Has a text layer that is garbage** throughout (Type 3 fonts, no Unicode map). **OCR sidecar `.txt` alongside.** |
| `../bronstein-volume-2/vanhoeij1994_computing_parametrizations_rational_curves.pdf` | 8 pp | The same defect. **OCR sidecar `.txt` alongside.** |
| `../bronstein-volume-2/volcheck1994_computing_in_jacobian_plane_algebraic_curve.pdf` | 13 pp | Image-only, **OCR sidecar `.txt` alongside**. |
| `../bronstein-volume-2/shimura_taniyama1961_complex_multiplication_of_abelian_varieties.pdf` | 174 pp | Image-only (converted from DjVu before it was supplied). **OCR sidecar `.txt` alongside.** |
| `../bronstein-volume-2/bronstein1991_risch_differential_equation_algebraic_curve.pdf` | 6 pp | Two columns extracted interleaved, ~1.5 words per line: words grep, phrases never do. `pdftotext -layout` and read. |
| `../bronstein-volume-2/trager1979_integration_of_simple_radical_extensions.pdf` | 7 pp | Noisy OCR, letter-spaced throughout. Greps unreliable; no sidecar. |
| `../bronstein-volume-2/bliss1933_algebraic_functions.pdf` | 229 pp | Image-only (converted from DjVu). **Text sidecar `.txt` alongside**, from the DjVu's own text layer. To regenerate, `djvutxt` the source DjVu; the tesseract recipe below also works. |
| `../bronstein-volume-2/weil1948_varietes_abeliennes_et_courbes_algebriques.pdf` | 163 pp, 132 MB | Image-only, **OCR sidecar `.txt` alongside**. In French: regenerate with the recipe below at `-r 150` and `-l fra` (needs tesseract's French data; the scan is 1000 px wide, so 300 dpi only upscales). |
| `pattern-matching/bachmair1993_ac_discrimination_nets.pdf` | 14 pp | Image-only, **OCR sidecar `.txt` alongside** (40 KB, good quality). |
| `pattern-matching/eker1995_associative_commutative_matching.pdf` | 19 pp | Image-only apart from an Oxford download watermark, **OCR sidecar `.txt` alongside** (77 KB, good quality). |
| `term-rewriting/klop1992_term_rewriting_systems.pdf` | 112 pp | Has a text layer, but it **drops `fi`/`ffi` ligatures**: "uni cation", "speci cations", "classi cation". Search `uni cation`, or either side of the ligature. |
| `textbooks/geddes_czapor_labahn1992_…pdf` | 593 pp | Body text is sound; the **table-of-contents pages are OCR noise** ("In od ion", "Algo i hm"). Grep the body for chapter titles. |
| `textbooks/karr1981_summation_in_finite_terms.pdf` | 46 pp | **Partial letter-spacing** — scattered prose extracts as "p a p e r", "c o n c e r n e d w i t h". Greps *under-count* rather than fail: `theorem` shows 76 of 100. Recorded here as **clean** until round 6. |
| `pattern-matching/bachmair1995_ac_discrimination_nets.pdf` | 7 pp | **Letter-spaced byline** — `grep Anantharaman` / `grep Chabin` return zero on a paper both co-wrote. |
| `textbooks/bronstein2005_symbolic_integration_1.pdf` | 331 pp | Mild letter-spacing (~360 prose runs); `Rothstein` shows 53 of 54. Body otherwise sound. |
| `wolfram-language/wolfram_ref_*.html`, `wolfram_guide_*.html` (all 23 documentation captures) | — | **Example outputs are images**, referenced by `data-src` and not fetched. Inputs, prose and "Details" grep cleanly, but what an example evaluates to, and any message text it prints (`Throw::nocatch`, `Infinity::indet`), is not in the corpus. A grep for an output comes back empty and says nothing about the source, so a claim about an output needs a running system or another source. The documentation notebooks of a licensed Mathematica install carry the outputs as text; `DESIGN.md` §7.9 extracts them locally, since the web pages cannot be scraped. |
| `pattern-matching/benanav1987_complexity_of_matching_problems.pdf` | 14 pp | Letter-spacing hides whole words — `important` and `programming` both return **zero**. The abstract, which carries both quoted complexity results, extracts cleanly. |

**A trap worth knowing about.** Eker's PDF reports extractable text on *every* page, so a naive
text-layer check passes it — but the only text is the download watermark repeated — 860 characters
across 19 pages once whitespace is stripped, 1009 as raw `pdftotext` output. When auditing the corpus, check the *variety* of extracted text, not just its
presence.

**A quality caveat, not a gap.** `textbooks/karr1985_theory_of_summation_in_finite_terms.pdf` has a
text layer, but its OCR systematically drops the letter `h` — "Teory of Summation", "matematical",
"algoritm", "te" for "the". Searches for `the` or `theorem` silently fail. The 1981 paper is **not** clean either —
see the letter-spacing rows above; it was described that way here until the sixth round. Klop 1992 fails the same way on `fi`/`ffi`, and it was found only because a structural claim
about the survey's contents was being checked and `grep unification` came back empty on a survey with
a section titled *Unification*.

**The rule that catches this class.** A **failed** grep is a question about the file, not an answer
about the text. Before recording that a source does not say something, confirm the file can say it:
extract a page and read it. Every silent-failure entry in this table was found that way, and the
Eker trap is the same rule from the other side — extractable text is not readable text.

**And the sixth round's corollary: a *successful* grep is not an answer either.** Every defect above
this one announces itself by returning nothing. Letter-spacing does not — it returns most of the hits and
hides the rest, so the result looks like a finished search. `grep theorem` on Karr 1981 reports 76 hits;
there are 100. Nothing about the 76 suggests the other 24. This is why the file sat here recorded as
"clean" through five validation rounds: every check run against it succeeded. Counting matters, not just
presence — when a count is load-bearing, despace first:

```sh
despace() { python3 -c "import re,sys; sys.stdout.write(re.sub(r'(?<![A-Za-z])((?:[A-Za-z] ){2,}[A-Za-z])(?![A-Za-z])', lambda m: m.group(1).replace(' ',''), sys.stdin.read()))"; }

pdftotext FILE.pdf - | despace | grep -oiE '\btheorem\b' | wc -l   # 100
pdftotext FILE.pdf -           | grep -oiE '\btheorem\b' | wc -l   #  76
```

Two ways to get this wrong, both hit while writing this entry. A `sed` loop is the obvious reach and
does **not** work: once it joins the first pair the left-hand side is two characters, the single-letter
pattern stops matching, and the run is left half-collapsed. And `grep -c` counts matching *lines*, not
occurrences — it reports 11 here — so an occurrence count needs `grep -o … | wc -l`. Collapse each run
whole, and count occurrences, or the probe silently reproduces the very error it is meant to detect.

### Regenerating the sidecars

They are derived from gitignored PDFs and are themselves gitignored, so a fresh clone has neither:

```sh
pdftoppm -r 300 -gray -png FILE.pdf /tmp/p
for i in $(ls /tmp/p-*.png | sort -V); do tesseract "$i" - --psm 1 -l eng; printf '\n\f\n'; done > FILE.txt
```

---

## Summary

Nothing in this corpus is missing because it was overlooked — every gap has a recorded reason, and
the three that remain are unobtainable rather than unpursued. (That covers the bibliography. Seven sources cited from the code but not
the bibliography were found on 2026-12-17 and not yet pursued; see "Cited from the code, not from
the bibliography".) Every quotation in
`../notes/cas-haskell.md` and the bibliography resolves to a document held here, with **three deliberate
exceptions**, all of them phrases quoted in order to say they are *not* the source's:

- Symbolica's "built for large expressions", which is nobody's wording — the current home page and the
  2023 snapshot that establish this are both held.
- "the strategies rather than the rewrite rules doing the heavy lifting", widely attributed to the
  Rascal paper and not in it — the paper is held, which is how the absence was established.
- "magmas → semigroups", quoted in `cas-haskell.md`'s `algebra` entry to record what that entry used
  to claim. The `algebra` page is held, and its documentation index returns zero for `Magma`.

A third such quotation existed until the fourth round: the bibliography reproduced the SymPy
*preprint's* wording to contrast it with the published article, after the preprint itself had been
deleted from the corpus in round three. The quotation is gone; the contrast is now drawn on the
metadata that is checkable without it (27 pp./27 authors against 19 pp./24 authors).

The fifth round unquoted one more phrase of the `dumb-cas`/OBJ kind — Maxima's "general simplifier",
which `cas-haskell.md` carried in quotation marks and the bibliography did not. It has no anchor here:
the term's only occurrence anywhere in the corpus is Greif's reference list, citing Fateman's 1979
*MACSYMA's General Simplifier: Philosophy and Operation*. The term is real; the quotation marks were
not earning anything, and both files now read the same way.

The **seventh round** (2026-09-01) found a fourth misidentified copy, and it is the one the round-six
sweep was built to catch and could not. `petkovsek_wilf_zeilberger1996_a_eq_b.pdf` is the authors'
free electronic edition — internal title `PwzForPC.DVI`, Acrobat Distiller 3.0, created 27 April 1997,
217 pp. — and not the A K Peters 1996 printing the bibliography cites. It contains no publisher
imprint, no ISBN, no copyright page, and no occurrence of "1996" or "A K Peters" anywhere. It is
byte-identical (md5 `02eff372…`) to what Wilf's UPenn page serves today, which confirms the
*availability* claim exactly while leaving the *publisher and year* unconfirmed by the file.

**Why round six's identity sweep missed it.** That sweep scanned all 40 PDFs for self-declared status
markers — "pre-print", "accepted manuscript", "submitted", "draft". A=B declares nothing about
itself; it is simply a different edition of the same text, and no marker exists to find. What caught
it was checking the citation's *fields* — publisher and year — against the file, one field at a time.
A file that lies about nothing can still not be the thing you cited. Check fields, not markers.

The live risks are no longer *missing* documents but *unreadable* and *misidentified* ones. Terese has
no text layer and no sidecar; Karr 1985 and Klop 1992 have text layers that fail silently; and the
SymPy entry was, until the third round, a different document from the one it was cited as — which no
amount of grepping would have caught, because the preprint contains the passages the notes quote.
Checking a file's *identity*, not just its searchability, belongs in every audit.

The fourth round adds one more risk to that list, and it belongs to the *tooling* rather than to any
file. Rebuilding the plain-text index with a plain `pdftotext` sweep silently overwrites the two OCR
sidecars with the unreadable extractions they exist to replace — 1009 raw characters of watermark for
Eker, 14 characters for Bachmair '93 — after which every quotation from those two papers reads as a
miss. Splice the sidecars in **after** the sweep. It is the same lesson as the Eker trap, arriving
from the other direction: the tooling will quietly prefer the unreadable copy unless told not to.
