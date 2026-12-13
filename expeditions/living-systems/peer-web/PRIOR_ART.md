<!-- Written by an AI agent on 2026-12-13. Not reviewed by a person.
This is the record of the prior-art search behind the "known / reproduced" labels in ../README.md.
Every result of the expedition was assumed to be already known, and the search tried to find where.
Statements are marked by how they were checked: read in a fetched source, taken from a tool summary of a fetched page, or recalled.
Recalled items are not evidence. -->

# Prior-art notes (items A–I)

Date of search: 2026-12-13. Sources: PubMed (search + abstracts via E-utilities), arXiv API and arXiv
source/PDF downloads, GenomeNet REST (AAindex), Crossref, GitHub repository search, web search, page fetches.
Abstract-level statements below are according to PubMed unless another source is named; DOIs are given as links.

Conventions:
- **[seen]** = I read it in a fetched abstract, page, PDF text or LaTeX source in this session.
- **[fetch-summary]** = extracted from a fetched page by the fetch tool's summariser (not raw text I read myself).
- **[recalled, not checked]** = from memory only.
- **[own check]** = a small computation or derivation done here, not a literature claim.

---

## A. Polar requirement values

**Verdict: known. All 20 values are confirmed as the "Woese et al. 1966" scale as tabulated in two fetched
secondary sources. Three of them (Cys, Trp, Tyr) differ from the AAindex entry WOEC730101, which is the
Woese 1973 revision. The 1966 primary paper itself could not be read (page images only).**

### Sources actually fetched

1. **Buhrman, van der Gulik, Kelk, Koolen, Stougie (2011)** "Some mathematical refinements concerning error
   minimization in the genetic code", IEEE/ACM TCBB; arXiv:0909.1442. LaTeX source downloaded from
   `https://arxiv.org/e-print/0909.1442` (file `gencodeRevised.tex`, Table 1: standard code "with polar
   requirement of the amino acids indicated in brackets"). **[seen, raw LaTeX]**
2. **Geyer & Madany Mamlouk (2018)** "On the efficiency of the genetic code after frameshift mutations",
   PeerJ 6:e4825, [doi:10.7717/peerj.4825](https://doi.org/10.7717/peerj.4825), PMC5967371,
   `https://pmc.ncbi.nlm.nih.gov/articles/PMC5967371/`, Table 1, captioned as measured by Woese et al. (1966).
   **[fetch-summary]**
3. **AAindex WOEC730101** "Polar requirement (Woese, 1973)", source Woese CR, "Evolution of genetic code",
   Naturwiss. 60, 447–459 (1973), PMID 4588588. Raw entry fetched from
   `https://rest.genome.jp/get/aaindex:WOEC730101` (same entry as
   `https://www.genome.jp/entry/aaindex:WOEC730101`). **[seen, raw text]**
   Raw I-block (order A R N D C Q E G H I / L K M F P S T W Y V):
   `7.0 9.1 10.0 13.0 5.5 8.6 12.5 7.9 8.4 4.9 / 4.9 10.1 5.3 5.0 6.6 7.5 6.6 5.3 5.7 5.6`

### Per-value check

| AA | Value in use | Buhrman 2011 Table 1 (1966 scale) | PeerJ 2018 Table 1 (1966 scale) | AAindex WOEC730101 (1973) | Status |
|---|---|---|---|---|---|
| A Ala | 7.0 | 7.0 | 7.0 | 7.0 | confirmed |
| R Arg | 9.1 | 9.1 | 9.1 | 9.1 | confirmed |
| N Asn | 10.0 | 10.0 | 10.0 | 10.0 | confirmed |
| D Asp | 13.0 | 13.0 | 13.0 | 13.0 | confirmed |
| C Cys | 4.8 | 4.8 | 4.8 | **5.5** | confirmed for 1966 scale; 1973 differs |
| Q Gln | 8.6 | 8.6 | 8.6 | 8.6 | confirmed |
| E Glu | 12.5 | 12.5 | 12.5 | 12.5 | confirmed |
| G Gly | 7.9 | 7.9 | 7.9 | 7.9 | confirmed |
| H His | 8.4 | 8.4 | 8.4 | 8.4 | confirmed |
| I Ile | 4.9 | 4.9 | 4.9 | 4.9 | confirmed |
| L Leu | 4.9 | 4.9 | 4.9 | 4.9 | confirmed |
| K Lys | 10.1 | 10.1 | 10.1 | 10.1 | confirmed |
| M Met | 5.3 | 5.3 | 5.3 | 5.3 | confirmed |
| F Phe | 5.0 | 5.0 | 5.0 | 5.0 | confirmed |
| P Pro | 6.6 | 6.6 | 6.6 | 6.6 | confirmed |
| S Ser | 7.5 | 7.5 | 7.5 | 7.5 | confirmed |
| T Thr | 6.6 | 6.6 | 6.6 | 6.6 | confirmed |
| W Trp | 5.2 | 5.2 | 5.2 | **5.3** | confirmed for 1966 scale; 1973 differs |
| Y Tyr | 5.4 | 5.4 | 5.4 | **5.7** | confirmed for 1966 scale; 1973 differs |
| V Val | 5.6 | 5.6 | 5.6 | 5.6 | confirmed |

No value needs correcting if the intended scale is the one used by Haig & Hurst / Freeland & Hurst
(labelled "Woese 1966"). If the label were "AAindex WOEC730101" or "Woese 1973", then C, W, Y would be wrong.

### Supporting points

- Buhrman et al. (2013), J Mol Evol 77:170–184, [doi:10.1007/s00239-013-9571-2](https://doi.org/10.1007/s00239-013-9571-2),
  arXiv:1309.4589: their appendix table lists "Original Polar Requirements (Woese 1966)" and "Polar requirement
  (Woese, 1973)" as two separate scales, plus the "Updated Polar Requirements (Mathew, Luthey-Schulten 2008)".
  **[seen, LaTeX source]** So three distinct "polar requirement" scales circulate.
- Mathew & Luthey-Schulten (2008), J Mol Evol 66:519–528, [doi:10.1007/s00239-008-9073-9](https://doi.org/10.1007/s00239-008-9073-9):
  abstract only; molecular-dynamics recomputation of PR. Their table was **not** fetched. **[seen, abstract only]**
- Haig & Hurst (1991), J Mol Evol 33:412–417, [doi:10.1007/BF02103132](https://doi.org/10.1007/BF02103132)
  (PubMed notes a published correction, J Mol Evol 1999;49(5):708); Freeland & Hurst (1998), J Mol Evol, PMID 9732450.
  Neither is in PMC; their tables were **not** fetched.
- Woese, Dugre, Saxinger, Dugre (1966), PNAS 55:966–974, [doi:10.1073/pnas.55.4.966](https://doi.org/10.1073/pnas.55.4.966),
  PMID 5219702, PMC224258: PMC holds scanned page images only; PDF download was blocked (PMC, Europe PMC, PNAS all
  returned bot challenges/403). **The primary table was not verified.** The attribution of 4.8 / 5.2 / 5.4 to the
  1966 paper rests on the secondary sources above.

### Queries
- GenomeNet: `rest.genome.jp/get/aaindex:WOEC730101`
- PubMed: `physical basis amino acid polar requirement`; `"polar requirement" genetic code`;
  `Woese CR[Author] AND 1966[dp] AND molecular basis genetic code`; `Freeland SJ[Author] AND Hurst LD[Author] AND 1998[dp]`
- arXiv API: `all:"polar requirement"`; `all:"error minimization" AND all:"genetic code"`
- Web: `Woese polar requirement table amino acids "4.8" "5.2" "5.4" "13.0" "12.5" "10.1" cysteine tryptophan tyrosine Haig Hurst`

---

## B. Invariance of the unweighted cost under per-position base relabelling and position permutation

**Verdict: known for the base-relabelling part (stated, as a design property of the null family, by
Itzkovitz & Alon 2007); the group-theory reason is textbook. The explicit extension to permuting the three
codon positions, and the explicit remark "therefore this null cannot discriminate under an unweighted cost",
were not found stated in so many words.**

1. **Itzkovitz & Alon (2007)** Genome Res 17:405–412, PMC1832087,
   `https://pmc.ncbi.nlm.nih.gov/articles/PMC1832087/`. Alternative codes are built by independently permuting
   the nucleotides in the three codon positions (24^3 = 13,824; 24 × 24 × 2 = 1,152 with a wobble constraint on
   position 3). Results text: "Each alternative code has the same number of codons per each amino acid and the
   same impact of misread errors as in the real code." Methods: the permutations preserve "both the number of
   codons per amino acid and the effect of misread errors on the translated protein". Figure 1 legend:
   "Structural equivalence of real and alternative genetic codes." **[fetch-summary, two independent fetches
   agree]** They cite Freeland & Hurst 1998 and Gilis et al. 2001 for the error measure; no group-theoretic
   argument is given, and transition/transversion weighting is not discussed. They do not permute codon positions.
2. **Automorphism group of the Hamming graph H(d,q) = S_q wr S_d** (here S_4 wr S_3, order 24^3 · 6 = 82,944).
   Seen as a search-result summary of Gillespie & Praeger, "Neighbour transitivity on codes in Hamming graphs",
   arXiv:1112.1244 (Aut = N ⋊ L, N ≅ S_q^m, L ≅ S_m). **[search snippet only]** Standard reference:
   Brouwer, Cohen, Neumaier, *Distance-Regular Graphs* (1989), Thm 9.2.1 **[recalled, not checked]**.
3. **Clayworth & Kornilov (2026)** Biosystems 269:105919, [doi:10.1016/j.biosystems.2026.105919](https://doi.org/10.1016/j.biosystems.2026.105919),
   PMID 42710735: abstract distinguishes the "encoding-independent single-nucleotide mutation graph H(3,4)" from
   the coordinate-dependent hypercube Q6 and says "The H(3,4) result is stable by construction", whereas the Q6
   result changes across the 24 base-to-bit encodings. **[seen, abstract]** Same invariance idea, for base
   encodings.
4. Related, checked and found *not* to state it: Buhrman et al. 2011 (QAP formulation on the 263-edge codon
   graph; no symmetry remark in the LaTeX source); Rozhoňová & Payne (2021) Mol Biol Evol 38:5127–5133,
   [doi:10.1093/molbev/msab236](https://doi.org/10.1093/molbev/msab236) (ten randomisation schemes compared;
   nucleotide-permutation null not among them **[fetch-summary]**).

What differs from the item as worded: (i) position permutation (the S_3 factor) is not in Itzkovitz & Alon;
(ii) nobody found says the invariance is exact for *any* amino-acid property and fails only once positions or
transitions/transversions are weighted; (iii) Itzkovitz & Alon present it as the reason the family is a fair
control for *other* properties, which is the same fact read the other way round.

### Queries
- Fetch of PMC1832087 (two prompts); fetch of PMC8557452
- Web: `genetic code error minimization invariant under nucleotide permutation each codon position "automorphism" Hamming graph H(3,4) codes equivalent same cost`
- PubMed: `"polar requirement" genetic code`; `(variant genetic codes OR alternative genetic codes OR codon reassignment) AND (error minimization OR error minimisation OR robustness) AND genetic code[Title]`
- grep of arXiv:0909.1442 source for `automorph|symmetr|equivalen|invarian|permut|Hamming`

---

## C. Natural codon reassignments, neighbour amino acids, and error minimisation

**Verdict: closely anticipated. That natural reassignments are almost all "one-nucleotide-neighbour" moves,
and that a large fraction of such neighbour moves improve robustness, is in Chechetkin & Lobzin 2009. That
variant codes are often as robust or more robust than the standard code is reported several times, with
conflicting conclusions. The specific statement "the more-robust-than-chance signal disappears once the null
is restricted to neighbour amino acids" was not found.**

What each paper concluded:

1. **Chechetkin & Lobzin (2009)** "Local stability and evolution of the genetic code", J Theor Biol,
   [doi:10.1016/j.jtbi.2009.08.031](https://doi.org/10.1016/j.jtbi.2009.08.031), arXiv:0909.4380. **[seen, PDF text]**
   Defines "delin": move a codon into the set of a different amino acid that contains a codon one nucleotide
   away, i.e. exactly the neighbour-donor move. Fraction of such small modifications giving a more robust code is
   "about 0.1–0.4" (versus about one half for random codes). Section 5 compares the reassignments listed by
   Knight et al. 2001 with the corresponding delin/swap modifications (their Table 7); "Three cases of codon
   reassignment referring to two-point difference in the codons were considered separately", i.e. all other known
   cases are one-point neighbour moves. Conclusion: more-robust modifications "may be preferential during
   selection and may provoke the development of alternative codes". They do not test observed reassignments
   against a neighbour-restricted null.
2. **Morgens & Cavalcanti (2013)** J Mol Evol 76:71–80, [doi:10.1007/s00239-013-9542-7](https://doi.org/10.1007/s00239-013-9542-7).
   Abstract: evaluated robustness of existing non-canonical codes and of codes differing from the standard code in
   one codon assignment; "the level of robustness of many of these codes is comparable or better than that of the
   standard code"; results "suggest that the code was not selected for minimizing the effects of point
   mutations". **[seen, abstract]** Whether their one-codon set is restricted to neighbours: not checked.
3. **Błażej, Wnętrzak, Mackiewicz, Gagat, Mackiewicz (2019)** J Theor Biol 464:21–32,
   [doi:10.1016/j.jtbi.2018.12.030](https://doi.org/10.1016/j.jtbi.2018.12.030). Abstract: among all theoretical
   codes differing from the SGC by one, two or three codon assignments, "from 10% to 27%" do better than the SGC;
   "As many as 18 out of 21 alternatives perform better than the SGC"; suggests some reassignments "could be
   selected". **[seen, abstract]** Their null is all 1–3-change codes, not neighbour-restricted.
4. **Kurnaz, Bilgin, Kurnaz (2010)** J Mol Evol 70:13–28, [doi:10.1007/s00239-009-9303-9](https://doi.org/10.1007/s00239-009-9303-9).
   Abstract: some alternative tables are more robust than the standard code and others (e.g. yeast mitochondrial)
   are "at a significant disadvantage". **[seen, abstract, partly truncated]**
5. **Freeland, Knight, Landweber, Hurst (2000)** Mol Biol Evol 17:511–518,
   [doi:10.1093/oxfordjournals.molbev.a026331](https://doi.org/10.1093/oxfordjournals.molbev.a026331).
   Abstract: "all extant, naturally occurring, secondarily derived, nonstandard genetic codes do appear less
   adaptive" (PAM-based similarity). **[seen, abstract]** Opposite sign to items 2–4.
6. **Knight, Freeland, Landweber (2001)** Nat Rev Genet 2:49–58, [doi:10.1038/35047500](https://doi.org/10.1038/35047500).
   Abstract: most non-standard codes arise from tRNA alterations, mostly post-transcriptional modification or
   RNA editing rather than anticodon substitutions. **[seen, abstract]** Nothing on error minimisation in the abstract.
7. **Sengupta & Higgs (2005)** Genetics 170:831–840, [doi:10.1534/genetics.104.037887](https://doi.org/10.1534/genetics.104.037887):
   gain–loss framework with four mechanisms (codon disappearance, ambiguous intermediate, unassigned codon,
   compensatory change). **Sengupta, Yang, Higgs (2007)** J Mol Evol 64:662–688,
   [doi:10.1007/s00239-006-0284-7](https://doi.org/10.1007/s00239-006-0284-7), arXiv:q-bio/0703066: mechanism
   assigned case by case for mitochondrial codes; codon disappearance explains stop-to-sense, not most
   sense-to-sense changes. **[seen, abstracts; PDF text grepped]** The case descriptions are wobble-position
   changes that let an existing tRNA read an adjacent codon (e.g. tRNA-Trp CCA→UCA for UGA; tRNA-Asn GUU reading
   AAA), so the neighbour pattern is implicit; no general "neighbour" statement and no error-minimisation test found.
8. **Kollmar & Mühlhausen (2017)** BioEssays 39(5), [doi:10.1002/bies.201600221](https://doi.org/10.1002/bies.201600221);
   RNA Biol 14:293–299, [doi:10.1080/15476286.2017.1279785](https://doi.org/10.1080/15476286.2017.1279785).
   Abstracts: tRNA-loss-driven codon reassignment; "codon capture most likely happens by near-cognate tRNAs" and
   by tRNAs whose anticodons are not synthetase identity elements. **[seen, abstracts]** This is the mechanistic
   reason for neighbour donors; no robustness test.
9. **Shulgina & Eddy (2021)** eLife 10:e71402, [doi:10.7554/eLife.71402](https://doi.org/10.7554/eLife.71402).
   Abstract: Codetta screen of >250,000 bacterial/archaeal genomes; five new reassignments, all of arginine
   codons (AGG, CGA, CGG); low GC content implicated. **[seen, abstract]** No error-minimisation claim.
10. **Clayworth & Kornilov (2026)** (see B.3). Abstract: across NCBI translation tables near-optimality is
    preserved ("11 of 12 informative-distance variants retain top-5% placement"); natural reassignments are
    "topology-breaking at relative risk 0.32 versus the candidate landscape (permutation p≤10-4)"; topology
    avoidance and local physicochemical cost are "complementary, only weakly correlated". **[seen, abstract]**
    Definition of their candidate landscape not checked; this is the nearest thing found to a structured null for
    observed reassignment events.
11. Massey (2010) J Mol Evol 70:106–115, [doi:10.1007/s00239-009-9313-7](https://doi.org/10.1007/s00239-009-9313-7):
    simulated searches of code space by reassignment "under constraints derived from empirical observations of
    codon reassignments" mostly fail to reach optimised codes. **[seen, abstract]** The constraints were not checked.

### Queries
- PubMed: `Morgens DW[Author] AND Cavalcanti AR[Author] non-canonical codes`; `(Blazej P[Author] OR Mackiewicz P[Author]) AND alternative genetic codes AND (optimality OR robustness OR error)`;
  `(variant genetic codes OR alternative genetic codes OR codon reassignment) AND (error minimization OR error minimisation OR robustness) AND genetic code[Title]`;
  `(Knight RD ... rewiring keyboard) OR (Sengupta S AND Higgs PG AND codon reassignment) OR (Kollmar M AND Muhlhausen S ...) OR (Shulgina Y AND Eddy SR ...)`;
  `Massey SE[Author] AND genetic code AND (reassignment OR reassignments)`
- arXiv API: `all:"codon reassignment" OR all:"codon reassignments"`; PDFs of q-bio/0703066, 0909.4380, 0807.4749 grepped for `neighbo|adjacent|one (base|nucleotide)|reassign`
- Web: `codon reassignments variant genetic codes new amino acid "one nucleotide" neighbouring codon ... error minimization null`;
  `Morgens Cavalcanti 2013 non-canonical codes robustness "one codon" reassignment ...`;
  `Schultz Yarus "On malleability in the genetic code" reassignments "single" base change ...`;
  `Clayworth Kornilov "Robust error-minimization in the genetic code ..."`

---

## D. Rumer's transformation: count over relabellings of positions 1 and 2

**Verdict: closely anticipated. Jestin & Soulé 2007 list the position-wise base substitutions that exchange
the two degeneracy classes and assert there are no others within their class of substitutions. A count of
"8 of 576, exactly one with the same permutation at both positions" over all S_4 × S_4 relabellings was not
found.**

1. **Rumer (1966)**, Dokl Akad Nauk SSSR 167:1393–1394; English translation in Philos Trans R Soc A 374:20150446
   (2016), [doi:10.1098/rsta.2015.0446](https://doi.org/10.1098/rsta.2015.0446); context in Fimmel & Strüngmann
   (2016), [doi:10.1098/rsta.2015.0228](https://doi.org/10.1098/rsta.2015.0228). **[seen: bibliographic records
   and the 2016 commentary abstract only; no abstract exists for the translation]**
2. **Jestin & Soulé (2007)** "Symmetries by base substitutions in the genetic code predict 2' or 3'
   aminoacylation of tRNAs", J Theor Biol; arXiv:0704.0331. **[seen, PDF text]** They restate Rumer's
   transformation (T↔G, A↔C on all three bases), report a further symmetry exchanging the two groups
   (A↔G/C↔T on base 1, G↔T/A↔C on bases 2 and 3), and write that "the only other symmetries exchanging both
   groups into each other are obtained by combining the previous ones with a symmetry acting only on the third
   base (here we do not include the substitution on the second base which exchanges A and C when fixing G and
   T)", justified by counting base occurrences per position in each group (their Table 1).
3. **Jestin (2006)** C R Biol 329:168–171, [doi:10.1016/j.crvi.2006.01.003](https://doi.org/10.1016/j.crvi.2006.01.003)
   and **Jestin (2010)** Biosystems 99:1–5, [doi:10.1016/j.biosystems.2009.07.009](https://doi.org/10.1016/j.biosystems.2009.07.009):
   abstracts say the other transversion leaves degeneracy invariant when applied to the first base, and give a
   rationale for these symmetries. **[seen, abstracts]**
4. **Fimmel, Danielli, Strüngmann (2013)** J Theor Biol 336:221–230, [doi:10.1016/j.jtbi.2013.07.027](https://doi.org/10.1016/j.jtbi.2013.07.027):
   abstract says "the global framework of bijective transformations of the nucleotide bases is discussed and we
   clarify when dichotomic partitions can be generated". **[seen, abstract only; full text paywalled]** This is
   the most likely place for an exhaustive count and it was **not** checked.
5. Also seen (abstracts): Gonzalez, Giannerini, Rosa (2020) Biosystems 187:104036,
   [doi:10.1016/j.biosystems.2019.104036](https://doi.org/10.1016/j.biosystems.2019.104036) (origin of Rumer's
   symmetry in a pre-early code); Shcherbak (1989) J Theor Biol 139:271–276,
   [doi:10.1016/s0022-5193(89)80104-3](https://doi.org/10.1016/s0022-5193(89)80104-3) (no abstract in PubMed);
   Seligmann (2018) Theory Biosci 137:17–31, [doi:10.1007/s12064-017-0258-x](https://doi.org/10.1007/s12064-017-0258-x)
   (23 bijective base transformations compared for coding invariance).

**[own check]** Enumerating all 576 pairs for the standard code gives 8 that swap the eight four-fold boxes
with the other eight: position-1 permutation ∈ {U↔C & A↔G; U↔G & C↔A; and the two 4-cycles mapping {C,G}
onto {U,A}} × position-2 permutation ∈ {C↔A only; C↔A & U↔G}. Exactly one uses the same permutation at both
positions (U↔G, C↔A). Jestin & Soulé's two named symmetries plus their parenthetical A↔C-only case account for
4 of the 8; the 4 involving a 4-cycle at position 1 are not in their class of substitutions.

### Queries
- PubMed: `(Rumer[Title/Abstract] OR "dichotomic classes"[Title/Abstract]) AND genetic code`
- Web: `Rumer transformation unique among 24 base permutations maps degeneracy-4 codons to non-degenerate; "T↔G, C↔A" only bijection exchanging Rumer classes Fimmel Strüngmann "dichotomic classes and bijections" theorem`
- arXiv PDF 0704.0331 grepped for `Rumer|only|unique|first base`

---

## E. Lumpability of the codon chain to an amino-acid chain

**Verdict: known for the first half (codon process is only approximately lumpable / the aggregated amino-acid
process is non-Markov). No prior statement found for the second half (alternative genetic codes compared by
distance from lumpability).**

1. **Görnerup & Jacobi (2010)** "A model-independent approach to infer hierarchical codon substitution
   dynamics", BMC Bioinformatics 11:201, doi:10.1186/1471-2105-11-201; arXiv:0810.4860 (arXiv title "Inference of
   higher order substitution dynamics by Markov chain lumping"). **[seen, arXiv abstract and PDF text]** Applies
   Kemeny–Snell lumping (they cite Kemeny & Snell, *Finite Markov Chains*) to an empirical codon substitution
   matrix (Schneider et al. 2005); the standard genetic code is recovered as a lumping. "the codon substitution
   process is approximately lumpable"; "In practice, the lumpability condition (A.1) is never fulfilled exactly";
   proposes the norm ‖PΠ − ΠQ‖ as a quality measure.
2. **Kosiol & Goldman (2011)** J Mol Biol 411:910–923, [doi:10.1016/j.jmb.2011.06.005](https://doi.org/10.1016/j.jmb.2011.06.005),
   PMC3157587. Abstract: protein evolution modelled as an aggregated Markov process, "a time-homogeneous Markovian
   substitution model observed only at the level of the amino acids"; explains apparent time-dependence.
   **[seen, abstract]** Full text **[fetch-summary]**: does not use the word "lumpable" or cite Kemeny & Snell;
   uses the Chapman–Kolmogorov test; shows violation for M0 (κ = 2.5, ω = 0.2); universal code only.
3. Lumpability in neighbouring phylogenetics uses (search snippets only, not opened): Vera-Ruiz, Robinson,
   Jermiin (2014) on tests for nucleotide recoding, PMC4015178; a 2019 cell-lineage paper (arXiv:1904.00117)
   remarking that Davydov et al. assumed lumpability of a codon model.

### Queries
- PubMed: `(lumpable OR lumpability OR "aggregated Markov") AND (codon OR "amino acid" OR "genetic code") AND (substitution OR evolution)`
- Web: `lumpability codon model amino acid Markov chain "lumpable" genetic code "Kemeny" Snell codon substitution aggregated amino acid process non-Markovian`
- arXiv PDF 0810.4860 grepped for `approximately lump|exactly lump|Kemeny|mitochondri|alternative code` (no hit for alternative codes)

---

## F. Mammalian metabolic scaling

**Verdict: known in every part (exponent near 0.67–0.70 without phylogenetic correction, 3/4 rejected,
curvature, order-specific exponents, lifetime energy per gram). For a rank-based estimate: only grey
literature found; and the "log-free" rank estimate is mathematically the Theil–Sen slope on log–log axes.**

1. **White & Seymour (2003)** PNAS 100:4046–4049, [doi:10.1073/pnas.0436428100](https://doi.org/10.1073/pnas.0436428100):
   619 species, 19 orders; after accounting for body temperature, digestive state and phylogeny, "no support for
   a metabolic scaling exponent of 3/4"; BMR ∝ M^(2/3). **[seen, abstract]**
2. **White, Blackburn, Seymour (2009)** Evolution 63:2658–2667, [doi:10.1111/j.1558-5646.2009.00747.x](https://doi.org/10.1111/j.1558-5646.2009.00747.x):
   non-phylogenetic exponent 0.67–0.69; most phylogenetically informed exponents differ from both 0.67 and 0.75;
   exponents differ between lineages. **[seen, abstract]**
3. **Kolokotrones, Savage, Deeds, Fontana (2010)** Nature 464:753–756, [doi:10.1038/nature08920](https://doi.org/10.1038/nature08920):
   convex curvature on log–log axes, "not a pure power law, even after accounting for body temperature";
   explains variability of exponent estimates. **[seen, abstract]**
4. **Sieg et al. (2009)** Am Nat 174:720–733, [doi:10.1086/606023](https://doi.org/10.1086/606023): 695 species;
   95% CIs "frequently did not include 0.75"; "clade-specific slopes varied from 0.5 to 0.85". **[seen, abstract]**
   **Capellini, Venditti, Barton (2010)** Ecology 91:2783–2793, [doi:10.1890/09-0817.1](https://doi.org/10.1890/09-0817.1):
   PGLS; slopes vary significantly among lineages, some 3/4, some 2/3, some neither. **[seen, abstract]**
   Which orders are low or high (rodents, carnivores, bats) is in the full texts, **not checked**.
5. **Glazier (2005)** Biol Rev 80:611–662, [doi:10.1017/S1464793105006834](https://doi.org/10.1017/S1464793105006834):
   3/4-power law "not universal"; metabolic-level boundaries hypothesis. **[seen, abstract]**
6. **Speakman (2005)** J Exp Biol 208:1717–1730, [doi:10.1242/jeb.01556](https://doi.org/10.1242/jeb.01556):
   with RMR, lifetime expenditure per gram is roughly mass-independent (exponent −0.08 to 0.08); with daily energy
   expenditure it "is NOT independent of body mass": tissue in smaller animals expends more before death.
   **[seen, abstract]**

Rank-based / log-free exponent:
- Kenyon College HHMI poster (2010; `https://biology.kenyon.edu/HHMI/posters_2010/hueyn.pdf`) compares OLS with
  robust and Theil nonparametric regression for allometric scaling in *Manduca sexta* (insect, not mammals).
  **[seen, PDF text, first part]** Grey literature.
- Hui & Jackson (2007) J Theor Biol, "Uncertainty in allometric exponent estimation: a case study in scaling
  metabolic rate with body mass" (626 mammal species; measurement error): **[search snippet only]**.
- No peer-reviewed use of Theil–Sen / Kendall-inversion for the mammalian BMR exponent found.
- **[own derivation]** Sen's estimator is the b solving Kendall τ(y − b·x, x) = 0. With y = log BMR, x = log M and
  τ invariant under monotone maps, τ(log BMR − b log M, log M) = τ(BMR / M^b, M). So a "log-free" Kendall-inversion
  estimate is identical to the Theil–Sen slope on log–log data (Sen 1968, JASA **[recalled, not checked]**);
  it is not a different estimator.

### Queries
- PubMed: `(White CR AND Seymour RS AND 2003 ...) OR (Kolokotrones T ...) OR (Sieg AE ...) OR (Capellini I ...) OR (Speakman JR ...)`;
  `(Capellini I AND Venditti C AND Barton RA AND metabolic) OR (Glazier DS ...) OR (White CR AND Blackburn TM AND Seymour RS ...)`;
  `(Theil-Sen OR "Kendall-Theil" OR "rank-based regression" OR "nonparametric regression") AND (allometry OR allometric OR "scaling exponent") AND (metabolic OR "body mass")` → 0 hits
- Web: `allometric exponent estimation rank-based Kendall tau inversion OR "Theil-Sen" "allometry" metabolic rate body mass without log transformation robust nonparametric estimator`;
  `"Theil-Sen" OR "Theil–Sen" OR "Kendall-Theil" slope log-log "allometric" scaling exponent body mass robust regression study mammals OR birds OR fish`

---

## G. Cross-database trait disagreement (AnAge, PanTHERIA, Amniote, COMBINE)

**Verdict: closely anticipated. Database-dependent results and data-quality problems are documented, and
Amniote publishes its disagreement-flagging rule. A published AnAge-vs-PanTHERIA disagreement *rate* or
unit-error rate was not found.**

1. **Lemaître, Müller, Clauss (2014)** Mammal Review 44:204–214, [doi:10.1111/mam.12023](https://doi.org/10.1111/mam.12023):
   longevity scaling in >1,200 mammal species from both databases; "clear discrepancies between analyses using
   the AnAge and PanTHERIA data bases. The scaling of longevity was consistently higher with the PanTHERIA than
   with the AnAge data base." **[seen, Crossref abstract]** No per-record disagreement rate in the abstract.
2. **Myhrvold et al. (2015)** Ecology 96 (Ecological Archives E096-269; page number 3109 recalled, not checked), metadata at
   `https://esapubs.org/archive/ecol/E096/269/metadata.php`. **[fetch-summary]** 99,311 records / 194,500 data
   points; species–parameter combinations with max/min ratio "greater than five" were flagged and hand-checked;
   regression outliers flagged; median of raw values used as robust against erroneous points; removing redundant
   records changed means by −9.7% to +22.1% (extremes +275.3% longevity, −95.7% birth weight). No overall error
   count and no unit-error tally.
3. **Borries, Gordon, Koenig (2013)** PLoS ONE 8:e67200, [doi:10.1371/journal.pone.0067200](https://doi.org/10.1371/journal.pone.0067200):
   could not reproduce their Asian-primate life-history results from "four popular life history compilations";
   even the basic allometry with female body mass "could not be recovered"; "severe problems with data quality".
   **[seen, abstract]** Follow-up: Borries et al. (2016) Evol Anthropol 25:232–238,
   [doi:10.1002/evan.21502](https://doi.org/10.1002/evan.21502) (principles for comparative databases). **[seen, abstract]**
4. **Soria et al. (2021)** COMBINE, Ecology 102:e03344, [doi:10.1002/ecy.3344](https://doi.org/10.1002/ecy.3344):
   54 traits, 6,234 species, merged from sources 1999–2020 with imputation statistics. **[seen, abstract]**
   Abstract reports no between-source disagreement rate; full text not checked.

### Queries
- PubMed: `(AnAge OR PanTHERIA OR "amniote database" OR COMBINE) AND (trait database OR life-history database) AND (errors OR discrepancies OR disagreement OR inconsistencies OR "data quality")`;
  `(Borries C AND comparative databases primates) OR (Myhrvold NP ...) OR (Soria CD AND COMBINE ...) OR (primate life history databases discrepancies)`
- Web: `comparison AnAge PanTHERIA discrepancies errors trait databases mammals longevity body mass disagreement rate "unit" errors Amniote COMBINE imputation data quality`;
  `mammal trait databases comparison "PanTHERIA" "AnAge" "Amniote" discrepancies between databases percent of species differ ...`
- Crossref: `api.crossref.org/works/10.1111/mam.12023`

---

## H. Nestedness under equiprobable versus fixed-degree nulls

**Verdict: known.**

1. **Payrató-Borràs, Hernández, Moreno (2019)** "Breaking the spell of nestedness", Phys Rev X 9:031024,
   [doi:10.1103/PhysRevX.9.031024](https://doi.org/10.1103/PhysRevX.9.031024), arXiv:1711.03134.
   **[seen, arXiv abstract and PDF text]** Data: 167 mutualistic networks "from the Web of Life dataset"
   (133 plant–pollinator, 30 seed-dispersal, 4 plant–ant), binarised. Method: maximum-entropy (grand canonical,
   exponential random graph) ensemble whose degree sequences match the empirical ones on average; analytic mean
   and standard deviation of NODF. Finding: nestedness "is not an irreducible feature, but a consequence of the
   degree sequences of both guilds"; "an outstanding majority of the analyzed networks does not show statistical
   significant nestedness". Table 1: |z| ≤ 2 for 126/133 plant–pollinator, 28/30 seed-disperser, 4/4 plant–ant
   (158/167); with spectral radius instead of NODF, "only 16 out of 167 networks unexpectedly nested". Note the
   null is a soft (average) degree constraint, not a hard fixed-degree swap null.
2. **Jonhson, Domínguez-García, Muñoz (2013)** PLoS ONE 8:e74025, [doi:10.1371/journal.pone.0074025](https://doi.org/10.1371/journal.pone.0074025):
   "most of the empirically found nestedness stems from heterogeneity in the degree distribution"; remainder
   correlates with disassortativity. **[seen, abstract]**
3. **Bascompte, Jordano, Melián, Olesen (2003)** PNAS 100:9383–9387, [doi:10.1073/pnas.1633576100](https://doi.org/10.1073/pnas.1633576100):
   52 mutualistic networks "highly nested". **[seen, abstract]** That they used an equiprobable null and a
   degree-probabilistic null: **[recalled, not checked]**.
4. **Strona et al. (2014)** Nat Commun 5:4114, [doi:10.1038/ncomms5114](https://doi.org/10.1038/ncomms5114):
   Curveball algorithm, uniform sampling of matrices with fixed row and column totals. **[seen, abstract]**
   **Staniczenko, Kopp, Allesina (2013)** Nat Commun 4:1391, [doi:10.1038/ncomms2422](https://doi.org/10.1038/ncomms2422):
   spectral nestedness; networks are binary nested but quantitative preferences are non-nested. **[seen, abstract]**
5. Almeida-Neto et al. (2008) Oikos (NODF) and Ulrich, Almeida-Neto, Gotelli (2009) Oikos "A consumer's guide to
   nestedness analysis" (null-model dependence): **[recalled, not checked]**. Also listed by PubMed, not opened:
   Payrató-Borràs et al. (2020) Ecol Evol, [doi:10.1002/ece3.6663](https://doi.org/10.1002/ece3.6663).

### Queries
- PubMed: `(Payrato-Borras C AND nestedness) OR (Jonhson S AND nestedness) OR (Johnson S AND Munoz MA AND nestedness) OR (Strona G AND curveball) OR (Staniczenko PP AND nestedness) OR (Bascompte J AND nested assembly plant-animal mutualistic networks)`
- arXiv API: `ti:"spell of nestedness"`; PDF 1711.03134 grepped for `Web of Life|167|NODF|z-score|ensemble|significan`

---

## I. Price equation as an identity; machine-checked formalisations; Möbius maps and the cross-ratio

**Verdict, three parts.**
- **Price equation is an exact identity: known.**
- **Machine-checked formalisation of the Price equation, Fisher's theorem, Hardy–Weinberg or the multilevel
  decomposition: no published one found after these searches.** One GitHub repository formalises the regression
  form of Hamilton's rule in Lean 4 and refers to the Price covariance; it does not derive the Price equation.
- **Michaelis–Menten / Beverton–Holt / Holling II are linear fractional maps: known. Cross-ratio used as a
  model test in enzyme kinetics or ecology: no prior statement found after these searches.**

1. **Frank (1997)** Evolution 51:1712–1729, [doi:10.1111/j.1558-5646.1997.tb05096.x](https://doi.org/10.1111/j.1558-5646.1997.tb05096.x):
   the expanded Price equation "provides an exact description of total evolutionary change under all conditions,
   and for all systems of inheritance and selection"; gives a proof of Fisher's fundamental theorem from it.
   **[seen, abstract]**
2. **Gardner (2020)** Phil Trans R Soc B 375:20190361, [doi:10.1098/rstb.2019.0361](https://doi.org/10.1098/rstb.2019.0361):
   what the equation is and how it is derived; useful "not primarily as a predictor" but as "a general theory of
   selection". **[seen, abstract]** Same theme issue: Okasha (2020), [doi:10.1098/rstb.2019.0365](https://doi.org/10.1098/rstb.2019.0365);
   Grafen (2020), [doi:10.1098/rstb.2019.0356](https://doi.org/10.1098/rstb.2019.0356) (titles only seen).
   van Veelen (2012) J Theor Biol, [doi:10.1016/j.jtbi.2011.07.025](https://doi.org/10.1016/j.jtbi.2011.07.025)
   (Price equation versus models and statistics; title only seen). Price (1970) Nature 227:520 and Price (1972)
   Ann Hum Genet 35:485 (multilevel form): **[recalled, not checked]**.
3. **GitHub `drewarrowood/wilson-lean-hamiltons-rule`** (README fetched from raw.githubusercontent.com).
   **[seen, README]** Lean 4 proof that the regression form of Hamilton's rule, Cov(w,g) = (r·b − c)·Var(g), is an
   identity for finite populations; the README states that Cov(w,g) is "the quantity the Price equation
   identifies with" selection response and that "the development does not derive a separate transmission model".
   Unpublished repository; closest item found.
4. **Beverton–Holt as fractional linear map**: Sacker and co-authors (papers hosted at
   dornsife.usc.edu/robert-sacker) treat periodic Beverton–Holt/Leslie–Gower maps as fractional linear maps that
   "form a semi-group ... under composition". **[search snippet only]** Michaelis–Menten as a rectangular
   hyperbola (a projective map of the substrate axis) is textbook **[recalled, not checked]**.
5. Cross-ratio as a test statistic: nothing found in arXiv, PubMed-indexed titles, or web search.

### Queries
- PubMed: `("Price equation"[Title] OR "Price's equation"[Title]) AND (identity OR tautology OR "mathematical identity" OR theorem)`
- GitHub repository search API: `price equation lean`; `price equation coq`; `price equation isabelle`; `hardy-weinberg lean4`;
  `population genetics lean4`; `fisher fundamental theorem lean`; `hamilton rule lean4`; `evolutionary biology lean4`;
  `price equation formal proof`; `mathematical biology lean4 formalization`; `population genetics coq`; `price equation agda`
  (1 hit in total, item 3)
- arXiv API: `"Price equation" AND (Lean OR Coq OR Isabelle OR "proof assistant" OR formalization)` (6 hits, none a formalisation);
  `("Hardy-Weinberg" OR "population genetics" OR "fundamental theorem of natural selection") AND ("Lean 4" OR "proof assistant" OR "formally verified" OR "Isabelle/HOL")` (0 hits);
  `"cross-ratio" AND ("Michaelis-Menten" OR "Holling" OR "Beverton-Holt" OR "functional response")` (0 hits);
  `("Mobius transformation" OR "linear fractional" OR "projective") AND ("Michaelis-Menten" OR "Beverton-Holt")` (8 hits, none on a cross-ratio test)
- Web: `Price equation formalized in Lean OR Coq OR Isabelle proof assistant ...`; `"Price equation" "Lean 4" OR "Isabelle/HOL" OR "Coq" formal proof ... "Hardy-Weinberg" formalized`;
  `"cross-ratio" Michaelis-Menten OR "Holling type II" OR "Beverton-Holt" "linear fractional" OR "Möbius transformation" invariant test hyperbolic kinetics four points`;
  `"cross ratio" OR "anharmonic ratio" OR "projective invariant" "Michaelis-Menten" rectangular hyperbola enzyme kinetics model-free test ...`;
  `"Beverton-Holt" "Möbius transformation" OR "linear fractional transformation" periodic Beverton-Holt Elaydi Sacker composition "cross-ratio" OR "projective"`

---

## Summary table

| Item | Verdict | Key reference |
|---|---|---|
| A. Polar requirement values | Known; all 20 match the "Woese 1966" scale in two fetched tables; C/W/Y differ from AAindex WOEC730101 (1973: 5.5/5.3/5.7); 1966 primary not readable | Buhrman et al. 2011, arXiv:0909.1442 Table 1; AAindex WOEC730101 |
| B. Cost invariance under base relabelling / position permutation | Known for per-position base relabelling (by design of the null); position permutation and "cannot discriminate" wording not found | Itzkovitz & Alon 2007 Genome Res (PMC1832087) |
| C. Reassignments take neighbour amino acids; robustness signal vs neighbour null | Closely anticipated; neighbour-restricted null test itself not found | Chechetkin & Lobzin 2009 JTB (arXiv:0909.4380); Błażej et al. 2019 JTB |
| D. Rumer: 8 of 576, one with equal permutations | Closely anticipated (symmetries listed within involutive substitutions); full count not found; Fimmel 2013 full text unchecked | Jestin & Soulé 2007 JTB (arXiv:0704.0331) |
| E. Codon chain not exactly lumpable | Known; comparison across alternative codes not found | Görnerup & Jacobi 2010 BMC Bioinf (arXiv:0810.4860); Kosiol & Goldman 2011 JMB |
| F. Mammalian BMR scaling | Known throughout; rank-based estimate only in grey literature and equals Theil–Sen on log–log | White & Seymour 2003 PNAS; Kolokotrones et al. 2010 Nature; Speakman 2005 JEB |
| G. AnAge vs PanTHERIA disagreement | Closely anticipated (database-dependent results, QC rules); no published disagreement or unit-error rate found | Lemaître et al. 2014 Mammal Rev; Myhrvold et al. 2015 Ecology metadata |
| H. Nestedness vanishes under degree-sequence null | Known | Payrató-Borràs et al. 2019 PRX (167 Web of Life networks) |
| I-a. Price equation exact identity / formalisation | Identity known; no published machine-checked formalisation found (one Lean 4 Hamilton's-rule repo) | Frank 1997 Evolution; Gardner 2020 Phil Trans B |
| I-b. Möbius form and cross-ratio test | Möbius form known; cross-ratio as model test not found | Sacker et al. (fractional linear Beverton–Holt, snippet only) |

## Things not verified (for honesty in labelling)

- Woese et al. 1966 primary table (page images only; downloads blocked).
- Tables in Haig & Hurst 1991, Freeland & Hurst 1998, Mathew & Luthey-Schulten 2008 (not open access / not fetched).
- Full texts of Morgens & Cavalcanti 2013, Błażej et al. 2019, Fimmel et al. 2013, Clayworth & Kornilov 2026,
  Sieg et al. 2009, Capellini et al. 2010, Soria et al. 2021 (abstracts only).
- Itzkovitz & Alon 2007 and Kosiol & Goldman 2011 quotations come from the fetch tool's summariser, not raw text.
- Which mammalian orders have low or high exponents (rodents, carnivores, bats): not checked in any source.
