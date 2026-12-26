# Square-Simply-Connected-Region-Tiling-Complexity: tiling simply connected regions with three squares

Author and maintainer: Robert D. Barish (rbarish@ims.u-tokyo.ac.jp).

This repository contains a Lean 4 proof of the following results on the problem of tiling a finite region of the square grid without holes with a fixed set of squares:

> Deciding whether a simply connected region can be tiled is NP-complete for the three squares of sides 27, 680, and 2126. It is in P for every set of at most two squares. Consequently, three squares are the least possible number if and only if P ≠ NP. Furthermore, the problem is in NP for every finite set of squares.

Here, a region is *tiled* by a set of squares if it can be partitioned into translated copies of these squares, where each square may be used any number of times. As a square is unchanged by a rotation, it makes no difference whether rotations are allowed. The four statements are the theorems `Tiling.threeSquares_np_complete`, `Tiling.squareTiling_inP_of_length_le_two`, `Tiling.leastSquares`, and `Tiling.squareTiling_inNP`, in this order.

The statement for at most two squares is a special case of the theorem of Rémila (2005) on two rectangles. The companion formalization for Wang tiles and rectangles, on which this repository depends, contains an independent, self-contained proof of that theorem, and this repository only specializes it to squares. For three rectangles, Pak and Yang (2013) conjectured that the problem is NP-complete. Chao Yang and Jian Shen were the first to publish a proof of this conjecture, in a stronger form (arXiv:2612.31055, December 2026), and the companion formalization proved it independently, for other rectangles (see [Literature](#literature)). To the best of our knowledge, no fixed set of squares was previously known to make the problem NP-complete; thus, the statement for the three squares appears to be new. Its proof reduces from the feasibility of a prefix-to-suffix rewriting program, a problem on strings that was introduced in the companion formalization, and it adapts the construction with stacks that the companion formalization uses for three rectangles.

**Status: all four theorems selected by `comparator.json` are proved.** `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of them, and there is no `sorry`, `native_decide`, `implemented_by`, or custom axiom outside the statement file `SquareTilingChallenge.lean`. The Lean kernel and the independent kernels NanoDa and con-ron accept the solution (see [Checking](#checking)). The conventions behind the statements (the input words, the lists of sides, the machine model, and the kind of reduction) are fixed under [Terminology](#terminology) and compared with the usual formulation under [Comparison with the usual formulation](#comparison-with-the-usual-formulation).

[![The reduction as an animation](images/15-match.jpg)](video/RBarish_UTokyo_Square_Tiling_Complexity.mp4)

The picture links to a silent animation of the reduction, [`video/RBarish_UTokyo_Square_Tiling_Complexity.mp4`](video/RBarish_UTokyo_Square_Tiling_Complexity.mp4) (20 min 27 s). The section [The reduction, step by step](#the-reduction-step-by-step) walks through it.

## Terminology

**Cell, region.** A cell is a unit square of the grid, named by two integer coordinates (*x*, *y*), where *x* increases to the east and *y* to the south. A *region* is a nonempty finite set of cells that is connected through sides of cells and whose complement in the plane is connected as well, i.e., a set without holes (`IsRegion`).

**Input word.** A set of cells is given as a binary word: the cell (*x*, *y*) with *x*, *y* ≥ 1 belongs to the set exactly if the bit at the position 2((*x* + *y*)<sup>2</sup> + *x*) is 1 (`wordCells`), where bits beyond the end of the word count as 0. The bits at the odd positions play no role here; the companion formalization uses them for the colors of Wang tiles. A word that does not describe a region is a no-instance of every tiling problem here.

**Square tiling.** A set of squares is given by a list of sides, where the square of side *s* is the rectangle of width *s* and height *s* (`squares`). A tiling covers the region exactly with translated copies of these squares, without overlap (`IsRectTiling`), and the tiling problem of a list of sides is the set of the words that describe a region with such a tiling (`RectTiling`). The three squares of the hardness result are the list `threeSquares`, in the order 27, 2126, 680.

**Least possible.** We say that *k* is the least possible number of squares if some list of *k* distinct positive sides gives an NP-complete tiling problem, while every list of fewer than *k* sides gives a problem that is in P and not NP-complete (`LeastSquares`). The statement P = NP says that every language in NP is in P (`PEqualsNP`).

**P, NP, NP-complete.** Languages are sets of binary words, and machines, polynomial time, the class P (`InP`), the class NP (`InNP`, by polynomial-time verifiers and polynomially bounded certificates), polynomial-time many-one reductions (`PolyRed`), and NP-completeness (`NPComplete`) are those of the author's Lean 4 proof of the Cook–Levin theorem (see [Literature](#literature)): deterministic Turing machines with one two-way infinite tape over a four-symbol alphabet. The statement file repeats these definitions word for word.

**Prefix-to-suffix rewriting program (PSRP).** A list of steps that edit a binary string at its two ends: *R-Append* adds a bit of free value at the right end; *L-to-R-Rotate* moves the leftmost bit to the right end; *Duplicate-L-to-R-Rotate* moves it there twice; and *Prefix-Match-Delete* deletes the two or three leftmost bits, provided that at least one of them equals a prescribed bit. The steps are carried out once each, in order, starting with the empty string, and we say that a program is *feasible* if the bits of its R-Append steps can be chosen such that every step can be carried out and exactly one bit remains. PSRP Feasibility is the set of codes of feasible programs. These definitions and the proof that PSRP Feasibility is NP-complete belong to the companion formalization (`Feasible`, `RewritingFeasibility`, `rewritingFeasibility_np_complete`); the statements of this repository do not mention rewriting programs.

The terms of the construction (stack, line, marker, bridge, storage stack, stored bit, signal, unit, level, allowance, guard) are explained where they first appear in the walkthrough below.

## Statements

`comparator.json` selects four theorems. Their statements, with every definition they use, are in `SquareTilingChallenge.lean`, which depends only on Lean core. The proofs are imported by `SquareTilingSolution.lean`.

| Declaration | Statement |
| --- | --- |
| `Tiling.threeSquares_np_complete` | For the three squares of sides 27, 680, and 2126, the tiling problem on regions is NP-complete. |
| `Tiling.squareTiling_inNP` | For every finite list of sides, the tiling problem of its squares on regions is in NP. |
| `Tiling.squareTiling_inP_of_length_le_two` | For every list of at most two sides, the tiling problem of its squares on regions is in P. |
| `Tiling.leastSquares` | P ≠ NP holds if and only if three is the least possible number of squares: some list of three distinct positive sides gives an NP-complete problem, and every list of fewer sides gives a problem that is in P and not NP-complete. |

**On the hardness proof.** The video reduces 3-SAT to PSRP Feasibility, and the program of a formula is verified in Lean in the companion formalization (`feasible_swept_formulaQ_iff`). The compared hardness theorem, however, treats every language in NP at once: the occurrence table of the tableau formula of its verifier, from the Cook–Levin theorem, is compiled into a program in the same manner, with the same gates, and the program is then turned into a region for the three squares (`threeSquares_reduction` in `SquareTiling/EmitHard.lean`).

**On the statements for fewer squares.** The theorems `squareTiling_inNP` and `squareTiling_inP_of_length_le_two` are the theorems `rectTiling_inNP` and `rectTiling_inP_of_length_le_two` of the companion formalization, applied to rectangles whose width equals their height.

## Comparison with the usual formulation

The statements follow the usual formulation of the tiling problem on simply connected regions. The first six items below are conventions fixed by the definitions in `SquareTilingChallenge.lean`, and the last one delimits what is claimed.

* **Regions.** A region is connected through sides of cells, and so is its complement: neither the region nor its exterior may hold together only through a corner.
* **Input cell by cell.** The input word is a bitmap of the cells, so that its length is at least linear in the number of cells and at least quadratic in the largest coordinate. Any other list of the cells, with coordinates in unary, differs from it by polynomial-time translations in both directions. A list of the corners of the boundary with coordinates in binary can be exponentially shorter; it gives a different problem, and nothing is claimed about it.
* **No-instances.** A word that describes no region is a no-instance, whatever the squares; no frame or other marking is required of a word. One direction of `leastSquares` uses this convention: otherwise the problem of the unit square, which tiles every region, would have no no-instance.
* **Translations only.** A tiling consists of translated copies of the squares, and every square may be used any number of times. As a square is unchanged by a rotation or a reflection, the problem remains the same if these are allowed.
* **Lists of sides.** The statements for every set of squares are statements for every list of sides. Such a list may repeat a side, and it may contain the side 0, whose square covers no cell; neither changes the set of regions that can be tiled. The list that `LeastSquares` asks for, in contrast, has distinct positive sides.
* **Machine model.** P, NP, and polynomial-time many-one reductions are defined by deterministic Turing machines, as in the Cook–Levin development, and P ≠ NP in `leastSquares` refers to these classes.
* **Decision, not counting.** The hardness result concerns the decision problem for the squares of sides 27, 680, and 2126. Nothing is claimed about counting tilings, about regions with holes, about other sets of three squares, or about whether these three squares are the smallest possible.

## The reduction, step by step

The animation has two parts, after an introduction: prefix-to-suffix rewriting programs, and the construction with the three squares. It uses one running example, the formula (*x* ∨ *y* ∨ ¬*z*) ∧ (¬*x* ∨ *z* ∨ *w*) ∧ (¬*y* ∨ ¬*z* ∨ ¬*w*), which is satisfied, e.g., by *x* = 0, *y* = 1, *z* = 1, and *w* = 0, but not by any assignment with *x* = 0, *y* = 0, and *z* = 1. The time given with each step is the position in the video at which the step begins, and the picture below it is taken from this part of the video.

**Opening slides (0:00 to 2:25).** The first slide names this repository and states what is proved. The introduction then states the starting point, 3-SAT, with the running example, and the results (0:47). The statement for at most two squares is a special case of the theorem of Rémila (2005) on two rectangles (1:24). The result for the three squares appears to be new (1:52): to the best of our knowledge, no fixed set of squares was previously known to make the problem NP-complete. For rectangles, the conjecture of Pak and Yang and its proofs are recalled (2:03).

![The title slide](images/00a-title.jpg)

![The running example](images/00b-example.jpg)

![The results and their context](images/00c-results.jpg)

**1. The plan (2:25).** We reduce in two steps, by way of PSRP Feasibility, a problem on strings that was introduced in the companion formalization.

![From 3-SAT to tiling, by way of a problem on strings](images/01-plan.jpg)

**2. Prefix-to-suffix rewriting programs (2:59).** A step removes a prefix and appends a suffix, either of which may be empty; rules of this form go back to Post (1943). There are four kinds of steps, and the only free choices are the bits of the R-Append steps.

![The four kinds of steps](images/02-steps.jpg)

**3. Patterns (3:50).** A Prefix-Match-Delete has one of four patterns, each a disjunction of the two or three leftmost bits of the string or of their negations. It deletes these bits if its pattern evaluates to True, and cannot be carried out otherwise. Thus, each of the four patterns has exactly one mismatch: 00, 000, 11, or 111.

![The four patterns and their mismatches](images/03-patterns.jpg)

**4. The decision problem (4:19).** PSRP Feasibility asks whether the bits of the R-Append steps can be chosen such that a run from the empty string carries out every step and ends with exactly one bit. The video refers to these chosen bits as the *input string* of the program; the string that the program edits is always empty at the start. The problem is NP-complete, which is proved in the companion formalization (4:49). Perhaps the closest problems in the literature are rewriting with programmed rules, bounded Post correspondence, and bounded string rewriting; they are mentioned for comparison only.

![The decision problem PSRP Feasibility](images/04-problem.jpg)

**5. An example program (5:16).** A program with seven steps, whose only choices are the bits *a* and *b* of its two R-Append steps. With *a* = 0 and *b* = 0, the prefix of the last step is 000, the mismatch; with *a* = 1 and *b* = 0, it matches, and the program is feasible.

![A feasible run of the example program](images/05-example.jpg)

**6. From a formula to a program (6:02).** The program first appends one cell for each variable. Each clause is then checked on a substring of its own, three adjacent cells at the left end of the string, which are copies of the cells of its variables, made by Duplicate-L-to-R-Rotate and negated where the clause has ¬. As no step changes a bit, every literal of a variable reads the one bit chosen for it.

![The substrings of the three clauses](images/06-substrings.jpg)

**7. Gates (7:19).** No step negates a bit or exchanges two bits, and both are built from one gate, NAND: its output is appended as an input bit, and three patterns check that this bit is right, so that only the bits of the variables are free. The program of the example has 285 NAND gates and 64,340 steps, which is verified in the companion formalization (`exampleFormula_swept`).

![The program as a circuit of NAND gates](images/07-circuit.jpg)

**8. A fixed list (7:57).** Each step moves all cells in the same manner, whatever their values, so the place of each cell after every step is known in advance. A copy of the third cell takes two rotations, a Duplicate-L-to-R-Rotate, and two more rotations. In the Lean program, every such group follows one full turn of the string; we refer to a program of this form as a *swept program*.

![Every cell takes the same path, for every assignment](images/08-fixed-list.jpg)

**9. The run (9:15).** The program of the example runs, with the strings evaluated from its Lean definition in the companion formalization: of the 862 match steps, 3 check the clauses, 855 check the gates, and 4 delete the variables (`exampleFormula_matches`). It remains to make the three squares carry out the four kinds of steps.

![The run of the program of the example formula](images/09-run.jpg)

**10. The three squares (10:01).** The tiles are A of side 27, B of side 2126, and C of side 680, with no colors to match. Each square has one role: stacks of A's are *signals*, stacks of B's are *markers* and *bridges*, and stacks of C's store the bits of the string. This picture is drawn to scale; the pictures of stacks that follow are schematic, as a stored bit extends over hundreds of squares in height, and a signal is far narrower than the stacks that it crosses.

![The three squares, to scale, and their roles](images/10-squares.jpg)

**11. Stacks (10:43).** A *stack* consists of squares of one kind, one below the other, and its *lines* are the horizontal lines on which its squares end. Two neighboring stacks can change places only on a *common line*, i.e., a line on which squares of both end. The border of the region prescribes where each stack begins and ends, by a step that is as wide as its square, and in every tiling of the region, the squares form exactly these stacks.

![Two stacks change places only on a common line](images/11-common-line.jpg)

**12. A stored bit (11:32).** A *stored bit* consists of seven stacks: six stacks of B's, its markers, and one stack of C's, its *storage stack*, which stands in one of the five gaps between consecutive markers. The value is stored by the side of the storage stack, to the left or to the right of the middle, where the side that means 1 is fixed for every stored bit by the step that creates it. On each *level*, the six markers end one after the other, from left to right, where consecutive lines are 18,387, 9,180, 54, 9,180, and 18,387 rows apart (12:01); we refer to the corresponding gaps as the outer, inner, and middle gaps. The storage stack can change places with a marker only on a common line of the two. Such lines are rare, as two such stacks have a common line once in 722,840 rows, and there is none with the two outermost markers; hence the storage stack never leaves its stored bit (`dq` and `storage_marker` in `SquareTiling/Arith.lean`).

![The side of the storage stack stores the value](images/12-stored-bit.jpg)

**13. Signals (12:36).** A signal is a stack of A's that crosses the string from left to right: it begins at a step of the left border, changes places with every stack on its way, each time on a common line, and ends at a step of the right border. A signal and a marker have a common line once in every 27 · 2126 = 57,402 rows, which we refer to as one *unit*. The line on which a signal begins fixes its level, i.e., the lines on which it can pass the six markers of a stored bit, one after the other. If the signal misses a line of its level, it has to wait one unit for the next common line with that marker, and it stays late. The line on which it ends fixes its *allowance*, the number of units by which it may be late.

![A signal that is one unit late](images/13-signal.jpg)

**14. Reading a stored bit (13:31).** Between two markers, the signal also has to pass the storage stack, if it stands there, and again only on a common line, of which there is one in every 27 · 680 = 18,360 rows. An outer gap holds such a line on every level. An inner gap has only 9,180 rows, i.e., half as many, and on each level that the construction uses, exactly one of the two inner gaps holds a common line. In the other inner gap, the signal reaches the storage stack only after the line of the next marker, and passes this marker one unit later. In this manner, a signal reads on which side the storage stack stands (`SquareTiling/Read.lean`).

![A signal reads the side of the storage stack](images/14-reading.jpg)

**15. The match step (14:31).** A Prefix-Match-Delete of three bits has one signal with an allowance of two units, which reads the three leftmost stored bits. Its level admits only the inner gap on the side of the value that the pattern asks for, and each stored bit on the other side costs one unit. For the bits 0, 1, and 0 of the example, two units are needed, and the signal just fits; for three bits 0, it would need three. Thus, the region has room for the signal exactly when at least one of the three bits matches (`match_side` in `SquareTiling/Steps.lean`).

![The signal of a match step](images/15-match.jpg)

**16. Rotation and duplication (15:10).** An L-to-R-Rotate has two signals with an allowance of one unit each, which cross the leftmost stored bit and the new one at the right end. The first is late if the leftmost stored bit is on the left, and then fits only if the new one is on the right; the second does the same with the two sides exchanged. Thus, the new stored bit is on the other side than the leftmost one, and as the side that means 1 changes as well, it has the same value (`rot_sides` in `SquareTiling/Steps.lean`). A Duplicate-L-to-R-Rotate makes two such copies.

![The two signals of a rotation](images/16-rotation.jpg)

**17. Append, and guards (15:49).** An R-Append has no signal of its own, and the storage stack of the new stored bit may go to either side; this is the only choice of a value that a tiling has. A storage stack could change sides only by way of the middle gap. *Guards*, signals with no allowance, cross the whole string again and again, on levels on which the middle gap holds no common line; thus, every stored bit keeps its side (`side_const` in `SquareTiling/Sides.lean`).

![A guard cannot pass a storage stack in the middle gap](images/17-guard.jpg)

**18. The region (16:21).** A part of the region for a small program: in a rotation, a new stored bit begins in a branch on the right and joins the string by a bridge, and the leftmost stored bit leaves in a branch on the left. The signals begin at the left border and end at the right border, further down. The whole region of this program, which has 13 steps, follows (16:53): the string moves to the right as stored bits begin and end, and the numbers of rows and columns of a region grow linearly with the number of steps.

![A rotation in the region of a small program](images/18a-region-part.jpg)

![The whole region of a program with 13 steps](images/18b-region.jpg)

**19. Widths are heights (17:12).** In the companion formalization, the same construction proves the theorem for the three rectangles 97 × 3, 98 × 2938, and 122 × 148, whose widths are nearly equal and whose heights are very different. For squares, the widths are the heights, which changes the construction in four places. First, the proof reads which squares begin in a row from a short sum of sides, which must have only one reading (17:32): if 2126 *y* + 680 *z* = 27 *u* + 2126 *v* + 680 *w* with *y* ≤ 6 and *z* ≤ 1, then *u* = 0, *v* = *y*, and *w* = *z* (`widths_bc` in `SquareTiling/Arith.lean`). Hence the largest side must not be a sum of copies of the other two. As every integer from 17,654 on is such a sum, this bounds the largest side, where 2126 = 4 · 680 − 22 · 27.

![A short sum of sides has only one reading](images/19-widths.jpg)

**20. The six lines of a level (18:00).** Second, for the rectangles, the six lines of a level lie within the height of a single marker. For the squares, they are spread over about 26 consecutive lines of each marker, and the levels of all signals are chosen such that none of these lines is a line on which the storage stack can change places with the marker.

![The six lines of a level, for rectangles and for squares](images/20-level.jpg)

**21. A shear of one unit (18:20).** Third, consecutive stored bits are sheared by exactly one unit, i.e., by 57,402 rows. Thus, corresponding markers of all stored bits end on lines of one family, and so do all bridges.

![Consecutive stored bits are sheared by one unit](images/21-shear.jpg)

**22. One piece for each removed stored bit (18:35).** Fourth, where a step removes several stored bits, the bridges between them end on one line, and every removed stored bit leaves in its own piece of the region, which is 6 · 2126 + 680 = 13,436 columns wide. Thus, the lemma on widths only has to read the six markers and the storage stack of one stored bit.

![Every removed stored bit leaves in its own piece](images/22-pieces.jpg)

**23. Summary (18:59).** A tiling chooses only the side of the storage stack in each R-Append, i.e., an input string of the program in the sense of step 4, and its other freedom changes no stored bit. Consequently, the region of a swept program has a tiling exactly when the program is feasible.

![What a tiling chooses, and what the region fixes](images/23-summary.jpg)

**24. What has been shown (19:38 to the end).** The last slide states the results and their assumptions.

![The results and their assumptions](images/24-result.jpg)

### What the proof has to show

The walkthrough mostly shows the easy direction: a run of the program gives a tiling. The work is in the converse, that every tiling arises in this way. First, a tiling is followed line by line through the region, where the lemma on widths reads which squares begin on each line; this shows that the squares of every tiling form the prescribed stacks (`SquareTiling/Follow*.lean`). Second, the arithmetic of the sides fixes the lines on which stacks can change places, so that the signals read the stored bits, the guards keep them on their sides, and the values of the stored bits form a run of the program (`SquareTiling/Units.lean`, `SquareTiling/Read.lean`, `SquareTiling/Sides.lean`, `SquareTiling/Steps.lean`, `SquareTiling/Sound.lean`). For the easy direction, the tiling of a run is written down explicitly (`SquareTiling/Complete*.lean`). Furthermore, the set of cells that the reduction produces is shown to be a region (`SquareTiling/Shape*.lean`), and its word is computed in polynomial time with the tools of the Cook–Levin development and of the companion formalization (`SquareTiling/Emit*.lean`).

### Simplifications in the video

The program in the video is the program of the example formula; the compared hardness theorem starts from an arbitrary language in NP (see [Statements](#statements)). The pictures of stacks are schematic, and only the picture of the three squares and the pictures marked as such are drawn to scale. The match step is shown for three bits; for two bits, its signal has an allowance of one unit. The two pictures of the region of a small program and the numbers shown with them were computed for the video, outside Lean, from the formulas of the construction.

## Provenance

AI assistance is acknowledged. The reduction from prefix-to-suffix rewriting programs and the construction with stacks are those of the companion formalization by the same author, Robert D. Barish, who directed this project. The adaptation of the construction to squares, including the choice of the three squares, was carried out in collaboration with Claude Fable 5.2 (Anthropic). The Lean formalization was written with the assistance of Claude Fable 5.2 under the direction of the author, and every proof in it is checked by the Lean kernel. Its machine model and its Cook–Levin theorem come from the author's earlier formalization (see [Literature](#literature)). The documentation, including this README, its pictures, and the video, was prepared with the assistance of Claude Fable 5.2 at the request of the author.

## Literature

- Robert D. Barish, *NP-completeness of SAT, 3-SAT and their variants (the Cook–Levin theorem) in Lean 4*, registered as PALOMAR-2026-10-02-000013, version 2, supplies the machine model, the classes P and NP, the reductions, and the Cook–Levin theorem on which the statements here rest. It is a dependency of this project, pinned in `lakefile.toml`. [Registry record](https://palomar-registry.org/entry?id=PALOMAR-2026-10-02-000013&version=2)
- Robert D. Barish, *NP-completeness of tiling simply connected regions with five Wang tiles having two colors and with three rectangles*, a Lean 4 formalization, referred to here as the companion formalization, supplies the regions and their input words, the tilings by rectangles, the prefix-to-suffix rewriting programs and the proof that their feasibility problem is NP-complete, the membership in NP for every finite set of rectangles, the algorithm for at most two rectangles, and the construction with stacks for three rectangles that is adapted here. It is a dependency of this project, pinned in `lakefile.toml` at commit `51f09fd8df783bfd1afd2a43a8fe0cf8db8535eb`. [Repository](https://github.com/RBarish-UTokyo/Wang-Rectangle-Simply-Connected-Region-Tiling-Complexity)
- Igor Pak and Jed Yang, *Tiling simply connected regions with rectangles*, Journal of Combinatorial Theory, Series A 120(7), 2013, pages 1804–1816, prove NP-completeness for a fixed set of at most 10<sup>6</sup> rectangles and conjecture that three rectangles suffice.
- Jed Yang, *Computational Complexity and Decidability of Tileability*, PhD thesis, University of California, Los Angeles, 2013, lowers the number of rectangles to 117.
- Chao Yang and Zhujun Zhang, *NP-completeness of tiling finite simply connected regions with a fixed set of Wang tiles* (2024), lower the number of rectangles to 111. [arXiv:2405.01017](https://arxiv.org/abs/2405.01017)
- Chao Yang and Jian Shen, *NP-completeness of Tiling Simply Connected Regions with Three Rectangles* (December 2026), give the first published proof of the conjecture of Pak and Yang, for the rectangles 26 × 1, 30 × 1, and 7 × 2 and even for row-convex regions, by a direct reduction from 3-SAT. The proof for three rectangles in the companion formalization, for other rectangles, was developed independently and concurrently, and does not use their work. [arXiv:2612.31055](https://arxiv.org/abs/2612.31055)
- Eric Rémila, *Tiling a polygon with two kinds of rectangles*, Discrete & Computational Geometry 34(2), 2005, pages 313–330, gives an algorithm for every fixed pair of rectangles on regions without holes. The statement for at most two squares here is a special case of his theorem; it is obtained from the independent, self-contained proof of that theorem in the companion formalization.
- Claire Kenyon and Richard Kenyon, *Tiling a polygon with rectangles*, FOCS 1992, pages 610–619, treat two bars; John H. Conway and Jeffrey C. Lagarias, *Tiling with polyominoes and combinatorial group theory*, Journal of Combinatorial Theory, Series A 53(2), 1990, and William P. Thurston, *Conway's tiling groups*, The American Mathematical Monthly 97(8), 1990, introduce the tiling groups.
- Danièle Beauquier, Maurice Nivat, Eric Rémila, and Mike Robson, *Tiling figures of the plane with two bars*, Computational Geometry 5(1), 1995, show that with holes, two bars already give an NP-complete problem.
- Emil L. Post, *Formal reductions of the general combinatorial decision problem*, American Journal of Mathematics 65(2), 1943, uses rules that remove a prefix and append a suffix.
- Joel D. Day, Florin Manea, and Dirk Nowotka, *The hardness of solving simple word equations*, MFCS 2017; Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman, 1979 (bounded Post correspondence); and Jie Wang, *Random instances of bounded string rewriting are hard*, Journal of Computing and Information 1, 1995, study problems similar to PSRP Feasibility. They are mentioned for comparison only.

## Repository

The project has 99 Lean files with about 29,000 lines, on Lean core, the companion formalization, and the Cook–Levin development, without Mathlib.

| Path | Contents |
| --- | --- |
| `SquareTilingChallenge.lean` | The compared statements with all their definitions, on Lean core only, and with the proofs left open |
| `SquareTilingSolution.lean` | The entry point that imports the proofs |
| `SquareTiling.lean` | The root of the library, which imports every module |
| `comparator.json` | The compared declarations and the three permitted axioms |
| `formalization.yaml` | Metadata for the Palomar registry |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The package, its two pinned dependencies, and the toolchain |
| `SquareTiling/Defs.lean`, `InNP.lean` | The three squares, and the membership of their tiling problem in NP |
| `SquareTiling/Arith.lean` | The arithmetic of the sides: the lemma on widths, the lines of the markers and of the storage stacks, and their common lines with signals |
| `SquareTiling/Plan.lean`, `Classes.lean`, `Signals.lean`, `Region.lean`, `Order.lean`, `Rows.lean` | The plan of a swept program with its signals, the region of a plan, and the order of its lines |
| `SquareTiling/Shape*.lean` | The region of a plan is a region |
| `SquareTiling/Tiles.lean`, `Stacks.lean`, `Pos.lean`, `Follow*.lean` | Every tiling of the region of a plan consists of the prescribed stacks |
| `SquareTiling/Units.lean`, `Read.lean`, `Gaps.lean`, `Sides.lean`, `Steps.lean`, `Sound.lean` | Soundness: signals and markers, reading a stored bit, guards, the lemmas on rotation, duplication, and match, and the run that a tiling gives |
| `SquareTiling/Complete*.lean` | Completeness: the tiling that a run gives |
| `SquareTiling/Emit*.lean` | The word of the region is computed in polynomial time, and the reduction from every language in NP (`EmitHard.lean`) |
| `SquareTiling/Final.lean` | The tiling problem for the three squares is NP-complete |
| `SquareTiling/Least.lean` | Lists of sides, membership in NP, at most two squares, and the proof that three squares are least possible |
| `images/`, `video/` | The pictures and the animation used in this file |
| `LICENSE` | The Apache-2.0 license |

## Checking

The toolchain is `leanprover/lean4:v4.35.0-rc2`. The two dependencies are the companion formalization at commit `51f09fd8df783bfd1afd2a43a8fe0cf8db8535eb` of <https://github.com/RBarish-UTokyo/Wang-Rectangle-Simply-Connected-Region-Tiling-Complexity> and the Cook–Levin development at commit `5b2a587059094d045be8e4f718a93ad89fa06005` of <https://github.com/RBarish-UTokyo/NPCompleteness-Lean4>. From the root of the repository:

```sh
lake build SquareTilingChallenge SquareTilingSolution
lake comparator --config=comparator.json
```

`SquareTilingChallenge.lean` builds with exactly four `sorry` warnings, one for each open statement. The proofs use no axioms other than `propext`, `Classical.choice`, and `Quot.sound`. Comparator needs `bwrap` for its sandbox.

The following checks were run on this source on a two-core machine on December 26, 2026.

- The default build, `lake build`, succeeds, and `SquareTilingChallenge.lean` builds with its four `sorry` warnings and no other message.
- Comparator, run without its sandbox, finds that the statements of `SquareTilingChallenge.lean` and of the proofs agree, and that the proofs use only the three axioms.
- The default Lean kernel accepts the solution in about 4 minutes on one thread, and the independent kernel NanoDa accepts it as well.
- The independent kernel con-ron, which also ships with the toolchain, accepts the export of the solution that Comparator checks (23,933 declarations) in about 6 minutes on one thread, with at most 2 GB of memory.

License: Apache-2.0, see `LICENSE`.
