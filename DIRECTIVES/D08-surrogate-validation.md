# D08 — Surrogate validity

**Phase 3. Problems: [P19](../PROBLEMS.md#p19-surrogate-validity). Tests the point of main effort of [README](../README.md) §6.3. Status: not started.**

## 1. Why

The ladder does not reach medicine unless lower-layer measurements predict human
outcomes. If they do, slow narrow clinical questions can be converted into fast wide
laboratory ones and the campaign's direction of main effort is correct. If they do not,
no amount of lower-layer accuracy helps and the point of main effort moves to recruitment. No
claim in the plan is load-bearing in the way this one is.

## 2. High what

For a stated set of surrogate measurements and indications, the **transfer error** from
surrogate to human clinical outcome, quantified prospectively, with its uncertainty, and
including the cases where the surrogate fails.

Transfer error, not correlation. A surrogate that correlates with outcome across
indications while mispredicting within them is useless for deciding anything, and
correlation across a selected set of surrogates that were adopted *because* they worked
is close to uninformative (F12).

## 3. Low what

*Replaceable.* Assemble surrogate–outcome pairs where the human outcome is already
observed and the surrogate was measured before it, including programmes that failed;
estimate transfer error with the selection explicitly modelled; then commit predictions
for programmes whose outcomes are not yet known and score them when they read out. The
prospective half is the directive; the retrospective half only calibrates it.

*Recognition conditions for replacement:* if failed programmes cannot be recovered in
enough numbers to model the selection, the retrospective estimate is uninterpretable and
the directive must run on prospective commitment alone, which is slower and is the
honest alternative.

## 4. Released

Which surrogates and indications; how outcome is defined; the selection model; the
transfer-error metric; how predictions are committed and escrowed; whether to work within
or across indications.

## 5. Friction

- **Unit of independence:** the programme, and arguably the mechanism — several
  programmes against one target are not independent evidence about the surrogate (F08).
- **Selection is the dominant threat.** Surrogates in use are those that previously
  appeared to work; conditioning on being in use induces exactly the association being
  tested (F11, F12). Unpublished and discontinued programmes are the denominator.
- **Base rate (F18):** a surrogate's positive predictive value depends on how often the
  intervention class works at all, which differs enormously by indication.
- **Ceiling:** both the surrogate assay's and the clinical endpoint's, which are rarely
  stated and are usually different.

## 6. Falsifier

The point of main effort of §6.3 is refuted if transfer error for every available surrogate
exceeds what a decision requires. In that case upper-layer questions cannot be moved
downward at any width, the plan's main effort moves to
[D10](D10-trial-width.md) and recruitment infrastructure, and §6.3 of the
[README](../README.md) is rewritten rather than defended.

## 7. Negative result

Publish transfer error for surrogates that fail, with the indications and the magnitude.
This is the single most suppressed quantity in translational biology and the most useful
one in this plan: a well-estimated failure is a redirected programme, and the absence of
these numbers is why the field repeats the same substitutions.
