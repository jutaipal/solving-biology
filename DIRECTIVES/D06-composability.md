# D06 — Composability

**Phase 2. Problems: [P15](../PROBLEMS.md#p15-the-composition-problem). Tests claim C4. Status: not started.**

**Sited at L2 deliberately.** Composability fails at every layer. L2 is where a decisive
test is cheapest, and siting a test where it is cheap rather than where the stakes are
highest is the correct allocation, not a compromise.

## 1. Why

An accurate science is not an engineerable one. The property that separates them is that
a composite's behaviour can be predicted from its validated parts without measuring the
composite. Biology lacks it, at every layer, including the layers where prediction
succeeds — and that pattern is the reason to doubt that composability will arrive as a
by-product of better models.

## 2. High what

For a class of compositions specified in advance, prediction of composite behaviour from
part characterisations alone, to the reproducibility ceiling, prospectively, with the
predictions committed before the composite is measured.

The class must be specified before any composite is measured and must be non-trivial:
compositions whose parts do not interact are not a test. The size of the class matters
more than the accuracy within it, since a narrow class that happens to compose is a
special case and a wide one is an engineering discipline.

## 3. Low what

*Replaceable.* Characterise individual interaction sites at pooled width; define in
advance a class of multi-site arrangements; predict each arrangement's behaviour from the
single-site characterisations; commit the predictions; measure the arrangements in one
wide cycle. Report error as a function of a stated measure of part interaction, so the
result is a boundary of composability rather than a verdict on it.

*Recognition conditions for replacement:* if composite error proves independent of the
interaction measure, the measure is wrong and the useful output becomes the search for
one that predicts where composition fails.

## 4. Released

The system; the definition of a part and of a composition; the pre-specified class; the
interaction measure; how part characterisations are combined; whether composition is
tested sequentially or in one batch.

## 5. Friction

- **Unit of independence:** the part, the composite construction batch, and — critically
  — the *pair*, since arrangements sharing a part are not independent tests (F08).
- **Matched null:** arrangements whose parts were characterised on permuted data, carried
  through the identical prediction pipeline.
- **Ceiling:** composite measurements may have a worse ceiling than part measurements.
  If so, the comparison must be against the composite's own ceiling, not the part's,
  or composition will appear to fail for measurement reasons (F02).
- Pre-commitment is the whole experiment. A prediction made after the composite is
  measured tests nothing (F16).

## 6. Falsifier

Claim C4 is refuted if composition succeeds for a wide pre-specified class as soon as
part characterisation is accurate enough — that is, if composite error tracks part error
and nothing else. That outcome would be the best news in the plan: composability would
then follow from criterion A, and no separate effort would be needed.

## 7. Negative result

Publish the composability boundary — the region of the interaction measure where
prediction holds and where it breaks — rather than a pass or fail. A boundary is reusable
by every layer above; a verdict is not.
